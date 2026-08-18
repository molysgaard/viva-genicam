//! NodeMap implementation for runtime feature access.

use std::cell::Cell;
use std::collections::{HashMap, HashSet, hash_map::Entry as HashMapEntry};

use tracing::{debug, trace, warn};
use viva_genapi_xml::{
    AccessMode, AddressTerm, Addressing, Cachable, EnumEntryDecl, EnumValueSrc, FloatEncoding,
    IntSwissKnifeTerm, NodeDecl, NodeMeta, PredicateRefs, Visibility, XmlModel,
};

use crate::bitops::{extract, insert};
use crate::conversions::{
    apply_scale, bytes_to_i64, decode_ieee754, encode_bitfield_value, encode_float, encode_ieee754,
    get_raw_or_read, i64_to_bytes, interpret_bitfield_value, map_bitops_error, round_to_i64,
};
use crate::nodes::{
    BooleanNode, CategoryNode, CommandNode, ConverterNode, EnumMapping, EnumNode, FloatNode,
    IntConverterNode, IntegerNode, Node, SkNode, StringNode,
};
use crate::swissknife::{
    AstNode, EvalError as SkEvalError, collect_identifiers, evaluate as eval_ast, parse_expression,
};
use crate::{GenApiError, RegisterIo, SkOutput};

/// Runtime nodemap built from an [`XmlModel`] capable of reading and writing
/// feature values via a [`RegisterIo`] transport.
#[derive(Debug)]
pub struct NodeMap {
    version: String,
    nodes: HashMap<String, Node>,
    dependents: HashMap<String, Vec<String>>,
    generation: Cell<u64>,
}

fn register_addressing_dependency(
    dependents: &mut HashMap<String, Vec<String>>,
    node_name: &str,
    addressing: &Addressing,
) {
    for term in &addressing.terms {
        match term {
            AddressTerm::Fixed(_) => {}
            AddressTerm::PAddress(node) => {
                dependents
                    .entry(node.clone())
                    .or_default()
                    .push(node_name.to_string());
            }
            AddressTerm::IntSwissKnife(sk) => {
                for (_, provider) in &sk.variables {
                    dependents
                        .entry(provider.clone())
                        .or_default()
                        .push(node_name.to_string());
                }
            }
            AddressTerm::PIndex { node, .. } => {
                dependents
                    .entry(node.clone())
                    .or_default()
                    .push(node_name.to_string());
            }
        }
    }
}

fn register_predicate_dependencies(
    dependents: &mut HashMap<String, Vec<String>>,
    node_name: &str,
    predicates: &PredicateRefs,
) {
    for provider in predicates.references() {
        dependents
            .entry(provider.to_string())
            .or_default()
            .push(node_name.to_string());
    }
}

/// Register a `<pInvalidator>` reverse dependency: writing the referenced node
/// must invalidate this node's cache.
fn register_invalidator_dependency(
    dependents: &mut HashMap<String, Vec<String>>,
    node_name: &str,
    meta: &NodeMeta,
) {
    if let Some(invalidated_by) = &meta.p_invalidator {
        dependents
            .entry(invalidated_by.clone())
            .or_default()
            .push(node_name.to_string());
    }
}

fn ensure_readable(access: &AccessMode, name: &str) -> Result<(), GenApiError> {
    if matches!(access, AccessMode::WO) {
        return Err(GenApiError::Access(name.to_string()));
    }
    Ok(())
}

fn ensure_writable(access: &AccessMode, name: &str) -> Result<(), GenApiError> {
    if matches!(access, AccessMode::RO) {
        return Err(GenApiError::Access(name.to_string()));
    }
    Ok(())
}

impl NodeMap {
    /// Return the schema version string associated with the XML description.
    pub fn version(&self) -> &str {
        &self.version
    }

    /// Fetch a node by name for inspection.
    pub fn node(&self, name: &str) -> Option<&Node> {
        self.nodes.get(name)
    }

    /// Return an iterator over all node names in the map.
    pub fn node_names(&self) -> impl Iterator<Item = &str> {
        self.nodes.keys().map(|s| s.as_str())
    }

    /// Return the list of nodes that should be invalidated when `name` changes.
    ///
    /// Returns an empty slice if the node has no dependents.
    pub fn dependents(&self, name: &str) -> &[String] {
        self.dependents
            .get(name)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Return all category nodes as `(name, children)` pairs.
    pub fn categories(&self) -> Vec<(&str, &[String])> {
        self.nodes
            .values()
            .filter_map(|node| match node {
                Node::Category(cat) => Some((cat.name.as_str(), cat.children.as_slice())),
                _ => None,
            })
            .collect()
    }

    /// Return names of nodes visible at the given level or below.
    ///
    /// A node with `Visibility::Expert` is visible at level `Expert` and `Guru`,
    /// but not at `Beginner`.
    pub fn nodes_at_visibility(&self, level: Visibility) -> Vec<&str> {
        self.nodes
            .iter()
            .filter(|(_, node)| node.visibility() <= level)
            .map(|(name, _)| name.as_str())
            .collect()
    }

    /// Construct a [`NodeMap`] from an [`XmlModel`], validating SwissKnife expressions.
    pub fn try_from_xml(model: XmlModel) -> Result<Self, GenApiError> {
        let mut nodes = HashMap::new();
        let mut dependents: HashMap<String, Vec<String>> = HashMap::new();
        for decl in model.nodes {
            match decl {
                NodeDecl::Integer {
                    name,
                    meta,
                    addressing,
                    len,
                    access,
                    min,
                    max,
                    inc,
                    unit,
                    bitfield,
                    selectors,
                    selected_if,
                    pvalue,
                    p_max,
                    p_min,
                    value,
                    cachable,
                    predicates,
                } => {
                    if let Some(ref addr) = addressing {
                        register_addressing_dependency(&mut dependents, &name, addr);
                    }
                    if let Some(ref pv) = pvalue {
                        dependents.entry(pv.clone()).or_default().push(name.clone());
                    }
                    if let Some(ref pm) = p_max {
                        dependents.entry(pm.clone()).or_default().push(name.clone());
                    }
                    if let Some(ref pm) = p_min {
                        dependents.entry(pm.clone()).or_default().push(name.clone());
                    }
                    for (selector, _) in &selected_if {
                        dependents
                            .entry(selector.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = IntegerNode {
                        name: name.clone(),
                        meta,
                        addressing,
                        len,
                        access,
                        min,
                        max,
                        inc,
                        unit,
                        bitfield,
                        selectors,
                        selected_if,
                        pvalue,
                        p_max,
                        p_min,
                        value,
                        cachable,
                        predicates,
                        cache: std::cell::RefCell::new(None),
                        raw_cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::Integer(node));
                }
                NodeDecl::Float {
                    name,
                    meta,
                    addressing,
                    access,
                    min,
                    max,
                    unit,
                    scale,
                    offset,
                    selectors,
                    selected_if,
                    pvalue,
                    encoding,
                    byte_order,
                    cachable,
                    predicates,
                } => {
                    if let Some(ref addr) = addressing {
                        register_addressing_dependency(&mut dependents, &name, addr);
                    }
                    if let Some(ref pv) = pvalue {
                        dependents.entry(pv.clone()).or_default().push(name.clone());
                    }
                    for (selector, _) in &selected_if {
                        dependents
                            .entry(selector.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = FloatNode {
                        name: name.clone(),
                        meta,
                        addressing,
                        access,
                        min,
                        max,
                        unit,
                        scale,
                        offset,
                        selectors,
                        selected_if,
                        pvalue,
                        encoding,
                        byte_order,
                        cachable,
                        predicates,
                        cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::Float(node));
                }
                NodeDecl::Enum {
                    name,
                    meta,
                    addressing,
                    access,
                    entries,
                    default,
                    selectors,
                    selected_if,
                    pvalue,
                    predicates,
                } => {
                    if let Some(ref addr) = addressing {
                        register_addressing_dependency(&mut dependents, &name, addr);
                    }
                    if let Some(ref pv) = pvalue {
                        dependents.entry(pv.clone()).or_default().push(name.clone());
                    }
                    for (selector, _) in &selected_if {
                        dependents
                            .entry(selector.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let mut providers = Vec::new();
                    let mut provider_set = HashSet::new();
                    for entry in &entries {
                        if let EnumValueSrc::FromNode(node_name) = &entry.value {
                            dependents
                                .entry(node_name.clone())
                                .or_default()
                                .push(name.clone());
                            if provider_set.insert(node_name.clone()) {
                                providers.push(node_name.clone());
                            }
                        }
                        register_predicate_dependencies(&mut dependents, &name, &entry.predicates);
                    }
                    providers.sort();
                    let node = EnumNode {
                        name: name.clone(),
                        meta,
                        addressing,
                        access,
                        pvalue,
                        entries,
                        default,
                        selectors,
                        selected_if,
                        providers,
                        predicates,
                        value_cache: std::cell::RefCell::new(None),
                        mapping_cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::Enum(node));
                }
                NodeDecl::Boolean {
                    name,
                    meta,
                    addressing,
                    len,
                    access,
                    bitfield,
                    selectors,
                    selected_if,
                    pvalue,
                    on_value,
                    off_value,
                    cachable,
                    predicates,
                } => {
                    if let Some(ref addr) = addressing {
                        register_addressing_dependency(&mut dependents, &name, addr);
                    }
                    if let Some(ref pv) = pvalue {
                        dependents.entry(pv.clone()).or_default().push(name.clone());
                    }
                    for (selector, _) in &selected_if {
                        dependents
                            .entry(selector.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = BooleanNode {
                        name: name.clone(),
                        meta,
                        addressing,
                        len,
                        access,
                        bitfield,
                        selectors,
                        selected_if,
                        pvalue,
                        on_value,
                        off_value,
                        cachable,
                        predicates,
                        cache: std::cell::RefCell::new(None),
                        raw_cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::Boolean(node));
                }
                NodeDecl::Command {
                    name,
                    meta,
                    address,
                    len,
                    pvalue,
                    command_value,
                    predicates,
                } => {
                    if let Some(ref pv) = pvalue {
                        dependents.entry(pv.clone()).or_default().push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = CommandNode {
                        name: name.clone(),
                        meta,
                        address,
                        len,
                        pvalue,
                        command_value,
                        predicates,
                    };
                    nodes.insert(name, Node::Command(node));
                }
                NodeDecl::Category {
                    name,
                    meta,
                    children,
                    predicates,
                } => {
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = CategoryNode {
                        name: name.clone(),
                        meta,
                        children,
                        predicates,
                    };
                    nodes.insert(name, Node::Category(node));
                }
                NodeDecl::SwissKnife(decl) => {
                    let name = decl.name;
                    let meta = decl.meta;
                    let expr = decl.expr;
                    let variables = decl.variables;
                    let output = decl.output;
                    let predicates = decl.predicates;
                    let ast = parse_expression(&expr).map_err(|err| GenApiError::ExprParse {
                        name: name.clone(),
                        msg: err.to_string(),
                    })?;
                    let mut used = HashSet::new();
                    collect_identifiers(&ast, &mut used);
                    for ident in &used {
                        if !variables.iter().any(|(var, _)| var == ident) {
                            return Err(GenApiError::UnknownVariable {
                                name: name.clone(),
                                var: ident.clone(),
                            });
                        }
                    }
                    for (_, provider) in &variables {
                        dependents
                            .entry(provider.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    register_predicate_dependencies(&mut dependents, &name, &predicates);
                    register_invalidator_dependency(&mut dependents, &name, &meta);
                    let node = SkNode {
                        name: name.clone(),
                        meta,
                        output,
                        ast,
                        vars: variables,
                        predicates,
                        cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::SwissKnife(node));
                }
                NodeDecl::Converter(decl) => {
                    let name = decl.name;
                    let ast_to = parse_expression(&decl.formula_to).map_err(|err| {
                        GenApiError::ExprParse {
                            name: name.clone(),
                            msg: format!("FormulaTo: {err}"),
                        }
                    })?;
                    let ast_from = parse_expression(&decl.formula_from).map_err(|err| {
                        GenApiError::ExprParse {
                            name: name.clone(),
                            msg: format!("FormulaFrom: {err}"),
                        }
                    })?;
                    // Register dependencies for all variable providers
                    for (_, provider) in &decl.variables_to {
                        dependents
                            .entry(provider.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    for (_, provider) in &decl.variables_from {
                        if !decl.variables_to.iter().any(|(_, p)| p == provider) {
                            dependents
                                .entry(provider.clone())
                                .or_default()
                                .push(name.clone());
                        }
                    }
                    // Also depend on p_value
                    dependents
                        .entry(decl.p_value.clone())
                        .or_default()
                        .push(name.clone());
                    register_predicate_dependencies(&mut dependents, &name, &decl.predicates);
                    register_invalidator_dependency(&mut dependents, &name, &decl.meta);
                    let node = ConverterNode {
                        name: name.clone(),
                        meta: decl.meta,
                        p_value: decl.p_value,
                        ast_to,
                        ast_from,
                        vars_to: decl.variables_to,
                        vars_from: decl.variables_from,
                        unit: decl.unit,
                        output: decl.output,
                        predicates: decl.predicates,
                        cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::Converter(node));
                }
                NodeDecl::IntConverter(decl) => {
                    let name = decl.name;
                    let ast_to = parse_expression(&decl.formula_to).map_err(|err| {
                        GenApiError::ExprParse {
                            name: name.clone(),
                            msg: format!("FormulaTo: {err}"),
                        }
                    })?;
                    let ast_from = parse_expression(&decl.formula_from).map_err(|err| {
                        GenApiError::ExprParse {
                            name: name.clone(),
                            msg: format!("FormulaFrom: {err}"),
                        }
                    })?;
                    for (_, provider) in &decl.variables_to {
                        dependents
                            .entry(provider.clone())
                            .or_default()
                            .push(name.clone());
                    }
                    for (_, provider) in &decl.variables_from {
                        if !decl.variables_to.iter().any(|(_, p)| p == provider) {
                            dependents
                                .entry(provider.clone())
                                .or_default()
                                .push(name.clone());
                        }
                    }
                    dependents
                        .entry(decl.p_value.clone())
                        .or_default()
                        .push(name.clone());
                    register_predicate_dependencies(&mut dependents, &name, &decl.predicates);
                    register_invalidator_dependency(&mut dependents, &name, &decl.meta);
                    let node = IntConverterNode {
                        name: name.clone(),
                        meta: decl.meta,
                        p_value: decl.p_value,
                        ast_to,
                        ast_from,
                        vars_to: decl.variables_to,
                        vars_from: decl.variables_from,
                        unit: decl.unit,
                        predicates: decl.predicates,
                        cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::IntConverter(node));
                }
                NodeDecl::String(decl) => {
                    let name = decl.name;
                    register_addressing_dependency(&mut dependents, &name, &decl.addressing);
                    register_predicate_dependencies(&mut dependents, &name, &decl.predicates);
                    register_invalidator_dependency(&mut dependents, &name, &decl.meta);
                    let node = StringNode {
                        name: name.clone(),
                        meta: decl.meta,
                        addressing: decl.addressing,
                        access: decl.access,
                        cachable: decl.cachable,
                        predicates: decl.predicates,
                        cache: std::cell::RefCell::new(None),
                    };
                    nodes.insert(name, Node::String(node));
                }
            }
        }

        Ok(NodeMap {
            version: model.version,
            nodes,
            dependents,
            generation: Cell::new(0),
        })
    }

    /// Read an integer feature value using the provided transport.
    pub fn get_integer(&self, name: &str, io: &dyn RegisterIo) -> Result<i64, GenApiError> {
        if let Some(output) = self.nodes.get(name).and_then(|node| match node {
            Node::SwissKnife(sk) => Some(sk.output),
            _ => None,
        }) {
            return match output {
                SkOutput::Integer => {
                    let node = match self.nodes.get(name) {
                        Some(Node::SwissKnife(node)) => node,
                        _ => unreachable!("node vanished during lookup"),
                    };
                    let mut stack = HashSet::new();
                    let value = self.evaluate_swissknife(node, io, &mut stack)?;
                    round_to_i64(name, value)
                }
                SkOutput::Float => Err(GenApiError::Type(name.to_string())),
            };
        }
        if matches!(self.nodes.get(name), Some(Node::IntConverter(_))) {
            return self.get_int_converter(name, io);
        }
        let node = self.get_integer_node(name)?;
        ensure_readable(&node.access, name)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        // Registerless (local) node: the value lives in the cache, defaulting
        // to the static <Value>. Prefer the cache so writes are observable.
        if node.pvalue.is_none() && node.addressing.is_none() {
            if let Some(v) = *node.cache.borrow() {
                return Ok(v);
            }
            if let Some(v) = node.value {
                return Ok(v);
            }
        }
        // Return static value if present.
        if let Some(v) = node.value {
            return Ok(v);
        }
        // Delegate to pValue node if present.
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            return self.get_integer(&pv, io);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if node.cachable != Cachable::NoCache
            && let Some(value) = *node.cache.borrow()
        {
            return Ok(value);
        }
        let raw = io.read(address, len as usize).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        let value = if let Some(bitfield) = node.bitfield {
            let extracted = extract(&raw, bitfield).map_err(|err| map_bitops_error(name, err))?;
            interpret_bitfield_value(name, extracted, bitfield.bit_length, node.min < 0)?
        } else {
            bytes_to_i64(name, &raw)?
        };
        debug!(node = %name, raw = value, "read integer feature");
        if node.cachable != Cachable::NoCache {
            node.cache.replace(Some(value));
            node.raw_cache.replace(Some(raw));
        }
        Ok(value)
    }

    /// Write an integer feature and update dependent caches.
    pub fn set_integer(
        &mut self,
        name: &str,
        value: i64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        if matches!(self.nodes.get(name), Some(Node::IntConverter(_))) {
            return self.set_int_converter(name, value, io);
        }
        let node = self.get_integer_node(name)?;
        ensure_writable(&node.access, name)?;
        self.ensure_not_locked(name, io)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            return self.set_integer(&pv, value, io);
        }
        // Registerless (local) node: store the value in the cache only — no
        // register IO. Standard GenICam behaviour for software flags such as
        // `TLParamsLocked`.
        if node.addressing.is_none() {
            if value < node.min || value > node.max {
                return Err(GenApiError::Range(name.to_string()));
            }
            if let Some(inc) = node.inc
                && inc != 0
                && (value - node.min) % inc != 0
            {
                return Err(GenApiError::Range(name.to_string()));
            }
            node.cache.replace(Some(value));
            self.invalidate_dependents(name);
            return Ok(());
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if value < node.min || value > node.max {
            return Err(GenApiError::Range(name.to_string()));
        }
        if let Some(inc) = node.inc
            && inc != 0
            && (value - node.min) % inc != 0
        {
            return Err(GenApiError::Range(name.to_string()));
        }
        if let Some(bitfield) = node.bitfield {
            let encoded = encode_bitfield_value(name, value, bitfield.bit_length, node.min < 0)?;
            let mut raw = get_raw_or_read(&node.raw_cache, io, address, len)?;
            insert(&mut raw, bitfield, encoded).map_err(|err| map_bitops_error(name, err))?;
            debug!(node = %name, raw = value, "write integer feature");
            io.write(address, &raw).map_err(|err| match err {
                GenApiError::Io(_) => err,
                other => other,
            })?;
            node.cache.replace(Some(value));
            node.raw_cache.replace(Some(raw));
        } else {
            let bytes = i64_to_bytes(name, value, len)?;
            debug!(node = %name, raw = value, "write integer feature");
            io.write(address, &bytes).map_err(|err| match err {
                GenApiError::Io(_) => err,
                other => other,
            })?;
            node.cache.replace(Some(value));
            node.raw_cache.replace(Some(bytes));
        }
        self.invalidate_dependents(name);
        Ok(())
    }

    /// Read a floating point feature.
    pub fn get_float(&self, name: &str, io: &dyn RegisterIo) -> Result<f64, GenApiError> {
        if let Some(output) = self.nodes.get(name).and_then(|node| match node {
            Node::SwissKnife(sk) => Some(sk.output),
            _ => None,
        }) {
            return match output {
                SkOutput::Float => {
                    let node = match self.nodes.get(name) {
                        Some(Node::SwissKnife(node)) => node,
                        _ => unreachable!("node vanished during lookup"),
                    };
                    let mut stack = HashSet::new();
                    let value = self.evaluate_swissknife(node, io, &mut stack)?;
                    Ok(value)
                }
                SkOutput::Integer => self.get_integer(name, io).map(|v| v as f64),
            };
        }
        if matches!(self.nodes.get(name), Some(Node::Converter(_))) {
            return self.get_converter(name, io);
        }
        let node = self.get_float_node(name)?;
        ensure_readable(&node.access, name)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            return self.get_float(&pv, io);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if node.cachable != Cachable::NoCache
            && let Some(value) = *node.cache.borrow()
        {
            return Ok(value);
        }
        let raw = io.read(address, len as usize).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        let value = match node.encoding {
            FloatEncoding::Ieee754 => {
                let v = decode_ieee754(name, &raw, node.byte_order)?;
                debug!(node = %name, value = v, "read float feature (ieee754)");
                v
            }
            FloatEncoding::ScaledInteger => {
                let raw_value = bytes_to_i64(name, &raw)?;
                let v = apply_scale(node, raw_value as f64);
                debug!(node = %name, raw = raw_value, value = v, "read float feature (scaled)");
                v
            }
        };
        if node.cachable != Cachable::NoCache {
            node.cache.replace(Some(value));
        }
        Ok(value)
    }

    /// Write a floating point feature using the scale/offset conversion.
    pub fn set_float(
        &mut self,
        name: &str,
        value: f64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        if matches!(self.nodes.get(name), Some(Node::Converter(_))) {
            return self.set_converter(name, value, io);
        }
        let node = self.get_float_node(name)?;
        ensure_writable(&node.access, name)?;
        self.ensure_not_locked(name, io)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            return self.set_float(&pv, value, io);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if value < node.min || value > node.max {
            return Err(GenApiError::Range(name.to_string()));
        }
        let bytes = match node.encoding {
            FloatEncoding::Ieee754 => {
                let bytes = encode_ieee754(name, value, len, node.byte_order)?;
                debug!(node = %name, value, "write float feature (ieee754)");
                bytes
            }
            FloatEncoding::ScaledInteger => {
                let raw = encode_float(node, value)?;
                let bytes = i64_to_bytes(name, raw, len)?;
                debug!(node = %name, raw, value, "write float feature (scaled)");
                bytes
            }
        };
        io.write(address, &bytes).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        node.cache.replace(Some(value));
        self.invalidate_dependents(name);
        Ok(())
    }

    /// Read an enumeration feature returning the symbolic entry name.
    pub fn get_enum(&self, name: &str, io: &dyn RegisterIo) -> Result<String, GenApiError> {
        let node = self.get_enum_node(name)?;
        ensure_readable(&node.access, name)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        // When pValue is set, read the integer from the delegate node.
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            let nocache = self.is_nocache(name);
            if !nocache
                && let Some(value) = node.value_cache.borrow().clone()
            {
                return Ok(value);
            }
            let raw_value = self.get_integer(&pv, io)?;
            let entry = self.lookup_enum_entry(node, raw_value, io)?;
            if !nocache {
                node.value_cache.replace(Some(entry.clone()));
            }
            return Ok(entry);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if let Some(value) = node.value_cache.borrow().clone() {
            return Ok(value);
        }
        let raw = io.read(address, len as usize).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        let raw_value = bytes_to_i64(name, &raw)?;
        let entry = self.lookup_enum_entry(node, raw_value, io)?;
        debug!(node = %name, raw = raw_value, entry = %entry, "read enum feature");
        node.value_cache.replace(Some(entry.clone()));
        Ok(entry)
    }

    /// Write an enumeration entry.
    pub fn set_enum(
        &mut self,
        name: &str,
        entry: &str,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        let node = self.get_enum_node(name)?;
        ensure_writable(&node.access, name)?;
        self.ensure_not_locked(name, io)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            let entry_decl = node
                .entries
                .iter()
                .find(|candidate| candidate.name == entry)
                .ok_or_else(|| GenApiError::EnumNoSuchEntry {
                    node: name.to_string(),
                    entry: entry.to_string(),
                })?;
            let raw_value = self.resolve_enum_entry_value(node, entry_decl, io)?;
            let entry_str = entry.to_string();
            // Re-borrow node after mutable self call.
            self.set_integer(&pv, raw_value, io)?;
            let node = self.get_enum_node(name)?;
            node.value_cache.replace(Some(entry_str));
            node.invalidate();
            self.invalidate_dependents(name);
            return Ok(());
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        let entry_decl = node
            .entries
            .iter()
            .find(|candidate| candidate.name == entry)
            .ok_or_else(|| GenApiError::EnumNoSuchEntry {
                node: name.to_string(),
                entry: entry.to_string(),
            })?;
        let raw = self.resolve_enum_entry_value(node, entry_decl, io)?;
        let bytes = i64_to_bytes(name, raw, len)?;
        debug!(node = %name, raw, entry, "write enum feature");
        io.write(address, &bytes).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        node.value_cache.replace(None);
        self.invalidate_dependents(name);
        Ok(())
    }

    /// List the available entry names for an enumeration feature.
    pub fn enum_entries(&self, name: &str) -> Result<Vec<String>, GenApiError> {
        let node = self.get_enum_node(name)?;
        if let Some(mapping) = node.mapping_cache.borrow().as_ref() {
            let mut names: Vec<_> = mapping.by_name.keys().cloned().collect();
            names.sort();
            names.dedup();
            return Ok(names);
        }
        let mut names: Vec<_> = node
            .entries
            .iter()
            .map(|entry| entry.name.clone())
            .collect();
        names.sort();
        names.dedup();
        Ok(names)
    }

    /// Evaluate `pIsImplemented` for `name`, returning `true` when the feature
    /// is implemented by the device.
    ///
    /// Absent `pIsImplemented` defaults to `true` (matching the GenICam spec:
    /// an undeclared predicate means "always implemented"). Evaluation errors
    /// propagate to the caller so bad XML is visible rather than silently
    /// reported as implemented.
    pub fn is_implemented(&self, name: &str, io: &dyn RegisterIo) -> Result<bool, GenApiError> {
        let prefs = self.predicate_refs(name)?;
        match &prefs.p_is_implemented {
            None => Ok(true),
            Some(provider) => self.eval_predicate_ref(name, provider, io),
        }
    }

    /// Evaluate `pIsAvailable` plus selector gating for `name`.
    ///
    /// Returns `false` when the feature is not implemented, when
    /// `pIsAvailable` evaluates to zero, or when any `selected_if` rule is
    /// violated by the current selector value. Callers that want pure XML
    /// gating without selector checks should use [`NodeMap::is_implemented`]
    /// instead.
    pub fn is_available(&self, name: &str, io: &dyn RegisterIo) -> Result<bool, GenApiError> {
        if !self.is_implemented(name, io)? {
            return Ok(false);
        }
        let prefs = self.predicate_refs(name)?;
        if let Some(provider) = &prefs.p_is_available
            && !self.eval_predicate_ref(name, provider, io)?
        {
            return Ok(false);
        }
        let selected_if = self
            .nodes
            .get(name)
            .and_then(Self::selected_if_slice)
            .unwrap_or(&[]);
        self.selectors_allow(selected_if, io)
    }

    /// Return the effective [`AccessMode`] for `name` given the current
    /// device state.
    ///
    /// - If the feature is unavailable (see [`NodeMap::is_available`]), the
    ///   function returns `AccessMode::RO` — we cannot report "NA" without
    ///   introducing a new variant, and Studio's wire protocol carries the
    ///   availability flag separately.
    /// - If `pIsLocked` evaluates truthy, `RW` downgrades to `RO`; `RO` and
    ///   `WO` are unaffected.
    /// - Otherwise the statically declared access mode applies.
    pub fn effective_access_mode(
        &self,
        name: &str,
        io: &dyn RegisterIo,
    ) -> Result<AccessMode, GenApiError> {
        let node = self
            .nodes
            .get(name)
            .ok_or_else(|| GenApiError::NodeNotFound(name.to_string()))?;
        let base = node.access_mode().unwrap_or(AccessMode::RO);
        if !self.is_available(name, io)? {
            return Ok(AccessMode::RO);
        }
        let prefs = self.predicate_refs(name)?;
        if let Some(provider) = &prefs.p_is_locked
            && self.eval_predicate_ref(name, provider, io)?
        {
            return Ok(match base {
                AccessMode::RW => AccessMode::RO,
                other => other,
            });
        }
        Ok(base)
    }

    /// Return the subset of enum entries currently reported as available by
    /// the device, or the full static list when no entry declares an
    /// `pIsImplemented`/`pIsAvailable`.
    ///
    /// Falling back to the full list preserves current behaviour for XMLs
    /// that don't gate individual entries, so callers stop seeing the stale
    /// static list when the new predicates are added and otherwise behave as
    /// before.
    pub fn available_enum_entries(
        &self,
        name: &str,
        io: &dyn RegisterIo,
    ) -> Result<Vec<String>, GenApiError> {
        let node = self.get_enum_node(name)?;
        let any_entry_predicate = node.entries.iter().any(|e| !e.predicates.is_empty());
        if !any_entry_predicate {
            return self.enum_entries(name);
        }
        let mut out = Vec::new();
        for entry in &node.entries {
            if let Some(provider) = &entry.predicates.p_is_implemented
                && !self.eval_predicate_ref(name, provider, io)?
            {
                continue;
            }
            if let Some(provider) = &entry.predicates.p_is_available
                && !self.eval_predicate_ref(name, provider, io)?
            {
                continue;
            }
            out.push(entry.name.clone());
        }
        out.sort();
        out.dedup();
        Ok(out)
    }

    fn predicate_refs(&self, name: &str) -> Result<&PredicateRefs, GenApiError> {
        self.nodes
            .get(name)
            .map(Node::predicates)
            .ok_or_else(|| GenApiError::NodeNotFound(name.to_string()))
    }

    /// Evaluate a `pIs*` reference by reading the target node as an integer
    /// truthy value.
    ///
    /// `ctx` is the node that owns the predicate; it is used for diagnostics
    /// and cycle detection so a predicate that accidentally resolves back to
    /// its own owner fails fast rather than recursing. Providers can be any
    /// numeric-resolvable node: Integer, Boolean, Enum (integer form),
    /// SwissKnife, or a Converter.
    fn eval_predicate_ref(
        &self,
        ctx: &str,
        provider: &str,
        io: &dyn RegisterIo,
    ) -> Result<bool, GenApiError> {
        if provider == ctx {
            return Err(GenApiError::ExprEval {
                name: ctx.to_string(),
                msg: "predicate references the node it gates".into(),
            });
        }
        let mut stack = HashSet::new();
        stack.insert(ctx.to_string());
        let value = self.resolve_numeric(provider, io, &mut stack)?;
        trace!(node = %ctx, provider, value, "predicate eval");
        Ok(value != 0.0)
    }

    /// Reject writes to nodes whose `pIsLocked` predicate currently evaluates
    /// truthy. A locked node is effectively read-only (GenICam `pIsLocked`
    /// downgrades `RW` to `RO`), so a write attempt must fail rather than
    /// silently succeed in our cache while the device rejects the write.
    fn ensure_not_locked(&self, name: &str, io: &dyn RegisterIo) -> Result<(), GenApiError> {
        let prefs = self.predicate_refs(name)?;
        if let Some(provider) = &prefs.p_is_locked
            && self.eval_predicate_ref(name, provider, io)?
        {
            return Err(GenApiError::Access(format!("node '{name}' is locked")));
        }
        Ok(())
    }

    /// Return `true` if `name` (following `pValue` chains) resolves to a
    /// register with `Cachable::NoCache`.
    fn is_nocache(&self, name: &str) -> bool {
        let mut current = name.to_string();
        let mut visited = HashSet::new();
        loop {
            if !visited.insert(current.clone()) {
                return false;
            }
            match self.nodes.get(&current) {
                Some(Node::Integer(n)) => {
                    if n.cachable == Cachable::NoCache {
                        return true;
                    }
                    match &n.pvalue {
                        Some(pv) => current = pv.clone(),
                        None => return false,
                    }
                }
                Some(Node::Float(n)) => {
                    if n.cachable == Cachable::NoCache {
                        return true;
                    }
                    match &n.pvalue {
                        Some(pv) => current = pv.clone(),
                        None => return false,
                    }
                }
                Some(Node::Boolean(n)) => {
                    if n.cachable == Cachable::NoCache {
                        return true;
                    }
                    match &n.pvalue {
                        Some(pv) => current = pv.clone(),
                        None => return false,
                    }
                }
                Some(Node::String(n)) => return n.cachable == Cachable::NoCache,
                Some(Node::Enum(n)) => match &n.pvalue {
                    Some(pv) => current = pv.clone(),
                    None => return false,
                },
                Some(Node::Converter(n)) => current = n.p_value.clone(),
                Some(Node::IntConverter(n)) => current = n.p_value.clone(),
                _ => return false,
            }
        }
    }

    /// Non-erroring cousin of [`NodeMap::ensure_selectors`] — returns `Ok(false)`
    /// when a selector gating rule rejects the current state, rather than
    /// converting that into a [`GenApiError::Unavailable`].
    fn selectors_allow(
        &self,
        rules: &[(String, Vec<String>)],
        io: &dyn RegisterIo,
    ) -> Result<bool, GenApiError> {
        for (selector, allowed) in rules {
            if allowed.is_empty() {
                continue;
            }
            let current = self.get_selector_value(selector, io)?;
            if !allowed.iter().any(|v| v == &current) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn selected_if_slice(node: &Node) -> Option<&[(String, Vec<String>)]> {
        match node {
            Node::Integer(n) => Some(&n.selected_if),
            Node::Float(n) => Some(&n.selected_if),
            Node::Enum(n) => Some(&n.selected_if),
            Node::Boolean(n) => Some(&n.selected_if),
            _ => None,
        }
    }

    /// Read a boolean feature.
    pub fn get_bool(&self, name: &str, io: &dyn RegisterIo) -> Result<bool, GenApiError> {
        let node = self.get_bool_node(name)?;
        ensure_readable(&node.access, name)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            let raw = self.get_integer(&pv, io)?;
            let on = node.on_value.unwrap_or(1);
            return Ok(raw == on);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let bitfield = node
            .bitfield
            .ok_or_else(|| GenApiError::Parse(format!("{name}: boolean without bitfield")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        if node.cachable != Cachable::NoCache
            && let Some(value) = *node.cache.borrow()
        {
            return Ok(value);
        }
        let raw = io.read(address, len as usize).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        let raw_value = extract(&raw, bitfield).map_err(|err| map_bitops_error(name, err))?;
        let value = raw_value != 0;
        debug!(node = %name, raw = raw_value, value, "read boolean feature");
        if node.cachable != Cachable::NoCache {
            node.cache.replace(Some(value));
            node.raw_cache.replace(Some(raw));
        }
        Ok(value)
    }

    /// Write a boolean feature.
    pub fn set_bool(
        &mut self,
        name: &str,
        value: bool,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        let node = self.get_bool_node(name)?;
        ensure_writable(&node.access, name)?;
        self.ensure_not_locked(name, io)?;
        self.ensure_selectors(name, &node.selected_if, io)?;
        if let Some(ref pv) = node.pvalue {
            let pv = pv.clone();
            let on = node.on_value.unwrap_or(1);
            let off = node.off_value.unwrap_or(0);
            let raw = if value { on } else { off };
            return self.set_integer(&pv, raw, io);
        }
        let addressing = node
            .addressing
            .as_ref()
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no addressing or pValue")))?;
        let bitfield = node
            .bitfield
            .ok_or_else(|| GenApiError::Parse(format!("{name}: boolean without bitfield")))?;
        let (address, len) = self.resolve_address(name, addressing, io)?;
        let encoded = if value { 1 } else { 0 };
        let mut raw = get_raw_or_read(&node.raw_cache, io, address, len)?;
        insert(&mut raw, bitfield, encoded).map_err(|err| map_bitops_error(name, err))?;
        debug!(node = %name, raw = encoded, value, "write boolean feature");
        io.write(address, &raw).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        node.cache.replace(Some(value));
        node.raw_cache.replace(Some(raw));
        self.invalidate_dependents(name);
        Ok(())
    }

    /// Execute a command feature by writing a value to the command register.
    pub fn exec_command(&mut self, name: &str, io: &dyn RegisterIo) -> Result<(), GenApiError> {
        self.ensure_not_locked(name, io)?;
        let node = self.get_command_node(name)?;
        // Determine the value to write and the target.
        let cmd_value = node.command_value.unwrap_or(1);

        if let Some(ref pv) = node.pvalue {
            // Delegate to the pValue node.
            let pv = pv.clone();
            debug!(node = %name, "execute command via pValue");
            return self.set_integer(&pv, cmd_value, io);
        }

        let address = node
            .address
            .ok_or_else(|| GenApiError::NodeNotFound(format!("{name}: no address or pValue")))?;
        if node.len == 0 {
            return Err(GenApiError::Parse(format!(
                "command node {name} has zero length"
            )));
        }
        let data = i64_to_bytes(name, cmd_value, node.len)?;
        debug!(node = %name, "execute command");
        io.write(address, &data).map_err(|err| match err {
            GenApiError::Io(_) => err,
            other => other,
        })?;
        self.invalidate_dependents(name);
        Ok(())
    }

    fn get_integer_node(&self, name: &str) -> Result<&IntegerNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Integer(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_float_node(&self, name: &str) -> Result<&FloatNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Float(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_enum_node(&self, name: &str) -> Result<&EnumNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Enum(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_bool_node(&self, name: &str) -> Result<&BooleanNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Boolean(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_command_node(&self, name: &str) -> Result<&CommandNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Command(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn ensure_selectors(
        &self,
        node_name: &str,
        rules: &[(String, Vec<String>)],
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        for (selector, allowed) in rules {
            if allowed.is_empty() {
                continue;
            }
            let current = self.get_selector_value(selector, io)?;
            if !allowed.iter().any(|value| value == &current) {
                return Err(GenApiError::Unavailable(format!(
                    "node '{node_name}' unavailable for selector '{selector}={current}'"
                )));
            }
        }
        Ok(())
    }

    fn lookup_enum_entry(
        &self,
        node: &EnumNode,
        raw_value: i64,
        io: &dyn RegisterIo,
    ) -> Result<String, GenApiError> {
        {
            let mut cache = node.mapping_cache.borrow_mut();
            if cache.is_none() {
                *cache = Some(self.build_enum_mapping(node, io)?);
            }
            if let Some(mapping) = cache.as_ref()
                && let Some(entry) = mapping.by_value.get(&raw_value)
            {
                return Ok(entry.clone());
            }
            *cache = Some(self.build_enum_mapping(node, io)?);
            if let Some(mapping) = cache.as_ref()
                && let Some(entry) = mapping.by_value.get(&raw_value)
            {
                return Ok(entry.clone());
            }
        }
        Err(GenApiError::EnumValueUnknown {
            node: node.name.clone(),
            value: raw_value,
        })
    }

    fn build_enum_mapping(
        &self,
        node: &EnumNode,
        io: &dyn RegisterIo,
    ) -> Result<EnumMapping, GenApiError> {
        let mut by_value = HashMap::new();
        let mut by_name = HashMap::new();

        for entry in &node.entries {
            let value = self.resolve_enum_entry_value(node, entry, io)?;
            match by_value.entry(value) {
                HashMapEntry::Vacant(slot) => {
                    slot.insert(entry.name.clone());
                }
                HashMapEntry::Occupied(existing) => {
                    warn!(
                        enum_node = %node.name,
                        value,
                        kept = %existing.get(),
                        dropped = %entry.name,
                        "duplicate enum value"
                    );
                }
            }
            by_name.insert(entry.name.clone(), value);
        }

        let mut summary: Vec<_> = by_value
            .iter()
            .map(|(value, name)| (*value, name.clone()))
            .collect();
        summary.sort_by_key(|(value, _)| *value);
        debug!(node = %node.name, entries = ?summary, "build enum mapping");

        Ok(EnumMapping { by_value, by_name })
    }

    fn resolve_enum_entry_value(
        &self,
        node: &EnumNode,
        entry: &EnumEntryDecl,
        io: &dyn RegisterIo,
    ) -> Result<i64, GenApiError> {
        match &entry.value {
            EnumValueSrc::Literal(value) => Ok(*value),
            EnumValueSrc::FromNode(provider) => {
                let value = self.get_integer(provider, io)?;
                trace!(
                    enum_node = %node.name,
                    entry = %entry.name,
                    provider = %provider,
                    value,
                    "resolved enum entry from provider"
                );
                Ok(value)
            }
        }
    }

    fn resolve_address(
        &self,
        node_name: &str,
        addressing: &Addressing,
        io: &dyn RegisterIo,
    ) -> Result<(u64, u32), GenApiError> {
        let mut address: u64 = 0;
        for term in &addressing.terms {
            let contribution = match term {
                AddressTerm::Fixed(value) => *value,
                AddressTerm::PAddress(node) => {
                    let mut stack = HashSet::new();
                    let value = self.resolve_numeric(node, io, &mut stack)?;
                    let addr_i64 = round_to_i64(node, value)?;
                    // A `<pAddress>` contribution may legitimately be zero (an
                    // offset term such as `INDEX * 4` with INDEX = 0). Only
                    // negative values are invalid (addresses are unsigned).
                    u64::try_from(addr_i64).map_err(|_| GenApiError::BadIndirectAddress {
                        name: node_name.to_string(),
                        addr: addr_i64,
                    })?
                }
                AddressTerm::IntSwissKnife(sk) => {
                    let value = self.evaluate_address_swissknife(sk, io)?;
                    u64::try_from(value).map_err(|_| GenApiError::BadIndirectAddress {
                        name: node_name.to_string(),
                        addr: value,
                    })?
                }
                AddressTerm::PIndex { node, offset } => {
                    let mut stack = HashSet::new();
                    let index = round_to_i64(node, self.resolve_numeric(node, io, &mut stack)?)?;
                    let offset = if *offset == 0 {
                        addressing.len as i64
                    } else {
                        *offset as i64
                    };
                    let scaled = index.checked_mul(offset).ok_or_else(|| {
                        GenApiError::BadIndirectAddress {
                            name: node_name.to_string(),
                            addr: index,
                        }
                    })?;
                    u64::try_from(scaled).map_err(|_| GenApiError::BadIndirectAddress {
                        name: node_name.to_string(),
                        addr: scaled,
                    })?
                }
            };
            address = address.checked_add(contribution).ok_or_else(|| {
                GenApiError::BadIndirectAddress {
                    name: node_name.to_string(),
                    addr: contribution as i64,
                }
            })?;
        }
        debug!(
            node = %node_name,
            address = format_args!("0x{address:X}"),
            len = addressing.len,
            "resolve address (sum of {} terms)",
            addressing.terms.len()
        );
        Ok((address, addressing.len))
    }

    /// Evaluate an embedded `<IntSwissKnife>` address contribution.
    fn evaluate_address_swissknife(
        &self,
        sk: &IntSwissKnifeTerm,
        io: &dyn RegisterIo,
    ) -> Result<i64, GenApiError> {
        let ast = parse_expression(&sk.expr).map_err(|err| GenApiError::ExprParse {
            name: sk.name.clone(),
            msg: err.to_string(),
        })?;
        let mut values: HashMap<String, f64> = HashMap::new();
        let mut stack = HashSet::new();
        for (var, provider) in &sk.variables {
            let value = self.resolve_numeric(provider, io, &mut stack)?;
            values.insert(var.clone(), value);
        }
        let mut resolver = |ident: &str| -> Result<f64, SkEvalError> {
            values
                .get(ident)
                .copied()
                .ok_or_else(|| SkEvalError::UnknownVariable(ident.to_string()))
        };
        let value = match eval_ast(&ast, &mut resolver) {
            Ok(value) => value,
            Err(SkEvalError::UnknownVariable(var)) => {
                return Err(GenApiError::UnknownVariable {
                    name: sk.name.clone(),
                    var,
                });
            }
            Err(SkEvalError::DivisionByZero) => {
                return Err(GenApiError::ExprEval {
                    name: sk.name.clone(),
                    msg: "division by zero".into(),
                });
            }
            Err(SkEvalError::UnknownFunction(func)) => {
                return Err(GenApiError::ExprEval {
                    name: sk.name.clone(),
                    msg: format!("unknown function: {func}"),
                });
            }
            Err(SkEvalError::ArityMismatch {
                name: func,
                expected,
                got,
            }) => {
                return Err(GenApiError::ExprEval {
                    name: sk.name.clone(),
                    msg: format!("function {func} expects {expected} args, got {got}"),
                });
            }
        };
        round_to_i64(&sk.name, value)
    }

    fn get_selector_value(
        &self,
        selector: &str,
        io: &dyn RegisterIo,
    ) -> Result<String, GenApiError> {
        match self.nodes.get(selector) {
            Some(Node::Enum(_)) => self.get_enum(selector, io),
            Some(Node::Boolean(_)) => Ok(self.get_bool(selector, io)?.to_string()),
            Some(Node::Integer(_)) => Ok(self.get_integer(selector, io)?.to_string()),
            Some(_) => Err(GenApiError::Parse(format!(
                "selector {selector} has unsupported type"
            ))),
            None => Err(GenApiError::NodeNotFound(selector.to_string())),
        }
    }

    fn evaluate_swissknife(
        &self,
        node: &SkNode,
        io: &dyn RegisterIo,
        stack: &mut HashSet<String>,
    ) -> Result<f64, GenApiError> {
        if let Some((value, generation)) = *node.cache.borrow()
            && generation == self.generation.get()
        {
            return Ok(value);
        }
        if !stack.insert(node.name.clone()) {
            stack.remove(&node.name);
            return Err(GenApiError::ExprEval {
                name: node.name.clone(),
                msg: "cyclic dependency".into(),
            });
        }
        let current_gen = self.generation.get();
        let result = (|| {
            let mut values: HashMap<String, f64> = HashMap::new();
            let mut inputs = Vec::new();
            for (var, provider) in &node.vars {
                let value = self.resolve_numeric(provider, io, stack)?;
                values.insert(var.clone(), value);
                inputs.push((var.clone(), value));
            }
            let mut resolver = |ident: &str| -> Result<f64, SkEvalError> {
                values
                    .get(ident)
                    .copied()
                    .ok_or_else(|| SkEvalError::UnknownVariable(ident.to_string()))
            };
            let value = match eval_ast(&node.ast, &mut resolver) {
                Ok(value) => value,
                Err(SkEvalError::UnknownVariable(var)) => {
                    return Err(GenApiError::UnknownVariable {
                        name: node.name.clone(),
                        var,
                    });
                }
                Err(SkEvalError::DivisionByZero) => {
                    return Err(GenApiError::ExprEval {
                        name: node.name.clone(),
                        msg: "division by zero".into(),
                    });
                }
                Err(SkEvalError::UnknownFunction(func)) => {
                    return Err(GenApiError::ExprEval {
                        name: node.name.clone(),
                        msg: format!("unknown function: {func}"),
                    });
                }
                Err(SkEvalError::ArityMismatch {
                    name: func,
                    expected,
                    got,
                }) => {
                    return Err(GenApiError::ExprEval {
                        name: node.name.clone(),
                        msg: format!("function {func} expects {expected} args, got {got}"),
                    });
                }
            };
            debug!(node = %node.name, inputs = ?inputs, output = value, "evaluate SwissKnife");
            Ok(value)
        })();
        stack.remove(&node.name);
        match result {
            Ok(value) => {
                node.cache.replace(Some((value, current_gen)));
                Ok(value)
            }
            Err(err) => Err(err),
        }
    }

    fn resolve_numeric(
        &self,
        provider: &str,
        io: &dyn RegisterIo,
        stack: &mut HashSet<String>,
    ) -> Result<f64, GenApiError> {
        match self.nodes.get(provider) {
            Some(Node::Integer(_)) => self.get_integer(provider, io).map(|v| v as f64),
            Some(Node::Float(_)) => self.get_float(provider, io),
            Some(Node::Boolean(_)) => Ok(if self.get_bool(provider, io)? {
                1.0
            } else {
                0.0
            }),
            Some(Node::Enum(_)) => self.get_enum_numeric(provider, io).map(|v| v as f64),
            Some(Node::SwissKnife(node)) => self.evaluate_swissknife(node, io, stack),
            Some(Node::Converter(node)) => self.evaluate_converter(node, io, stack),
            Some(Node::IntConverter(node)) => self
                .evaluate_int_converter(node, io, stack)
                .map(|v| v as f64),
            Some(_) => Err(GenApiError::Type(provider.to_string())),
            None => Err(GenApiError::NodeNotFound(provider.to_string())),
        }
    }

    fn get_enum_numeric(&self, name: &str, io: &dyn RegisterIo) -> Result<i64, GenApiError> {
        let entry = self.get_enum(name, io)?;
        let node = self.get_enum_node(name)?;
        {
            let mut mapping = node.mapping_cache.borrow_mut();
            if mapping.is_none() {
                *mapping = Some(self.build_enum_mapping(node, io)?);
            }
            if let Some(map) = mapping.as_ref()
                && let Some(value) = map.by_name.get(&entry)
            {
                return Ok(*value);
            }
        }
        Err(GenApiError::EnumNoSuchEntry {
            node: name.to_string(),
            entry,
        })
    }

    fn invalidate_dependents(&self, name: &str) {
        self.bump_generation();
        if let Some(children) = self.dependents.get(name) {
            let mut visited = HashSet::new();
            for child in children {
                self.invalidate_recursive(child, &mut visited);
            }
        }
    }

    fn invalidate_recursive(&self, name: &str, visited: &mut HashSet<String>) {
        if !visited.insert(name.to_string()) {
            return;
        }
        if let Some(node) = self.nodes.get(name) {
            node.invalidate_cache();
        }
        if let Some(children) = self.dependents.get(name) {
            for child in children {
                self.invalidate_recursive(child, visited);
            }
        }
    }

    fn bump_generation(&self) {
        let current = self.generation.get();
        self.generation.set(current.wrapping_add(1));
    }

    // ========================================================================
    // Converter/IntConverter/String support
    // ========================================================================

    fn get_converter_node(&self, name: &str) -> Result<&ConverterNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::Converter(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_int_converter_node(&self, name: &str) -> Result<&IntConverterNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::IntConverter(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    fn get_string_node(&self, name: &str) -> Result<&StringNode, GenApiError> {
        match self.nodes.get(name) {
            Some(Node::String(node)) => Ok(node),
            Some(_) => Err(GenApiError::Type(name.to_string())),
            None => Err(GenApiError::NodeNotFound(name.to_string())),
        }
    }

    /// Read a Converter feature value (float) using the provided transport.
    pub fn get_converter(&self, name: &str, io: &dyn RegisterIo) -> Result<f64, GenApiError> {
        let node = self.get_converter_node(name)?;
        if let Some((value, generation)) = *node.cache.borrow()
            && generation == self.generation.get()
        {
            return Ok(value);
        }
        let mut stack = HashSet::new();
        let value = self.evaluate_converter(node, io, &mut stack)?;
        node.cache.replace(Some((value, self.generation.get())));
        Ok(value)
    }

    /// Read an IntConverter feature value (integer) using the provided transport.
    pub fn get_int_converter(&self, name: &str, io: &dyn RegisterIo) -> Result<i64, GenApiError> {
        let node = self.get_int_converter_node(name)?;
        if let Some((value, generation)) = *node.cache.borrow()
            && generation == self.generation.get()
        {
            return Ok(value);
        }
        let mut stack = HashSet::new();
        let value = self.evaluate_int_converter(node, io, &mut stack)?;
        node.cache.replace(Some((value, self.generation.get())));
        Ok(value)
    }

    /// Read a String feature value using the provided transport.
    pub fn get_string(&self, name: &str, io: &dyn RegisterIo) -> Result<String, GenApiError> {
        let node = self.get_string_node(name)?;
        ensure_readable(&node.access, name)?;
        if node.cachable != Cachable::NoCache
            && let Some((ref value, generation)) = *node.cache.borrow()
            && generation == self.generation.get()
        {
            return Ok(value.clone());
        }
        let (address, len) = self.resolve_address(name, &node.addressing, io)?;
        let raw = io.read(address, len as usize)?;
        // Convert bytes to string, stopping at first null byte
        let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
        let value = String::from_utf8_lossy(&raw[..end]).to_string();
        if node.cachable != Cachable::NoCache {
            node.cache
                .replace(Some((value.clone(), self.generation.get())));
        }
        debug!(node = %name, value = %value, "get_string");
        Ok(value)
    }

    /// Write a String feature value using the provided transport.
    pub fn set_string(
        &self,
        name: &str,
        value: &str,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        let node = self.get_string_node(name)?;
        ensure_writable(&node.access, name)?;
        self.ensure_not_locked(name, io)?;
        let (address, len) = self.resolve_address(name, &node.addressing, io)?;
        // Build byte buffer with null termination
        let mut buf = vec![0u8; len as usize];
        let bytes = value.as_bytes();
        let copy_len = bytes.len().min(len as usize);
        buf[..copy_len].copy_from_slice(&bytes[..copy_len]);
        io.write(address, &buf)?;
        node.cache
            .replace(Some((value.to_string(), self.generation.get())));
        self.invalidate_dependents(name);
        debug!(node = %name, value = %value, "set_string");
        Ok(())
    }

    /// Write a Converter feature (float) by evaluating `FormulaTo` (user→raw)
    /// and writing the raw result to the converter's `pValue` node.
    pub fn set_converter(
        &mut self,
        name: &str,
        value: f64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        let (ast, vars, p_value) = {
            let node = self.get_converter_node(name)?;
            (node.ast_to.clone(), node.vars_to.clone(), node.p_value.clone())
        };
        let raw = self.eval_formula_to(&ast, &vars, name, value, io)?;
        self.write_float_target(&p_value, raw, io)?;
        self.invalidate_dependents(name);
        Ok(())
    }

    /// Write an IntConverter feature (integer) by evaluating `FormulaTo`
    /// (user→raw) and writing the raw result to the converter's `pValue` node.
    pub fn set_int_converter(
        &mut self,
        name: &str,
        value: i64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        let (ast, vars, p_value) = {
            let node = self.get_int_converter_node(name)?;
            (node.ast_to.clone(), node.vars_to.clone(), node.p_value.clone())
        };
        let raw = self.eval_formula_to(&ast, &vars, name, value as f64, io)?;
        let raw_int = round_to_i64(name, raw)?;
        self.write_integer_target(&p_value, raw_int, io)?;
        self.invalidate_dependents(name);
        Ok(())
    }

    /// Evaluate a `FormulaTo` (user → raw) with `FROM` bound to `value`.
    fn eval_formula_to(
        &self,
        ast: &AstNode,
        vars: &[(String, String)],
        name: &str,
        value: f64,
        io: &dyn RegisterIo,
    ) -> Result<f64, GenApiError> {
        let mut values: HashMap<String, f64> = HashMap::new();
        let mut stack = HashSet::new();
        for (var, provider) in vars {
            if var == "FROM" {
                continue;
            }
            let v = self.resolve_numeric(provider, io, &mut stack)?;
            values.insert(var.clone(), v);
        }
        values.insert("FROM".to_string(), value);
        let mut resolver = |ident: &str| -> Result<f64, SkEvalError> {
            values
                .get(ident)
                .copied()
                .ok_or_else(|| SkEvalError::UnknownVariable(ident.to_string()))
        };
        match eval_ast(ast, &mut resolver) {
            Ok(value) => Ok(value),
            Err(SkEvalError::UnknownVariable(var)) => Err(GenApiError::UnknownVariable {
                name: name.to_string(),
                var,
            }),
            Err(SkEvalError::DivisionByZero) => Err(GenApiError::ExprEval {
                name: name.to_string(),
                msg: "division by zero".into(),
            }),
            Err(SkEvalError::UnknownFunction(func)) => Err(GenApiError::ExprEval {
                name: name.to_string(),
                msg: format!("unknown function: {func}"),
            }),
            Err(SkEvalError::ArityMismatch {
                name: func,
                expected,
                got,
            }) => Err(GenApiError::ExprEval {
                name: name.to_string(),
                msg: format!("function {func} expects {expected} args, got {got}"),
            }),
        }
    }

    /// Write a raw float value to a converter's `pValue` target node.
    fn write_float_target(
        &mut self,
        target: &str,
        value: f64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        match self.nodes.get(target) {
            Some(Node::Integer(_)) => {
                let raw = round_to_i64(target, value)?;
                self.set_integer(target, raw, io)
            }
            Some(Node::Float(_)) => self.set_float(target, value, io),
            Some(Node::Converter(_)) => self.set_converter(target, value, io),
            Some(Node::IntConverter(_)) => {
                let raw = round_to_i64(target, value)?;
                self.set_integer(target, raw, io)
            }
            Some(_) => Err(GenApiError::Type(target.to_string())),
            None => Err(GenApiError::NodeNotFound(target.to_string())),
        }
    }

    /// Write a raw integer value to a converter's `pValue` target node.
    fn write_integer_target(
        &mut self,
        target: &str,
        value: i64,
        io: &dyn RegisterIo,
    ) -> Result<(), GenApiError> {
        match self.nodes.get(target) {
            Some(Node::Integer(_)) => self.set_integer(target, value, io),
            Some(Node::Float(_)) => self.set_float(target, value as f64, io),
            Some(Node::IntConverter(_)) => self.set_integer(target, value, io),
            Some(Node::Converter(_)) => self.set_converter(target, value as f64, io),
            Some(_) => Err(GenApiError::Type(target.to_string())),
            None => Err(GenApiError::NodeNotFound(target.to_string())),
        }
    }

    fn evaluate_converter(
        &self,
        node: &ConverterNode,
        io: &dyn RegisterIo,
        stack: &mut HashSet<String>,
    ) -> Result<f64, GenApiError> {
        if !stack.insert(node.name.clone()) {
            stack.remove(&node.name);
            return Err(GenApiError::ExprEval {
                name: node.name.clone(),
                msg: "cyclic dependency".into(),
            });
        }

        let result = (|| {
            // Build variable map for formula evaluation
            let mut values: HashMap<String, f64> = HashMap::new();
            for (var, provider) in &node.vars_from {
                let value = self.resolve_numeric(provider, io, stack)?;
                values.insert(var.clone(), value);
            }
            // Evaluate the formula
            let mut resolver = |ident: &str| -> Result<f64, SkEvalError> {
                values
                    .get(ident)
                    .copied()
                    .ok_or_else(|| SkEvalError::UnknownVariable(ident.to_string()))
            };
            match eval_ast(&node.ast_from, &mut resolver) {
                Ok(value) => {
                    debug!(node = %node.name, value, "evaluate Converter");
                    Ok(value)
                }
                Err(SkEvalError::UnknownVariable(var)) => Err(GenApiError::UnknownVariable {
                    name: node.name.clone(),
                    var,
                }),
                Err(SkEvalError::DivisionByZero) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: "division by zero".into(),
                }),
                Err(SkEvalError::UnknownFunction(func)) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: format!("unknown function: {func}"),
                }),
                Err(SkEvalError::ArityMismatch {
                    name: func,
                    expected,
                    got,
                }) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: format!("function {func} expects {expected} args, got {got}"),
                }),
            }
        })();

        stack.remove(&node.name);
        result
    }

    fn evaluate_int_converter(
        &self,
        node: &IntConverterNode,
        io: &dyn RegisterIo,
        stack: &mut HashSet<String>,
    ) -> Result<i64, GenApiError> {
        if !stack.insert(node.name.clone()) {
            stack.remove(&node.name);
            return Err(GenApiError::ExprEval {
                name: node.name.clone(),
                msg: "cyclic dependency".into(),
            });
        }

        let result = (|| {
            let mut values: HashMap<String, f64> = HashMap::new();
            for (var, provider) in &node.vars_from {
                let value = self.resolve_numeric(provider, io, stack)?;
                values.insert(var.clone(), value);
            }
            let mut resolver = |ident: &str| -> Result<f64, SkEvalError> {
                values
                    .get(ident)
                    .copied()
                    .ok_or_else(|| SkEvalError::UnknownVariable(ident.to_string()))
            };
            match eval_ast(&node.ast_from, &mut resolver) {
                Ok(value) => {
                    let int_value = round_to_i64(&node.name, value)?;
                    debug!(node = %node.name, int_value, "evaluate IntConverter");
                    Ok(int_value)
                }
                Err(SkEvalError::UnknownVariable(var)) => Err(GenApiError::UnknownVariable {
                    name: node.name.clone(),
                    var,
                }),
                Err(SkEvalError::DivisionByZero) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: "division by zero".into(),
                }),
                Err(SkEvalError::UnknownFunction(func)) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: format!("unknown function: {func}"),
                }),
                Err(SkEvalError::ArityMismatch {
                    name: func,
                    expected,
                    got,
                }) => Err(GenApiError::ExprEval {
                    name: node.name.clone(),
                    msg: format!("function {func} expects {expected} args, got {got}"),
                }),
            }
        })();

        stack.remove(&node.name);
        result
    }
}

impl From<XmlModel> for NodeMap {
    fn from(model: XmlModel) -> Self {
        NodeMap::try_from_xml(model).expect("invalid GenApi model")
    }
}
