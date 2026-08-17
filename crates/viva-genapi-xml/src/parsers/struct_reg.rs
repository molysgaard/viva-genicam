//! Parser for `<StructReg>` elements that contain `<StructEntry>` children.
//!
//! Each `StructEntry` becomes a separate `NodeDecl::Integer` sharing the same
//! (possibly computed) register address but with unique bitfield metadata.
//! Per GenApi §2.8.6 each entry inherits StructReg elements such as
//! `<Endianess>` and `<Sign>` unless it overrides them locally.

use quick_xml::Reader;
use quick_xml::events::{BytesStart, Event};

use super::{handle_addressing_empty, handle_addressing_start};
use crate::builders::{AddressingBuilder, BitfieldBuilder};
use crate::util::{attribute_value_required, parse_u64, read_text_start, skip_element};
use crate::{AccessMode, ByteOrder, NodeDecl, NodeMeta, PredicateRefs, XmlError};

/// Parse a `<StructReg>` element, producing one `NodeDecl::Integer` per `<StructEntry>`.
pub fn parse_struct_reg(
    reader: &mut Reader<&[u8]>,
    start: BytesStart<'_>,
) -> Result<Vec<NodeDecl>, XmlError> {
    let mut addressing = AddressingBuilder::new("StructReg");
    let mut access = AccessMode::RW;
    // GenApi §3.1: GigE Vision register endianess defaults to BigEndian.
    let mut byte_order = ByteOrder::Big;
    // GenApi §3.2: `Sign` defaults to `Unsigned`.
    let mut signed = false;
    let mut entries = Vec::new();
    let node_name = start.name().as_ref().to_vec();
    let mut buf = Vec::new();

    loop {
        match reader.read_event_into(&mut buf) {
            Ok(Event::Start(ref e)) => match e.name().as_ref() {
                b"Address" | b"pAddress" | b"Length" | b"IntSwissKnife" | b"pIndex" => {
                    if !handle_addressing_start(reader, e, "StructReg", &mut addressing)? {
                        skip_element(reader, e.name().as_ref())?;
                    }
                }
                b"AccessMode" => {
                    let text = read_text_start(reader, e)?;
                    access = AccessMode::parse(&text)?;
                }
                b"Endianness" | b"Endianess" => {
                    let text = read_text_start(reader, e)?;
                    if let Some(order) = ByteOrder::parse(&text) {
                        byte_order = order;
                    }
                }
                b"Sign" => {
                    let text = read_text_start(reader, e)?;
                    signed = parse_sign(&text)?;
                }
                b"StructEntry" => {
                    let entry = parse_struct_entry(reader, e.clone(), byte_order, signed)?;
                    entries.push(entry);
                }
                _ => skip_element(reader, e.name().as_ref())?,
            },
            Ok(Event::Empty(ref e)) => match e.name().as_ref() {
                b"pAddress" => {
                    handle_addressing_empty(e, &mut addressing)?;
                }
                _ => {}
            },
            Ok(Event::End(ref e)) if e.name().as_ref() == node_name.as_slice() => break,
            Ok(Event::Eof) => {
                return Err(XmlError::Invalid("unterminated StructReg".into()));
            }
            Err(err) => return Err(XmlError::Xml(err.to_string())),
            _ => {}
        }
        buf.clear();
    }

    let addressing = addressing.finalize("StructReg", Some(4))?;
    let len = addressing.len;

    let nodes = entries
        .into_iter()
        .map(|entry| {
            let bitfield = entry
                .bitfield
                .finish(&entry.name, &[len])?
                .ok_or_else(|| {
                    XmlError::Invalid(format!(
                        "StructEntry {} needs LSB+MSB or Bit",
                        entry.name
                    ))
                })?;
            let (min, max) = bitfield_bounds(bitfield.bit_length, entry.signed);
            Ok(NodeDecl::Integer {
                name: entry.name,
                meta: NodeMeta::default(),
                addressing: Some(addressing.clone()),
                len,
                access,
                min,
                max,
                inc: None,
                unit: None,
                bitfield: Some(bitfield),
                selectors: Vec::new(),
                selected_if: Vec::new(),
                pvalue: None,
                p_max: None,
                p_min: None,
                value: None,
                predicates: PredicateRefs::default(),
            })
        })
        .collect::<Result<Vec<_>, XmlError>>()?;

    Ok(nodes)
}

struct StructEntryData {
    name: String,
    bitfield: BitfieldBuilder,
    signed: bool,
}

fn parse_struct_entry(
    reader: &mut Reader<&[u8]>,
    start: BytesStart<'_>,
    default_byte_order: ByteOrder,
    default_signed: bool,
) -> Result<StructEntryData, XmlError> {
    let name = attribute_value_required(&start, b"Name")?;
    let mut bitfield = BitfieldBuilder::default();
    bitfield.note_byte_order(default_byte_order);
    let mut signed = default_signed;
    let node_name = start.name().as_ref().to_vec();
    let mut buf = Vec::new();

    loop {
        match reader.read_event_into(&mut buf) {
            Ok(Event::Start(ref e)) => match e.name().as_ref() {
                b"LSB" => {
                    let text = read_text_start(reader, e)?;
                    bitfield.note_lsb(parse_bit_index(&text)?);
                }
                b"MSB" => {
                    let text = read_text_start(reader, e)?;
                    bitfield.note_msb(parse_bit_index(&text)?);
                }
                b"Bit" => {
                    let text = read_text_start(reader, e)?;
                    bitfield.note_bit(parse_bit_index(&text)?);
                }
                b"Endianness" | b"Endianess" => {
                    let text = read_text_start(reader, e)?;
                    if let Some(order) = ByteOrder::parse(&text) {
                        bitfield.note_byte_order(order);
                    }
                }
                b"Sign" => {
                    let text = read_text_start(reader, e)?;
                    signed = parse_sign(&text)?;
                }
                _ => skip_element(reader, e.name().as_ref())?,
            },
            Ok(Event::End(ref e)) if e.name().as_ref() == node_name.as_slice() => break,
            Ok(Event::Eof) => {
                return Err(XmlError::Invalid(format!(
                    "unterminated StructEntry {name}"
                )));
            }
            Err(err) => return Err(XmlError::Xml(err.to_string())),
            _ => {}
        }
        buf.clear();
    }

    Ok(StructEntryData {
        name,
        bitfield,
        signed,
    })
}

fn parse_bit_index(text: &str) -> Result<u32, XmlError> {
    let value = parse_u64(text)?;
    u32::try_from(value).map_err(|_| XmlError::Invalid(format!("bit index out of range: {value}")))
}

fn parse_sign(text: &str) -> Result<bool, XmlError> {
    match text.trim().to_ascii_lowercase().as_str() {
        "signed" => Ok(true),
        "unsigned" => Ok(false),
        other => Err(XmlError::Invalid(format!("unknown Sign value: {other}"))),
    }
}

/// Compute the `[min, max]` range for a bitfield of the given width and sign.
fn bitfield_bounds(bit_length: u16, signed: bool) -> (i64, i64) {
    let n = bit_length as u32;
    if n == 0 {
        return (0, 0);
    }
    if signed {
        if n >= 64 {
            (i64::MIN, i64::MAX)
        } else {
            let half = 1i64 << (n - 1);
            (-half, half - 1)
        }
    } else if n >= 63 {
        (0, i64::MAX)
    } else {
        (0, (1i64 << n) - 1)
    }
}
