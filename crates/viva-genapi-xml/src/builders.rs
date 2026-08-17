//! Builder types for constructing addressing and bitfield metadata.

use crate::{AddressTerm, Addressing, BitField, ByteOrder, IntSwissKnifeTerm, XmlError};

/// Builder for collecting address-related elements during parsing.
#[derive(Debug, Default)]
pub struct AddressingBuilder {
    pub(crate) terms: Vec<AddressTerm>,
    pub(crate) length: Option<u32>,
}

impl AddressingBuilder {
    /// Create a new builder with the node name for error messages.
    pub fn new(_node: &str) -> Self {
        Self::default()
    }

    /// Finalize into an [`Addressing`] value using default length 0.
    pub fn build(self) -> Addressing {
        Addressing {
            terms: self.terms,
            len: self.length.unwrap_or(0),
        }
    }

    /// Add a fixed register address contribution.
    pub fn set_fixed_address(&mut self, address: u64) {
        self.terms.push(AddressTerm::Fixed(address));
    }

    /// Set the register length in bytes.
    pub fn set_length(&mut self, len: u32) {
        self.length = Some(len);
    }

    /// Add an indirect address provider node contribution.
    pub fn set_p_address_node(&mut self, node: &str) {
        self.terms.push(AddressTerm::PAddress(node.to_string()));
    }

    /// Add an embedded `<IntSwissKnife>` address contribution.
    pub fn add_int_swiss_knife(&mut self, term: IntSwissKnifeTerm) {
        self.terms.push(AddressTerm::IntSwissKnife(term));
    }

    /// Add a `<pIndex>` contribution with the given offset multiplier.
    pub fn add_p_index(&mut self, node: &str, offset: u64) {
        self.terms.push(AddressTerm::PIndex {
            node: node.to_string(),
            offset,
        });
    }

    /// Compatibility no-op: selector relationships are tracked separately via
    /// `SelectorState`, not through an address table.
    pub fn register_selector(&mut self, _selector: &str) {}

    /// Compatibility no-op (see [`Self::register_selector`]).
    pub fn push_selected_value(&mut self, _value: String) {}

    /// Apply a length value globally.
    pub fn apply_length(&mut self, len: u32) {
        self.length = Some(len);
    }

    /// Attach an address contribution (also used for `<Address>` elements).
    pub fn attach_selected_address(&mut self, address: u64, len_override: Option<u32>) {
        self.terms.push(AddressTerm::Fixed(address));
        if let Some(len) = len_override {
            self.length = Some(len);
        }
    }

    /// Finalize the builder into an [`Addressing`] value.
    ///
    /// Returns an error when the node has no address terms (no register
    /// backing) or no length (explicit or default).
    pub fn finalize(self, node: &str, default_len: Option<u32>) -> Result<Addressing, XmlError> {
        if self.terms.is_empty() {
            return Err(XmlError::Invalid(format!(
                "node {node} is missing <Address>"
            )));
        }
        let len = self
            .length
            .or(default_len)
            .ok_or_else(|| XmlError::Invalid(format!("node {node} is missing <Length>")))?;
        Ok(Addressing {
            terms: self.terms,
            len,
        })
    }
}

/// Source of bitfield specification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitfieldSource {
    /// LSB/MSB pair defining the range.
    LsbMsb,
    /// Bit index and optional length.
    BitLength,
    /// Bitmask value.
    Mask,
}

/// Builder for collecting bitfield-related elements during parsing.
#[derive(Debug, Default)]
pub struct BitfieldBuilder {
    lsb: Option<u32>,
    msb: Option<u32>,
    bit: Option<u32>,
    bit_length: Option<u32>,
    mask: Option<u64>,
    byte_order: Option<ByteOrder>,
    source: Option<BitfieldSource>,
}

impl BitfieldBuilder {
    /// Record an LSB value.
    pub fn note_lsb(&mut self, value: u32) {
        if self
            .source
            .map(|source| source != BitfieldSource::LsbMsb)
            .unwrap_or(false)
        {
            return;
        }
        self.source.get_or_insert(BitfieldSource::LsbMsb);
        self.lsb = Some(value);
    }

    /// Record an MSB value.
    pub fn note_msb(&mut self, value: u32) {
        if self
            .source
            .map(|source| source != BitfieldSource::LsbMsb)
            .unwrap_or(false)
        {
            return;
        }
        self.source.get_or_insert(BitfieldSource::LsbMsb);
        self.msb = Some(value);
    }

    /// Record a bit index.
    pub fn note_bit(&mut self, value: u32) {
        if self
            .source
            .map(|source| source != BitfieldSource::BitLength)
            .unwrap_or(false)
        {
            return;
        }
        self.source.get_or_insert(BitfieldSource::BitLength);
        self.bit = Some(value);
    }

    /// Record a bit length.
    pub fn note_bit_length(&mut self, value: u32) {
        if self
            .source
            .map(|source| source != BitfieldSource::BitLength)
            .unwrap_or(false)
        {
            return;
        }
        self.source.get_or_insert(BitfieldSource::BitLength);
        self.bit_length = Some(value);
    }

    /// Record a bitmask.
    pub fn note_mask(&mut self, mask: u64) {
        if self.source.is_some() {
            return;
        }
        self.source = Some(BitfieldSource::Mask);
        self.mask = Some(mask);
    }

    /// Record a byte order.
    pub fn note_byte_order(&mut self, order: ByteOrder) {
        self.byte_order = Some(order);
    }

    /// Finalize the builder into a [`BitField`] if sufficient data was provided.
    pub fn finish(self, node: &str, lengths: &[u32]) -> Result<Option<BitField>, XmlError> {
        let source = match self.source {
            Some(source) => source,
            None => return Ok(None),
        };
        let byte_order = self.byte_order.unwrap_or(ByteOrder::Little);
        if lengths.is_empty() {
            return Err(XmlError::Invalid(format!(
                "node {node} is missing register length information"
            )));
        }
        let mut unique_len = None;
        for len in lengths {
            if *len == 0 {
                return Err(XmlError::Invalid(format!(
                    "node {node} declares zero-length register"
                )));
            }
            if let Some(existing) = unique_len {
                if existing != *len {
                    return Err(XmlError::Invalid(format!(
                        "node {node} uses inconsistent register lengths"
                    )));
                }
            } else {
                unique_len = Some(*len);
            }
        }
        let len_bytes = unique_len.unwrap_or(0);
        let total_bits = len_bytes
            .checked_mul(8)
            .ok_or_else(|| XmlError::Invalid(format!("node {node} register length overflow")))?;

        let (offset_lsb, bit_length) = match source {
            BitfieldSource::LsbMsb => {
                let lsb = self
                    .lsb
                    .ok_or_else(|| XmlError::Invalid(format!("node {node} is missing <Lsb>")))?;
                let msb = self
                    .msb
                    .ok_or_else(|| XmlError::Invalid(format!("node {node} is missing <Msb>")))?;
                let lower = lsb.min(msb);
                let upper = lsb.max(msb);
                let length = upper
                    .checked_sub(lower)
                    .and_then(|value| value.checked_add(1))
                    .ok_or_else(|| {
                        XmlError::Invalid(format!(
                            "node {node} has invalid bit range <Lsb>={lsb}, <Msb>={msb}"
                        ))
                    })?;
                (lower, length)
            }
            BitfieldSource::BitLength => {
                let bit = self
                    .bit
                    .ok_or_else(|| XmlError::Invalid(format!("node {node} is missing <Bit>")))?;
                let length = self.bit_length.unwrap_or(1);
                (bit, length)
            }
            BitfieldSource::Mask => {
                let mask = self.mask.ok_or_else(|| {
                    XmlError::Invalid(format!("node {node} is missing <Mask> value"))
                })?;
                if mask == 0 {
                    return Err(XmlError::Invalid(format!(
                        "node {node} mask must be non-zero"
                    )));
                }
                let offset = mask.trailing_zeros();
                let length = mask.count_ones();
                (offset, length)
            }
        };

        if bit_length == 0 {
            return Err(XmlError::Invalid(format!(
                "node {node} bitfield must have positive length"
            )));
        }
        if bit_length > 64 {
            return Err(XmlError::Invalid(format!(
                "node {node} bitfield length {bit_length} exceeds 64 bits"
            )));
        }

        if offset_lsb > u16::MAX as u32 {
            return Err(XmlError::Invalid(format!(
                "node {node} bit offset {offset_lsb} exceeds u16 range"
            )));
        }

        if bit_length > u16::MAX as u32 {
            return Err(XmlError::Invalid(format!(
                "node {node} bit length {bit_length} exceeds u16 range"
            )));
        }

        if offset_lsb + bit_length > total_bits {
            return Err(XmlError::Invalid(format!(
                "node {node} bitfield exceeds register width"
            )));
        }

        let offset = match (source, byte_order) {
            // <Mask> is an integer bitmask: its trailing zeros already index
            // the LSB in the assembled register value regardless of byte
            // order. The bitops layer indexes big-endian fields from the MSB,
            // so only the mask needs conversion there. <Lsb>/<Msb> and <Bit>
            // values are already in the native numbering (LSB-based for
            // little-endian, MSB-based for big-endian).
            (BitfieldSource::Mask, ByteOrder::Big) => total_bits - bit_length - offset_lsb,
            _ => offset_lsb,
        };

        Ok(Some(BitField {
            bit_offset: u16::try_from(offset).map_err(|_| {
                XmlError::Invalid(format!("node {node} bit offset {offset} exceeds u16 range"))
            })?,
            bit_length: u16::try_from(bit_length).map_err(|_| {
                XmlError::Invalid(format!(
                    "node {node} bit length {bit_length} exceeds u16 range"
                ))
            })?,
            byte_order,
        }))
    }
}

/// Extract lengths from an addressing variant.
pub fn addressing_lengths(addressing: &Addressing) -> Vec<u32> {
    vec![addressing.len]
}
