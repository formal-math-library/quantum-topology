import Canon.CharacterVariety.TraceCoordinateSet

/-!
# Trace coordinates of low length

Among the trace coordinates `t_{i₁ … i_m}`, `i₁ < ⋯ < i_m`, of a family of elements of a group,
those with at most three indices form the set `T₀`.  They are the trace functions of the members
of the family, of the products of two of them and of the products of three of them, taken in
increasing order of the index.

## Main definition

* `CharacterVariety.lowTraceCoordinateSet a`: the set `T₀`.
-/

namespace CharacterVariety

/-- The set `T₀` of trace coordinates of low length for a family `a` of elements of a group `G`
indexed by a linearly ordered type: the trace coordinates `t_{i₁ … i_m}` in the set `T` of all
trace coordinates whose subscript has length `m ≤ 3`, that is, with `1 ≤ m ≤ 3` and
`i₁ < ⋯ < i_m`.  The polynomial ring `ℂ[T₀]` of the source is the polynomial ring
`MvPolynomial (lowTraceCoordinateSet a) ℂ` with one variable for each member of `T₀`.

See more: bullock-characters p.12; bullock-characters p.12
Convention: a set of complex functions on the set of `SL₂(ℂ)`-characters of `G`; the source takes for `a` a free basis `a_1, …, a_n` of the free fundamental group of a handlebody; here `a` is any family of elements of any group, indexed by any linearly ordered type. -/
def lowTraceCoordinateSet {G ι : Type*} [Group G] [LinearOrder ι] (a : ι → G) :
    Set (characterSet G → ℂ) :=
  {t | ∃ l : List ι, l ≠ [] ∧ l.Pairwise (· < ·) ∧ l.length ≤ 3 ∧ t = traceCoordinate a l}

end CharacterVariety
