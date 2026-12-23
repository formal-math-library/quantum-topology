import Canon.CharacterVariety.Character
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Defs.LinearOrder

/-!
# Trace coordinates on the set of characters

For a family `a` of elements of a group `G`, for instance a free basis of a free group, the
trace functions of the products `a i₁ * a i₂ * ⋯ * a i_m` are functions on the set of
`SL₂(ℂ)`-characters of `G`, written `t_{i₁ i₂ … i_m}`.  Those with increasing indices form the
set `T` of trace coordinates, which generates the coordinate ring of the set of characters
when the family generates the group.

## Main definitions

* `CharacterVariety.traceCoordinate a l`: the function `t_{i₁ … i_m}` for the list `l` of
  indices `i₁, …, i_m`.
* `CharacterVariety.traceCoordinateSet a`: the set `T`.
-/

namespace CharacterVariety

/-- The trace coordinate `t_{i₁ i₂ … i_m}` for a family `a` of elements of a group `G` and a
list `i₁, i₂, …, i_m` of indices: the trace function `t_γ` of the product
`γ = a i₁ * a i₂ * ⋯ * a i_m`, a complex function on the set of `SL₂(ℂ)`-characters of `G`.

See more: bullock-characters p.12; bullock-characters p.12
Convention: the source takes for `a` a free basis `a_1, …, a_n` of a free group and a nonempty list of distinct indices; here `a` is any family of elements of any group and the list is arbitrary, the empty list giving the trace function of the identity, the constant `2`. -/
def traceCoordinate {G ι : Type*} [Group G] (a : ι → G) (l : List ι) : characterSet G → ℂ :=
  traceFunction (l.map a).prod

/-- The set `T` of trace coordinates for a family `a` of elements of a group `G` indexed by a
linearly ordered type: the trace coordinates `t_{i₁ … i_m}` with `m ≥ 1` and
`i₁ < i₂ < ⋯ < i_m`, one for each nonempty finite set of indices, whose members are multiplied
in increasing order of the index.

See more: bullock-characters p.12; bullock-characters p.12
Convention: a set of complex functions on the set of characters; the source takes for `a` a free basis `a_1, …, a_n` of a free group; here `a` is any family of elements of any group, indexed by any linearly ordered type. -/
def traceCoordinateSet {G ι : Type*} [Group G] [LinearOrder ι] (a : ι → G) :
    Set (characterSet G → ℂ) :=
  {t | ∃ l : List ι, l ≠ [] ∧ l.Pairwise (· < ·) ∧ t = traceCoordinate a l}

end CharacterVariety
