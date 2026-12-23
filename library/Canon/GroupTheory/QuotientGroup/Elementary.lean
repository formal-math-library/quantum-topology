import Canon.Algebra.Group.Abelian.Elementary
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard

namespace Subgroup

variable {G : Type*} [Group G]

/-- The index `[G : H]` of a subgroup `H` of a group `G`: the order of the quotient `G ⧸ H`, as an
extended natural number, so that it is `⊤` when `H` has infinitely many cosets. It agrees with
Mathlib's `Subgroup.index` (which is `0` in the infinite case) when `G ⧸ H` is finite.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.3, p. 140, prose.
Catalogue: nt-def-index-of-a-subgroup. -/
@[to_additive /-- The index `[G : H]` of an additive subgroup `H` of an additive group `G`: the
order of the quotient `G ⧸ H`, as an extended natural number, so that it is `⊤` when `H` has
infinitely many cosets. It agrees with Mathlib's `AddSubgroup.index` (which is `0` in the infinite
case) when `G ⧸ H` is finite.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.3, p. 140, prose.
Catalogue: nt-def-index-of-a-subgroup. -/]
noncomputable def enatIndex (H : Subgroup G) : ℕ∞ :=
  ENat.card (G ⧸ H)

end Subgroup
