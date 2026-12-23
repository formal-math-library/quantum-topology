/-
Counting homomorphisms from the group of a link to a group.
-/
import Canon.Knot.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of homomorphisms from a link group to a group

For a link `L` in a manifold `M`, the group of `L` is the fundamental group of the complement
`M ∖ L`.  For a group `G` the number of homomorphisms from the group of `L` to `G` is an invariant
of the link, written `h_G(L)` in the problem list on finite type invariants.

## Main definitions

* `Knot.Link.homCount L x G`: the number of homomorphisms from the fundamental group of the
  complement of `L`, based at the point `x` of the complement, to the group `G`.
-/

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The number `h_G(L)` of group homomorphisms from the fundamental group of the complement of the
link `L`, taken at the base point `x` of the complement, to the group `G`.

See more: ohtsuki-problems-invariants p.30
Convention: the base point of the complement is an argument; the value is `0` when there are infinitely many homomorphisms; the source has `L` a knot in the 3-sphere and `G` a finite group. -/
noncomputable def homCount (L : Link I M n) (x : ↥(L.carrierᶜ)) (G : Type*) [Group G] : ℕ :=
  Nat.card (FundamentalGroup ↥(L.carrierᶜ) x →* G)

end Link

end Knot
