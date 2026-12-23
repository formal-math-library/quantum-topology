import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Equivariant cell complexes

A `G`-CW complex is built in steps from equivariant cells `G/H × Dⁿ`, `H` a closed subgroup of `G`,
where all cells of dimension `n` are attached in the step `n`.

## Main definitions

* `Action.OrdinaryCWComplex X`: a `G`-CW structure on the `G`-space `X`.
* `Action.OrdinaryCWComplex.skeleton`, `Action.OrdinaryCWComplex.skeletonSet`: its skeleta.
* `Action.OrdinaryCWComplex.IsVertex`: the points of its cells of dimension `0`.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat

namespace Action

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A `G`-CW structure on a `G`-space `X` with a jointly continuous action: a cell complex whose
cells of the step `n` are the equivariant cells `G/H × ∂Dⁿ ⟶ G/H × Dⁿ` of the closed subgroups `H`
of `G`. -/
structure OrdinaryCWComplex (X : Action TopCat.{u} G) where
  cells : RelativeCellComplex.{u}
    (fun (n : ℕ) (H : ClosedSubgroup G) => orbitCellInclusion (H : Subgroup G) n) (initial.to X)
  continuous_action : Continuous fun p : G × X.V => TopCat.Hom.hom (X.ρ p.1) p.2

namespace OrdinaryCWComplex

variable {X : Action TopCat.{u} G} (c : OrdinaryCWComplex X)

/-- The `n`-skeleton, the space of the filtration after the cells of dimension `n`. -/
noncomputable def skeleton (n : ℕ) : Action TopCat.{u} G :=
  c.cells.F.obj (n + 1)

/-- The image of the `n`-skeleton in `X`. -/
def skeletonSet (n : ℕ) : Set X.V :=
  Set.range (TopCat.Hom.hom (c.cells.incl.app (n + 1)).hom)

/-- A vertex is a point of a cell `G/H × D⁰` of dimension `0`, for any isotropy group `H`. The
vertices are the points of the `0`-skeleton. -/
def IsVertex (x : X.V) : Prop :=
  ∃ γ : c.cells.Cells, γ.j = 0 ∧ x ∈ Set.range (TopCat.Hom.hom γ.ι.hom)

end OrdinaryCWComplex

end Action
