/-
CoCartesian edges of an inner fibration over the nerve of a category.
-/
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge

/-!
# CoCartesian edges over the nerve of a category

For an inner fibration over the nerve of a category an equivalence of the source is coCartesian:
horns whose first edge is an equivalence have fillers over any simplex of the base.

## Main results

* `InfinityCat.isCoCartesianEdge_of_isEquivalenceEdge`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {q : X ⟶ nerve D}

/-- An equivalence in the source of an inner fibration over the nerve of a category is
coCartesian. -/
theorem isCoCartesianEdge_of_isEquivalenceEdge (hq : InnerFibration q) {e : X _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (Edge.mk' e)) : IsCoCartesianEdge q e := by
  intro n σ₀ τ w hd
  have := hq
  exact SSet.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
    rfl rfl (SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' e) hd.symm he)

end InfinityCat
