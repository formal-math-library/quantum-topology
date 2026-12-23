import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence

/-!
# Two out of three for equivalences along a triangle
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- For a 2-simplex of a quasicategory whose edge `1 → 2` is an equivalence, the edge `0 → 1` is
an equivalence exactly when the edge `0 → 2` is one.

Catalogue: qt-thm-w-export-isequivalenceedge-triangle -/
theorem isEquivalenceEdge_triangle (Z : SSet.{u}) [SSet.Quasicategory Z] (t : Z _⦋2⦌)
    (hg : (SSet.Edge.mk' (Z.δ 0 t)).IsEquivalence) :
    (SSet.Edge.mk' (Z.δ 2 t)).IsEquivalence ↔ (SSet.Edge.mk' (Z.δ 1 t)).IsEquivalence :=
  sorry

end Export
