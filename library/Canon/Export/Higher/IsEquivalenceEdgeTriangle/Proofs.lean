import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Export.Higher.IsEquivalenceEdgeTriangle.Statements

/-!
# Proof of two out of three for equivalences along a triangle
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- Two out of three along a triangle of a quasicategory.

Route: the older theorem `Canon.isEquivalenceEdge_triangle`; an edge is an equivalence exactly
when it has a two-sided inverse, by `SSet.isInvertibleEdge_iff_isIso_homMk` and
`Export.Higher.sSetIsInvertibleEdge_iff`. -/
theorem isEquivalenceEdge_triangle_proved (Z : SSet.{u}) [SSet.Quasicategory Z] (t : Z _⦋2⦌)
    (hg : (SSet.Edge.mk' (Z.δ 0 t)).IsEquivalence) :
    (SSet.Edge.mk' (Z.δ 2 t)).IsEquivalence ↔ (SSet.Edge.mk' (Z.δ 1 t)).IsEquivalence := by
  have key : ∀ {x y : Z _⦋0⦌} (f : SSet.Edge x y),
      f.IsEquivalence ↔ SSet.IsEquivalenceEdge_o f := fun f =>
    (SSet.isInvertibleEdge_iff_isIso_homMk f).symm.trans (Higher.sSetIsInvertibleEdge_iff f)
  rw [key, key]
  exact Canon.isEquivalenceEdge_triangle t ((key _).1 hg)

end Export
