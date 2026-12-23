import Canon.HigherFusion.Ribbon.Proofs.BoxDetection
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance

/-!
# Freeness of a presented ribbon category

A ribbon category whose values are levelwise equivalent to a diagram on pictures is free on a
point of that diagram, for a complete ribbon category, as soon as on boxes the diagram receives
the pictures into the cell of the point by a map that the complete category inverts.

## Main results

* `HigherFusion.RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_evalAt_of_map`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- **Evaluation at a point of a presenting diagram**: functors into a complete ribbon category
`D` out of a ribbon category are their values at the image of a point `x` of a diagram levelwise
equivalent to it, when on boxes the map of `x` is inverted by `D`. -/
theorem RotatedPictureExtension.IsFixedPoint.isWeakEquivalence_evalAt_of_map {C D : RotatedPictureExtension}
    (hD : D.IsFixedPoint) {X : PictureCellᵒᵖ ⥤ SSet.{0}} (j : X ⟶ C.G)
    (hj : ∀ J, IsWeakEquivalence (j.app J)) (c : PictureCellᵒᵖ) (x : (X.obj c) _⦋0⦌)
    (hm : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op (elementMap X c x))
      (BoxCell.toPicture.op ⋙ D.G))) :
    IsWeakEquivalence
      (coherentNat.evalAt (F := C.G) (G := D.G) c ((j.app c).app (op ⦋0⦌) x)) := by
  rw [← coherentNat.precomp_evalAt j c x]
  exact (coherentNat.isWeakEquivalence_precomp j hj fun J => D.kanComplex J).comp
    (hD.isWeakEquivalence_evalAt c x hm)

end HigherFusion

end
