import Canon.HigherFusion.Ribbon.Functors
import Canon.HigherFusion.Ribbon.Proofs.FramedCells
import Canon.HigherFusion.Ribbon.Proofs.PictureEquivalence
import Canon.HigherFusion.Ribbon.Proofs.PresentedFreeness
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels

/-!
# Ribbon functors out of tangles are their values at the framed point

On boxes the tangles of the positively oriented framed point receive the pictures into the cell of
one point through the framed tangles.  Pictures are framed tangles up to equivalence and spaces
indexed by numbers of intervals do not see the frames, so a ribbon category described by oriented
framed tangles is free on that point for complete ribbon categories.

## Main results

* `HigherFusion.RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- On boxes the map of the framed point is inverted by connected triple Segal spaces. -/
theorem isWeakEquivalence_precomp_pointElement {Y : NUpleSimplicialSpace.{0} 3}
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y) :
    IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op
        (elementMap (Picture.forget.op ⋙ OrientedTang.onCells) (op (PictureCell.mk pointCell))
          OrientedTang.onCells.point))
      (BoxCell.toIndex.op ⋙ Y)) := by
  have hK : ∀ k, SSet.KanComplex (Y.obj k) := fun k => hY.kanComplex_level k
  rw [← singularUnit_toFramedTangles_forget, coherentNat.precomp_comp]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_precomp_boxSingularUnit hK pointPictures)
  have h := (isWeakEquivalence_precomp_framedTangleForget hK hY.1
    (isWeakEquivalence_toUnit_zero hY hc (k := zeroIndex 3) rfl)).comp
      (coherentNat.isWeakEquivalence_precomp singularToFramedTangles
        isWeakEquivalence_singularToFramedTangles_app (G := BoxCell.toIndex.op ⋙ Y) fun _ => hK _)
  rwa [← coherentNat.precomp_comp] at h

/-- **Freeness on the positively oriented framed point**: ribbon functors from a category
described by oriented framed tangles to a complete one are their values at that point. -/
theorem RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point {C D : RotatedPictureExtension}
    (e : C.TangleModel) (hD : D.IsFixedPoint) :
    IsWeakEquivalence (C.evalFunctors D e.point) :=
  hD.isWeakEquivalence_evalAt_of_map e.toDiagram e.isDescription.1
    (op (PictureCell.mk pointCell)) OrientedTang.onCells.point
    (hD.isWeakEquivalence_precomp_toPicture _
      (isWeakEquivalence_precomp_pointElement D.isPresentation.1 D.isPresentation.2.1))

end HigherFusion

end
