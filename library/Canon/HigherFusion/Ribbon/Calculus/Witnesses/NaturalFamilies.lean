import Canon.HigherFusion.Ribbon.Calculus.Witnesses.Criterion
import Canon.Lemmas.FurtherTheory.HigherFusion.NaturalFamilies

/-!
# Natural families as right Kan extensions of diagrams of sets

The sets of natural families, for the operators of cells, of values at framed pictures are the
homotopy right Kan extension of a diagram of sets on cells.  They need not agree with it on cells.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- Natural families are a homotopy right Kan extension of a diagram of sets: the right Kan
extension of sets. -/
theorem isRightKanExtension_naturalFamilies (W : BoxCellᵒᵖ ⥤ Type) :
    IsHomotopyRightKanExtension BoxCell.toFramed (G := naturalFamilies W ⋙ discrete)
      (Functor.whiskerRight (valueAtIdentity W) discrete) :=
  (isHomotopyRightKanExtension_iff (fun c => discrete_kanComplex (W.obj c)) _).2
    (isWeakEquivalence_reindex_valueAtIdentity W)

end HigherFusion

end
