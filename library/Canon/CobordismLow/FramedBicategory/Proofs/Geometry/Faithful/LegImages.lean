import Canon.CobordismLow.Framed.TensorFunctor
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnedLines
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Windings

/-!
# The bordisms under the states of the free pair

The coevaluation with a turned line on the positive point is a turned coevaluation, and the right
adjoint of the evaluation is the one with a single turn.

## Main results

* `CobordismLow.FramedModel.nonempty_coev_comp_turnedLine_iso`: the states.
* `CobordismLow.FramedModel.nonempty_coevFold_iso_coev_comp_turnedLine`: the right adjoint.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FramedModel

open FramedBordism

/-- The coevaluation with a turned line on the positive point is a turned coevaluation. -/
theorem nonempty_coev_comp_turnedLine_iso (n : ℤ) :
    Nonempty (coev.comp
      ((turnedLine FramedPoints.positive n).disjUnion (FramedBordism.id FramedPoints.negative)) ≅
        stateTurn n) := by
  obtain ⟨i⟩ := nonempty_stateTurn_comp_iso 0 n 0
  obtain ⟨z⟩ := nonempty_turnedLine_zero_iso FramedPoints.negative
  rw [stateTurn_zero, zero_add, sub_zero] at i
  let a : pairEnd ⟶ pairEnd :=
    (turnedLine FramedPoints.positive n).disjUnion (FramedBordism.id FramedPoints.negative)
  let b : pairEnd ⟶ pairEnd :=
    (turnedLine FramedPoints.positive n).disjUnion (turnedLine FramedPoints.negative 0)
  let w : a ≅ b := FramedTwoCell.disjUnionIso (Iso.refl _) z
  exact ⟨Iso.trans (whiskerLeftIso (coev : FramedPoints.empty ⟶ pairEnd) w :) i⟩

/-- The right adjoint of the evaluation is the coevaluation with one turn on the positive point. -/
theorem nonempty_coevFold_iso_coev_comp_turnedLine :
    Nonempty (coevFold (-1) ≅ coev.comp
      ((turnedLine FramedPoints.positive 1).disjUnion
        (FramedBordism.id FramedPoints.negative))) := by
  obtain ⟨i⟩ := nonempty_coev_comp_turnedLine_iso 1
  obtain ⟨j⟩ := nonempty_coevFold_iso_stateTurn (-1)
  exact ⟨j ≪≫ eqToIso (congrArg stateTurn (neg_neg 1)) ≪≫ i.symm⟩

end CobordismLow.FramedModel
