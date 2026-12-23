import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnder
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# The standard elbows under the forgetful map

Under the framed evaluation lies the oriented evaluation of a positive point, under every turned
coevaluation the oriented coevaluation, and under every standard circle their composite.

## Main results

* `CobordismLow.FramedModel.underlies_ev`, `CobordismLow.FramedModel.underlies_stateTurn`: the
  elbows.
* `CobordismLow.FramedModel.underlies_circleTurn`: the standard circles.
-/

noncomputable section

namespace CobordismLow.FramedModel

/-- The oriented evaluation lies under the evaluation. -/
theorem underlies_ev : ev.Underlies (Canon.Bord2.evaluation (1 : ℤˣ)) where
  source := orientedPoints_pairEnd ▸ pairEnd.orientation_sheet.symm
  target := FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  length_eq := rfl
  cylinder_eq := by rw [← toSubmanifold_oriented_ev]; exact ev.cylinder_oriented

/-- The oriented coevaluation lies under the coevaluation. -/
theorem underlies_coev : coev.Underlies (Canon.Bord2.coevaluation (1 : ℤˣ)) where
  source := FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  target := orientedPoints_pairEnd ▸ pairEnd.orientation_sheet.symm
  length_eq := rfl
  cylinder_eq := by rw [← toSubmanifold_oriented_coev]; exact coev.cylinder_oriented

/-- The oriented coevaluation lies under every turned coevaluation. -/
theorem underlies_stateTurn (n : ℤ) :
    (stateTurn n).Underlies (Canon.Bord2.coevaluation (1 : ℤˣ)) where
  source := underlies_coev.source
  target := underlies_coev.target
  length_eq := rfl
  cylinder_eq := by
    rw [underlies_coev.cylinder_eq, ← FramedBordism.cylinder_oriented,
      ← FramedBordism.cylinder_oriented, oriented_stateTurn]

/-- The oriented circle lies under every standard circle. -/
theorem underlies_circleTurn (n : ℤ) : (circleTurn n).Underlies
    ((Canon.Bord2.coevaluation (1 : ℤˣ)).comp (Canon.Bord2.evaluation (1 : ℤˣ))) :=
  (underlies_stateTurn n).comp underlies_ev

end CobordismLow.FramedModel
