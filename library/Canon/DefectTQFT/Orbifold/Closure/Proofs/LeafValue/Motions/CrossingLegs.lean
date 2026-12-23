/-
Which leg of a crossing runs where.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Squashed

/-!
# The four legs of a crossing in the picture

Of the four legs of a triangle of a layer two stay at its strand, towards the middle time and
towards the ends, and two are sides.  The first two are the ones that turn where pole and coupon
disagree; of those the inner one has the right corner.

## Main results

* `FurtherProofs.Orbifold.crossingLeg_cases`, `crossingLeg_eq`: the four legs.
* `FurtherProofs.Orbifold.poleScreen_rayDir_old`, `poleScreen_rayDir_fresh`,
  `poleScreen_rayDir_out`: their straight directions at the pole.
* `FurtherProofs.Orbifold.isBent_old`, `isBent_fresh`, `isBent_out`, `isRight_old`,
  `isRight_fresh`, `isRight_out`: their corners.
-/

open Set RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (isUpper)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ} (x : RegionIndex g) (out : Bool) (K : ℝ)

/-- The four straight directions. -/
theorem rayDir_eq : rayDir 0 = (0, 1, -1) ∧ rayDir 1 = (-1, 0, 1) ∧ rayDir 2 = (0, -1, -1) ∧
    rayDir 3 = (1, 0, 1) := by
  simp [rayDir, isUpper, DualModel.side]

/-- **The four legs**: the inner and the outer one at the strand and the two sides. -/
theorem crossingLeg_cases (j : Fin 4) :
    j = oldLeg x ∨ j = freshLeg x ∨ j = outLeg x false ∨ j = outLeg x true := by
  simp only [oldLeg, freshLeg, outLeg, sideLeg, poleIdx, leftIdx, rightIdx]
  cases regionAbove x <;> cases x.isLeft <;> revert j <;> decide

/-- The numbers of the four legs. -/
theorem crossingLeg_eq : oldLeg x = (bif regionAbove x then 3 else 0) ∧
    freshLeg x = (bif regionAbove x then 2 else 1) ∧
    outLeg x out = (bif regionAbove x then (bif out == x.isLeft then 0 else 1)
      else (bif out == x.isLeft then 2 else 3)) := by
  simp only [oldLeg, freshLeg, outLeg, sideLeg, poleIdx, leftIdx, rightIdx]
  cases regionAbove x <;> cases x.isLeft <;> cases out <;> decide

/-- The inner leg at the strand runs straight down to the middle time. -/
theorem poleScreen_rayDir_old :
    poleScreen (regionAbove x) x.isLeft K (rayDir (oldLeg x)) = (0, 1 / 4) := by
  rw [(crossingLeg_eq x false).1, poleScreen]
  cases regionAbove x <;> norm_num [rayDir_eq, outward]

/-- The outer leg at the strand runs straight up to the ends. -/
theorem poleScreen_rayDir_fresh :
    poleScreen (regionAbove x) x.isLeft K (rayDir (freshLeg x)) = (0, -(3 / 4)) := by
  rw [(crossingLeg_eq x false).2.1, poleScreen]
  cases regionAbove x <;> norm_num [rayDir_eq, outward]

/-- A side leg runs out to its side, staggered by `K`. -/
theorem poleScreen_rayDir_out :
    poleScreen (regionAbove x) x.isLeft K (rayDir (outLeg x out)) =
      (outward x.isLeft * outward out, 1 / 4 - K * outward out) := by
  rw [(crossingLeg_eq x out).2.2, poleScreen]
  cases regionAbove x <;> cases x.isLeft <;> cases out <;> norm_num [rayDir_eq, outward]

/-- The inner leg at the strand turns where pole and coupon disagree. -/
theorem isBent_old :
    isBent (regionAbove x) x.isLeft (oldLeg x) = (regionAbove x != x.isLeft) := by
  simp only [oldLeg, poleIdx]
  cases regionAbove x <;> cases x.isLeft <;> decide

/-- The outer leg at the strand turns where pole and coupon disagree. -/
theorem isBent_fresh :
    isBent (regionAbove x) x.isLeft (freshLeg x) = (regionAbove x != x.isLeft) := by
  simp only [freshLeg, poleIdx]
  cases regionAbove x <;> cases x.isLeft <;> decide

/-- A side leg never turns. -/
theorem isBent_out : isBent (regionAbove x) x.isLeft (outLeg x out) = false := by
  simp only [outLeg, sideLeg, poleIdx, leftIdx, rightIdx]
  cases regionAbove x <;> cases x.isLeft <;> cases out <;> decide

/-- The inner leg at the strand has the right corner. -/
theorem isRight_old : FieldTheoryResults.Orbifold.isRight (oldLeg x) = true := by
  simp only [oldLeg, poleIdx]
  cases regionAbove x <;> decide

/-- The outer leg at the strand has the left corner. -/
theorem isRight_fresh : FieldTheoryResults.Orbifold.isRight (freshLeg x) = false := by
  simp only [freshLeg, poleIdx]
  cases regionAbove x <;> decide

/-- A side leg has crossed over where pole and coupon disagree. -/
theorem isRight_out : FieldTheoryResults.Orbifold.isRight (outLeg x out) =
    (out != (regionAbove x != x.isLeft)) := by
  simp only [outLeg, sideLeg, poleIdx, leftIdx, rightIdx]
  cases regionAbove x <;> cases x.isLeft <;> cases out <;> decide

end FurtherProofs.Orbifold

end
