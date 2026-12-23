import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Elbows
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso

/-!
# Standard states and circles

The coevaluation with its framing turned `n` times near the positive end, and the circle made
from it and the evaluation. Both have the oriented curves of the untwisted elbows.

## Main definitions

* `CobordismLow.FramedModel.stateTurn n`: the coevaluation turned `n` times near the plus end.
* `CobordismLow.FramedModel.circleTurn n`: the circle `stateTurn n ≫ ev`.

## Main results

* `CobordismLow.FramedBordism.oriented_rotate`: rotations keep the oriented bordism.
* `CobordismLow.FramedModel.oriented_stateTurn`, `CobordismLow.FramedModel.oriented_circleTurn`.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

/-- A change of frame of positive determinant keeps the orientation. -/
theorem FramedSurface.orientation_reframe (S : FramedSurface)
    {A : SurfaceSpace → Fin 2 → Fin 2 → ℝ} (hA : ContDiffOn ℝ ∞ A S.carrier)
    (hdet : ∀ p ∈ S.carrier, 0 < det2 (A p)) :
    (S.reframe A hA fun p hp ↦ (hdet p hp).ne').orientation = S.orientation :=
  FramedSurface.orientation_eq rfl fun q hq ↦ by
    have hd : (Matrix.of (A q)).det = det2 (A q) := by simp [Matrix.det_fin_two, det2]
    exact ⟨hq, Matrix.of (A q), hd ▸ (hdet q hq).ne', rfl,
      by rw [hd, detSign_of_pos (hdet q hq)]⟩

/-- Rotating a framed 1-bordism keeps its oriented bordism. -/
theorem FramedBordism.oriented_rotate {X Y : FramedPoints} (M : FramedBordism X Y)
    {χ : ℝ × Ambient → ℝ} (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ) :
    (M.rotate χ hχ h).oriented = M.oriented := by
  refine Canon.MooreBordism.ext rfl ?_
  refine eq_of_cylinder_eq ?_
  rw [FramedBordism.cylinder_oriented, FramedBordism.cylinder_oriented]
  exact M.toSurface.orientation_reframe
    ((contDiffOn_rotation2 hχ).comp contDiff_snd.contDiffOn fun _ hq ↦ (M.mem_curve_iff _).2 hq)
    fun _ _ ↦ by simp

/-- A turned cylinder has the orientation of the bordism that it is turned from. -/
theorem FramedBordism.orientation_turningSurface {X Y : FramedPoints} (M : FramedBordism X Y)
    {θ : SurfaceSpace → ℝ} (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) :
    (M.turningSurface θ hθ).orientation = M.toSurface.orientation :=
  M.toSurface.orientation_reframe (contDiffOn_rotation2 hθ) fun _ _ ↦ by simp

namespace FramedModel

/-- The angle of `n` turns made between the times `3/4` and `7/8` on the strand at the origin and
of no turns on the strand at the first axis point. -/
def stateAngle (n : ℤ) (x : ℝ × Ambient) : ℝ :=
  n * (2 * π) * Real.smoothTransition (8 * x.1 - 6) * (1 - Canon.firstCoord x.2)

/-- The angle of the turns is smooth. -/
theorem contDiff_stateAngle (n : ℤ) : ContDiff ℝ ∞ (stateAngle n) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const))).mul
    (contDiff_const.sub (Canon.firstCoord.contDiff.comp contDiff_snd))

/-- Up to time `3/4` there are no turns. -/
theorem stateAngle_of_le {n : ℤ} {x : ℝ × Ambient} (h : x.1 ≤ 3 / 4) : stateAngle n x = 0 := by
  rw [stateAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From time `7/8` on the turns are made on the strand at the origin. -/
theorem stateAngle_of_ge {n : ℤ} {x : ℝ × Ambient} (h : 7 / 8 ≤ x.1) :
    stateAngle n x = n * (2 * π) * (1 - Canon.firstCoord x.2) := by
  rw [stateAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- No turns have angle zero. -/
@[simp]
theorem stateAngle_zero (x : ℝ × Ambient) : stateAngle 0 x = 0 := by
  simp [stateAngle]

/-- The coevaluation is the pair of standard strands after time `3/4`. -/
theorem agreeOn_coev_pairEnd :
    FramedSurface.AgreeOn (FramedSurface.afterTime (3 / 4)) coev.toSurface pairEnd.sheet :=
  (tangentialFraming isRegularFunction_neg_elbowFn).agreeOn_pairEnd (U := {z | 3 / 4 < z.2})
    (fun z hz ↦ by
      change -Canon.Bord2.elbowFn z.2 = 1
      rw [Canon.Bord2.elbowFn_of_ge (le_of_lt hz), neg_neg])
    fun _ hq _ ↦ field_tangentialFraming_of_eq_one _ (eventually_neg_elbowFn_eq_one hq)

/-- After time `3/4` the coevaluation is at the origin or at the first axis point. -/
theorem coev_curve_of_gt {x : ℝ × Ambient} (hx : x ∈ coev.curve) (h : 3 / 4 < x.1) :
    x.2 = 0 ∨ x.2 = Canon.firstAxis :=
  mem_pairEnd.1 ((agreeOn_coev_pairEnd ((0 : ℝ), x) h).1.1 hx)

/-- The turns are whole near both ends of the coevaluation. -/
theorem isWholeNearEnds_stateAngle (n : ℤ) : coev.IsWholeNearEnds (stateAngle n) := by
  refine ⟨3 / 4, 7 / 8, by norm_num, show (7 / 8 : ℝ) < 1 by norm_num, fun x hx h ↦ ?_⟩
  rcases h with h | h
  · rw [stateAngle_of_le h.le]
    exact isWholeTurn_zero
  · rw [stateAngle_of_ge h.le]
    rcases coev_curve_of_gt hx (by linarith) with e | e <;> rw [e]
    · exact ⟨n, by simp⟩
    · rw [Canon.firstCoord_firstAxis, sub_self, mul_zero]
      exact isWholeTurn_zero

/-- The coevaluation with its framing turned `n` times near the positive end. -/
def stateTurn (n : ℤ) : FramedBordism FramedPoints.empty pairEnd :=
  coev.rotate (stateAngle n) (contDiff_stateAngle n).contDiffOn (isWholeNearEnds_stateAngle n)

/-- The circle made of the turned coevaluation and the evaluation. -/
def circleTurn (n : ℤ) : FramedBordism FramedPoints.empty FramedPoints.empty :=
  (stateTurn n).comp ev

/-- A turned coevaluation has length one. -/
@[simp]
theorem length_stateTurn (n : ℤ) : (stateTurn n).length = 1 :=
  rfl

/-- A standard circle has length two. -/
@[simp]
theorem length_circleTurn (n : ℤ) : (circleTurn n).length = 2 :=
  show (1 : ℝ) + 1 = 2 by norm_num

/-- No turns give the coevaluation. -/
theorem stateTurn_zero : stateTurn 0 = coev :=
  FramedBordism.rotate_eq_self _ _ fun x _ ↦ by
    rw [stateAngle_zero]
    exact isWholeTurn_zero

/-- The oriented bordism of a turned coevaluation is that of the coevaluation. -/
theorem oriented_stateTurn (n : ℤ) : (stateTurn n).oriented = coev.oriented :=
  coev.oriented_rotate _ _

/-- The oriented bordism of every standard circle is the same. -/
theorem oriented_circleTurn (n : ℤ) :
    (circleTurn n).oriented = coev.oriented.comp ev.oriented := by
  rw [circleTurn, FramedBordism.oriented_comp, oriented_stateTurn]

/-- The turned coevaluation is without circles. -/
theorem reachesEnds_stateTurn (n : ℤ) : (stateTurn n).toSurface.ReachesEnds :=
  reachesEnds_coev

end FramedModel

end CobordismLow
