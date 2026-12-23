import Canon.Lemmas.CobordismLow.Zigzag.Axes
import Canon.Lemmas.CobordismLow.Zigzag.FibreRelabel
import Canon.Lemmas.CobordismLow.Zigzag.Straighten

/-!
# The curves of the two cusp composites of the elbow

An elbow followed by a reflected elbow, in one strand, is a retracted curve; pushed to the origin
near its end it can be straightened, and so can its mirror image.

## Main definitions

* `CobordismLow.Models.zigzag`: the bent strand through three tagged points.
* `CobordismLow.Models.leftBend`, `CobordismLow.Models.rightBend`: the bent strand and its
  mirror image, with the ends at the origin.

## Main results

* `CobordismLow.Models.isStraightenable_leftBend`, `isStraightenable_rightBend`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.Models

/-- The position on the arc of the elbow. -/
theorem arc_param (r : ℝ) :
    arc.param r = (elbowTime r, elbowStep r • axis 0 + (r * elbowBump r) • axis 1) :=
  rfl

/-- The coordinates of the positions on the arc. -/
theorem axisCoord_arc (i : ℕ) (r : ℝ) : axisCoord i (arc.param r).2 =
    if i = 0 then elbowStep r else if i = 1 then r * elbowBump r else 0 := by
  rcases i with _ | _ | i <;> simp [arc_param]

/-- The arc before its bend. -/
theorem arc_param_of_le {r : ℝ} (h : r ≤ -(3 / 2)) : arc.param r = (2 + r, 0) := by
  rw [arc_param, elbowTime_of_le (by linarith), elbowStep_of_le (by linarith),
    elbowBump_of_le (.inr h)]
  simp

/-- The arc after its bend. -/
theorem arc_param_of_ge {r : ℝ} (h : 3 / 2 ≤ r) : arc.param r = (2 - r, axis 0) := by
  rw [arc_param, elbowTime_of_ge (by linarith), elbowStep_of_ge (by linarith),
    elbowBump_of_le (.inl h)]
  simp

/-- The bent strand through the three tagged points, between its two ends. -/
def zigzagParam (r : ℝ) : ℝ × Ambient :=
  if r ≤ 7 then (3 + (arc.param (r - 5)).1, pointTag 0 (arc.param (r - 5)).2)
  else (3 - (arc.param (r - 9)).1, bracketAxes (pointTag 1 (arc.param (r - 9)).2))

/-- The middle of the bend, as part of the first arc. -/
theorem zigzagParam_of_lt {r : ℝ} (h : r < 15 / 2) :
    zigzagParam r = (3 + (arc.param (r - 5)).1, pointTag 0 (arc.param (r - 5)).2) := by
  rw [zigzagParam]
  split_ifs with h7
  · rfl
  · rw [arc_param_of_ge (show 3 / 2 ≤ r - 5 by linarith),
      arc_param_of_le (show r - 9 ≤ -(3 / 2) by linarith)]
    refine Prod.ext (by ring) ?_
    simp [pointTag_one_zero, pointTag_zero_axis, bracketAxes_apply]

/-- The middle of the bend, as part of the second arc. -/
theorem zigzagParam_of_gt {r : ℝ} (h : 13 / 2 < r) :
    zigzagParam r = (3 - (arc.param (r - 9)).1,
        bracketAxes (pointTag 1 (arc.param (r - 9)).2)) := by
  rw [zigzagParam]
  split_ifs with h7
  · rw [arc_param_of_ge (show 3 / 2 ≤ r - 5 by linarith),
      arc_param_of_le (show r - 9 ≤ -(3 / 2) by linarith)]
    refine Prod.ext (by ring) ?_
    simp [pointTag_one_zero, pointTag_zero_axis, bracketAxes_apply]
  · rfl

/-- Before the bend the strand is straight at the origin. -/
theorem zigzagParam_of_le {r : ℝ} (h : r ≤ 7 / 2) : zigzagParam r = (r, 0) := by
  rw [zigzagParam_of_lt (by linarith), arc_param_of_le (by linarith)]
  refine Prod.ext (by ring) ?_
  simp [pointTag_zero_zero]

/-- After the bend the strand is straight at the first unit vector. -/
theorem zigzagParam_of_ge {r : ℝ} (h : 21 / 2 ≤ r) : zigzagParam r = (r - 8, axis 0) := by
  rw [zigzagParam_of_gt (by linarith), arc_param_of_ge (by linarith)]
  refine Prod.ext (by ring) ?_
  simp [pointTag_one_axis, bracketAxes_apply]
  module

/-- The bent strand is smooth. -/
theorem contDiff_zigzagParam : ContDiff ℝ ∞ zigzagParam := by
  have ht : ∀ c : ℝ, ContDiff ℝ ∞ fun r : ℝ ↦ arc.param (r - c) := fun c ↦
    arc.contDiff_param.comp (contDiff_id.sub contDiff_const)
  have hp : ∀ b : ℝ, ContDiff ℝ ∞ (pointTag b) := fun b ↦
    contDiff_const.add shiftCoords.toContinuousLinearMap.contDiff
  refine contDiff_iff_contDiffAt.2 fun r ↦ ?_
  rcases lt_or_ge r (15 / 2) with h | h
  · refine (((contDiff_const (c := (3 : ℝ))).add (ht 5).fst).prodMk
      ((hp 0).comp (ht 5).snd)).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact zigzagParam_of_lt hx
  · refine (((contDiff_const (c := (3 : ℝ))).sub (ht 9).fst).prodMk
      (bracketAxes.contDiff.comp ((hp 1).comp (ht 9).snd))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 13 / 2 < r by linarith)] with x hx
    exact zigzagParam_of_gt hx

/-- The parameter of the bent strand from the time and the position. -/
def zigzagCoord (p : ℝ × Ambient) : ℝ :=
  let K := p.1 + axisCoord 1 p.2 * (10 - 2 * p.1) + 8 * axisCoord 0 p.2
  K + (1 - stepBetween (3 / 2) 2 p.1) * (axisCoord 0 p.2 + axisCoord 1 p.2) *
        (9 + axisCoord 2 p.2 - K) +
    stepBetween 4 (9 / 2) p.1 * (1 - axisCoord 0 p.2) * (5 + axisCoord 2 p.2 - K)

/-- The coordinates of the positions along the first arc. -/
theorem axisCoord_zigzagParam_of_le {r : ℝ} (h : r ≤ 7) (i : ℕ) :
    axisCoord i (zigzagParam r).2 = if i = 1 then elbowStep (r - 5)
      else if i = 2 then (r - 5) * elbowBump (r - 5) else 0 := by
  rw [zigzagParam_of_lt (by linarith)]
  rcases i with _ | i
  · simp
  · rw [axisCoord_succ_pointTag, axisCoord_arc]
    rcases i with _ | _ | i <;> simp

/-- The coordinates of the positions along the second arc. -/
theorem axisCoord_zigzagParam_of_ge {r : ℝ} (h : 7 ≤ r) (i : ℕ) :
    axisCoord i (zigzagParam r).2 = if i = 0 then elbowStep (r - 9)
      else if i = 1 then 1 - elbowStep (r - 9)
      else if i = 2 then (r - 9) * elbowBump (r - 9) else 0 := by
  rw [zigzagParam_of_gt (by linarith), bracketAxes_apply]
  rcases i with _ | _ | _ | i <;> simp [axisCoord_arc]
  ring

/-- The parameter is recovered. -/
theorem zigzagCoord_zigzagParam (r : ℝ) : zigzagCoord (zigzagParam r) = r := by
  rcases le_total r 7 with h | h
  · have ht : (zigzagParam r).1 = 3 + elbowTime (r - 5) := by
      rw [zigzagParam_of_lt (by linarith)]; rfl
    simp only [zigzagCoord, axisCoord_zigzagParam_of_le h, ht]
    norm_num
    set ρ := r - 5 with hρ
    rcases le_total ρ (-(1 / 2)) with h₁ | h₁
    · rw [elbowStep_of_le h₁, elbowTime_of_le h₁]
      rcases le_total ρ (-1) with h₂ | h₂
      · rw [stepBetween_of_le (by norm_num) (show 3 + (2 + ρ) ≤ 4 by linarith)]
        linarith
      · rw [elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
        linear_combination hρ
    rcases le_total (1 / 2) ρ with h₂ | h₂
    · rw [elbowStep_of_ge h₂, elbowTime_of_ge h₂,
        stepBetween_of_ge (show (3 : ℝ) / 2 < 2 by norm_num) (show 2 ≤ 3 + (2 - ρ) by linarith)]
      rcases le_total 1 ρ with h₃ | h₃
      · rw [stepBetween_of_le (by norm_num) (show 3 + (2 - ρ) ≤ 4 by linarith)]
        linarith
      · rw [elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
        linear_combination hρ
    · have ht' := le_elbowTime h₁ h₂
      rw [stepBetween_of_ge (show (3 : ℝ) / 2 < 2 by norm_num)
          (show 2 ≤ 3 + elbowTime ρ by linarith),
        stepBetween_of_ge (show (4 : ℝ) < 9 / 2 by norm_num)
          (show 9 / 2 ≤ 3 + elbowTime ρ by linarith),
        elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      linear_combination hρ
  · have ht : (zigzagParam r).1 = 3 - elbowTime (r - 9) := by
      rw [zigzagParam_of_gt (by linarith)]; rfl
    simp only [zigzagCoord, axisCoord_zigzagParam_of_ge h, ht]
    norm_num
    set ρ := r - 9 with hρ
    rcases le_total ρ (-(1 / 2)) with h₁ | h₁
    · rw [elbowStep_of_le h₁, elbowTime_of_le h₁,
        stepBetween_of_le (show (4 : ℝ) < 9 / 2 by norm_num) (show 3 - (2 + ρ) ≤ 4 by linarith)]
      rcases le_total ρ (-1) with h₂ | h₂
      · rw [stepBetween_of_ge (by norm_num) (show 2 ≤ 3 - (2 + ρ) by linarith)]
        linarith
      · rw [elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
        linear_combination hρ
    rcases le_total (1 / 2) ρ with h₂ | h₂
    · rw [elbowStep_of_ge h₂, elbowTime_of_ge h₂]
      rcases le_total 1 ρ with h₃ | h₃
      · rw [stepBetween_of_ge (show (3 : ℝ) / 2 < 2 by norm_num)
          (show 2 ≤ 3 - (2 - ρ) by linarith)]
        linear_combination hρ
      · rw [elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
        linear_combination hρ
    · have ht' := le_elbowTime h₁ h₂
      rw [stepBetween_of_le (show (3 : ℝ) / 2 < 2 by norm_num)
          (show 3 - elbowTime ρ ≤ 3 / 2 by linarith),
        stepBetween_of_le (show (4 : ℝ) < 9 / 2 by norm_num)
          (show 3 - elbowTime ρ ≤ 4 by linarith),
        elbowBump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
      linear_combination hρ

/-- The bent strand as a retracted curve. -/
def zigzag : RetractedCurve where
  param := zigzagParam
  coord := zigzagCoord
  contDiff_param := contDiff_zigzagParam
  contDiff_coord := by
    have hx : ∀ i, ContDiff ℝ ∞ fun p : ℝ × Ambient ↦ axisCoord i p.2 := fun i ↦
      (axisCoord i).contDiff.comp contDiff_snd
    have hs : ∀ u v : ℝ, ContDiff ℝ ∞ fun p : ℝ × Ambient ↦ stepBetween u v p.1 := fun u v ↦
      (contDiff_stepBetween u v).comp contDiff_fst
    have hK := (contDiff_fst.add ((hx 1).mul (contDiff_const (c := (10 : ℝ)).sub
      (contDiff_const (c := (2 : ℝ)).mul contDiff_fst)))).add
      (contDiff_const (c := (8 : ℝ)).mul (hx 0))
    exact (hK.add (((contDiff_const.sub (hs _ _)).mul ((hx 0).add (hx 1))).mul
      ((contDiff_const.add (hx 2)).sub hK))).add (((hs _ _).mul (contDiff_const.sub (hx 0))).mul
      ((contDiff_const.add (hx 2)).sub hK))
  coord_param := zigzagCoord_zigzagParam

/-- The strand stays in bounded times. -/
theorem zigzagParam_fst_mem (r : ℝ) :
    (zigzagParam r).1 ∈ Icc (min r (1 / 2)) (max (11 / 2) (r - 8)) := by
  rcases le_total r 7 with h | h
  · rw [zigzagParam_of_lt (by linarith)]
    refine ⟨?_, (add_le_add_right (elbowTime_le _) 3).trans (le_max_of_le_left (by norm_num))⟩
    show min r (1 / 2) ≤ 3 + elbowTime _
    rcases le_total (r - 5) (-(1 / 2)) with h₁ | h₁
    · rw [elbowTime_of_le h₁]
      linarith [min_le_left r (1 / 2)]
    rcases le_total (1 / 2) (r - 5) with h₂ | h₂
    · rw [elbowTime_of_ge h₂]
      linarith [min_le_right r (1 / 2)]
    · linarith [le_elbowTime h₁ h₂, min_le_right r (1 / 2)]
  · rw [zigzagParam_of_gt (by linarith)]
    refine ⟨?_, ?_⟩
    · show min r (1 / 2) ≤ 3 - elbowTime _
      linarith [elbowTime_le (r - 9), min_le_right r (1 / 2)]
    · show 3 - elbowTime _ ≤ _
      rcases le_total (1 / 2) (r - 9) with h₂ | h₂
      · rw [elbowTime_of_ge h₂]
        linarith [le_max_right (11 / 2) (r - 8)]
      rcases le_total (r - 9) (-(1 / 2)) with h₁ | h₁
      · rw [elbowTime_of_le h₁]
        linarith [le_max_left (11 / 2) (r - 8)]
      · linarith [le_elbowTime h₁ h₂, le_max_left (11 / 2) (r - 8)]

/-- The switch that brings the far end to the origin. -/
def endShift (t : ℝ) : ℝ := stepBetween (57 / 10) (29 / 5) t

/-- The switch is smooth. -/
theorem contDiff_endShift : ContDiff ℝ ∞ endShift := contDiff_stepBetween _ _

/-- The switch early. -/
theorem endShift_of_le {t : ℝ} (h : t ≤ 57 / 10) : endShift t = 0 :=
  stepBetween_of_le (by norm_num) h

/-- The switch late. -/
theorem endShift_of_ge {t : ℝ} (h : 29 / 5 ≤ t) : endShift t = 1 :=
  stepBetween_of_ge (by norm_num) h

/-- The motion that brings the far end to the origin. -/
def leftShift : FibreMap where
  toFun p := p.2 - endShift p.1 • axis 0
  invFun p := p.2 + endShift p.1 • axis 0
  contDiff_toFun := contDiff_snd.sub ((contDiff_endShift.comp contDiff_fst).smul contDiff_const)
  contDiff_invFun := contDiff_snd.add ((contDiff_endShift.comp contDiff_fst).smul contDiff_const)
  left_inv _ x := sub_add_cancel x _
  right_inv _ x := add_sub_cancel_right x _

/-- The rebracketing that also brings the near end of the mirrored strand to the origin. -/
def rightShift : FibreMap where
  toFun p := bracketAxesInv p.2 - endShift (6 - p.1) • (axis 0 + axis 1)
  invFun p := bracketAxes (p.2 + endShift (6 - p.1) • (axis 0 + axis 1))
  contDiff_toFun := (bracketAxesInv.contDiff.comp contDiff_snd).sub
    ((contDiff_endShift.comp (contDiff_const.sub contDiff_fst)).smul contDiff_const)
  contDiff_invFun := bracketAxes.contDiff.comp (contDiff_snd.add
    ((contDiff_endShift.comp (contDiff_const.sub contDiff_fst)).smul contDiff_const))
  left_inv t x := by simp
  right_inv t x := by simp

/-- The bent strand with both ends at the origin. -/
def leftBend : RetractedCurve where
  param r := ((zigzagParam r).1, leftShift.toFun (zigzagParam r))
  coord p := zigzagCoord (p.1, leftShift.invFun p)
  contDiff_param := contDiff_zigzagParam.fst.prodMk
    (leftShift.contDiff_toFun.comp contDiff_zigzagParam)
  contDiff_coord := zigzag.contDiff_coord.comp (contDiff_fst.prodMk leftShift.contDiff_invFun)
  coord_param r := by
    show zigzagCoord ((zigzagParam r).1, _) = r
    rw [leftShift.left_inv (zigzagParam r).1 (zigzagParam r).2]
    exact zigzagCoord_zigzagParam r

/-- The mirror image of the bent strand, with both ends at the origin. -/
def rightBend : RetractedCurve where
  param r := (6 - (zigzagParam (14 - r)).1,
    rightShift.toFun (6 - (zigzagParam (14 - r)).1, (zigzagParam (14 - r)).2))
  coord p := 14 - zigzagCoord (6 - p.1, rightShift.invFun p)
  contDiff_param := by
    have h := contDiff_zigzagParam.comp
      (contDiff_const (c := (14 : ℝ)).sub (contDiff_id (E := ℝ) (𝕜 := ℝ) (n := ∞)))
    exact (contDiff_const.sub h.fst).prodMk
      (rightShift.contDiff_toFun.comp ((contDiff_const.sub h.fst).prodMk h.snd))
  contDiff_coord := contDiff_const.sub
    (zigzag.contDiff_coord.comp ((contDiff_const.sub contDiff_fst).prodMk
      rightShift.contDiff_invFun))
  coord_param r := by
    show 14 - zigzagCoord (6 - (6 - (zigzagParam (14 - r)).1), _) = r
    rw [rightShift.left_inv, sub_sub_cancel, zigzagCoord_zigzagParam, sub_sub_cancel]

/-- The parameter does not see axes after the first three. -/
theorem zigzagCoord_add (t : ℝ) (u : Ambient) (x y : ℝ) :
    zigzagCoord (t, u + (x • axis 5 + y • axis 6)) = zigzagCoord (t, u) := by
  simp [zigzagCoord]

/-- The bent strand can be straightened. -/
theorem isStraightenable_leftBend : IsStraightenable leftBend (1 / 10) 15 8 where
  pos := by norm_num
  lt := by norm_num
  nonneg := by norm_num
  param_of_le r hr := by
    show ((zigzagParam r).1, _) = _
    rw [zigzagParam_of_le (by linarith)]
    simp [leftShift, endShift_of_le (show r ≤ 57 / 10 by linarith)]
  param_of_ge r hr := by
    show ((zigzagParam r).1, _) = _
    rw [zigzagParam_of_ge (by linarith)]
    simp [leftShift, endShift_of_ge (show 29 / 5 ≤ r - 8 by linarith)]
  time_mem r hr := by
    have h := zigzagParam_fst_mem r
    exact ⟨(le_min hr.1 (by norm_num)).trans h.1,
      h.2.trans (max_le (by norm_num) (by linarith [hr.2]))⟩
  axisCoord_five r := by
    rcases le_total r 7 with h | h
    · simp [leftBend, leftShift, axisCoord_zigzagParam_of_le h]
    · simp [leftBend, leftShift, axisCoord_zigzagParam_of_ge h]
  axisCoord_six r := by
    rcases le_total r 7 with h | h
    · simp [leftBend, leftShift, axisCoord_zigzagParam_of_le h]
    · simp [leftBend, leftShift, axisCoord_zigzagParam_of_ge h]
  coord_add p x y := by
    show zigzagCoord (p.1, _) = zigzagCoord (p.1, _)
    rw [← zigzagCoord_add p.1 (leftShift.invFun p) x y]
    congr 2
    simp [leftShift]
    module

/-- The mirror image can be straightened. -/
theorem isStraightenable_rightBend : IsStraightenable rightBend (1 / 10) 15 8 where
  pos := by norm_num
  lt := by norm_num
  nonneg := by norm_num
  param_of_le r hr := by
    show (6 - (zigzagParam (14 - r)).1, _) = _
    rw [zigzagParam_of_ge (by linarith)]
    refine Prod.ext (by ring) ?_
    simp [rightShift, endShift_of_ge (show 29 / 5 ≤ 14 - r - 8 by linarith),
      bracketAxesInv_apply]
  param_of_ge r hr := by
    show (6 - (zigzagParam (14 - r)).1, _) = _
    rw [zigzagParam_of_le (by linarith)]
    refine Prod.ext (by ring) ?_
    simp [rightShift, endShift_of_le (show 14 - r ≤ 57 / 10 by linarith)]
  time_mem r hr := by
    show 6 - (zigzagParam (14 - r)).1 ∈ _
    have h := zigzagParam_fst_mem (14 - r)
    have h₁ : -1 ≤ (zigzagParam (14 - r)).1 :=
      (le_min (by linarith [hr.2]) (by norm_num)).trans h.1
    have h₂ : (zigzagParam (14 - r)).1 ≤ 59 / 10 :=
      h.2.trans (max_le (by norm_num) (by linarith [hr.1]))
    constructor <;> linarith
  axisCoord_five r := by
    rcases le_total (14 - r) 7 with h | h
    · simp [rightBend, rightShift, bracketAxesInv_apply, axisCoord_zigzagParam_of_le h]
    · simp [rightBend, rightShift, bracketAxesInv_apply, axisCoord_zigzagParam_of_ge h]
  axisCoord_six r := by
    rcases le_total (14 - r) 7 with h | h
    · simp [rightBend, rightShift, bracketAxesInv_apply, axisCoord_zigzagParam_of_le h]
    · simp [rightBend, rightShift, bracketAxesInv_apply, axisCoord_zigzagParam_of_ge h]
  coord_add p x y := by
    show 14 - zigzagCoord (6 - p.1, _) = 14 - zigzagCoord (6 - p.1, _)
    rw [← zigzagCoord_add (6 - p.1) (rightShift.invFun p) x y]
    congr 3
    simp [rightShift, bracketAxes_apply]
    module

end CobordismLow.Models
