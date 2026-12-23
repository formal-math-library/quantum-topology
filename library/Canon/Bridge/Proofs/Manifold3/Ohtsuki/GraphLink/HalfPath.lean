/-
A half at the end of the node isotopy in the plane of its strand.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GlueLink
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.StageCurve
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingPoint
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandAngle

/-!
# A half in the plane of its strand

At the end of the isotopy at a node a half is, short of its line, a curve of the coordinate plane
of its slot inside the window of its line and, from its line on, a band in the disc of its strand.
So it is a turn about the axis, monotone along the half, with a radial coordinate.

## Main definitions

* `GraphLink.halfAlong`: the coordinate along the axis.
* `GraphLink.halfTurn`, `GraphLink.halfRadial`: the turn and the radial coordinate.

## Main results

* `GraphLink.halfTurn_eq_window`, `GraphLink.halfRadial_eq_band`: the two descriptions.
* `GraphLink.antitoneOn_halfTurn`: the turn is monotone along a half.
* `GraphLink.halfCurve_eq_window`, `GraphLink.halfCurve_eq_band`: the point.
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.StrandSystem (sweep)
open Clasper (slotRot)
open Clasper.GraphLink (axialA axialB axialBound ovalRadius nodeRadius mirrorMap breadth_pos)
open Clasper.ModelBridge (step step_eq_zero step_eq_one step_nonneg step_le_one contDiff_step
  breadth reach reach_pos)

variable {N d : ℕ}

/-! ### The coordinates along and across -/

/-- The abscissa of the last shape in its slot. -/
def halfX (φ : ℝ) : ℝ := ovalRadius φ * cos φ

/-- The ordinate of the last shape in its slot. -/
def halfY (φ : ℝ) : ℝ := ovalRadius φ * sin φ

/-- The coordinate along the axis of the line `j` at the end of the isotopy at a node. -/
def halfAlong (k : ℝ) (j : Fin 3) (φ : ℝ) : ℝ :=
  k * axialA φ + alongShift j k (halfX φ) (halfY φ)

variable {φ : ℝ}

/-- The radius at the last stage of the isotopy at a node is that of the oval. -/
theorem nodeRadius_three (φ : ℝ) : nodeRadius 3 φ = ovalRadius φ := by
  simp [nodeRadius, Clasper.GraphLink.stage_of_ge (j := 1) (v := 3) (by norm_num)]

/-- A point with abscissa beyond `5 / 2` lies at an angle with cosine above `21 / 25`. -/
theorem lt_cos_of_lt_halfX (h : 5 / 2 < halfX φ) : 21 / 25 < cos φ :=
  lt_of_not_ge fun h' => (ovalRadius_mul_cos_le h').not_gt h

/-- On a leg the abscissa is `8 / 5` times the absolute cotangent of the angle. -/
theorem halfX_eq_leg (h : 4 / 5 ≤ cos φ) : halfX φ = 8 / 5 * (cos φ / |sin φ|) := by
  rw [halfX, ovalRadius_eq_leg h]; ring

/-- On a leg the ordinate is `8 / 5` on the upper side and `-8 / 5` on the lower one. -/
theorem halfY_eq_leg (hφ : φ ∈ Ioo 0 (2 * π)) (h : 4 / 5 ≤ cos φ) :
    halfY φ = if φ < π then 8 / 5 else -(8 / 5) := by
  have hne := Clasper.GraphLink.sin_ne_zero_of_cos (Clasper.GraphLink.cos_lt_one_of_mem hφ)
    (by linarith)
  rw [halfY, ovalRadius_eq_leg h]
  split_ifs with hp
  · have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hp
    rw [abs_of_pos hs, div_mul_cancel₀ _ hne]
  · have hs : sin φ ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hφ.2]) (by linarith [not_lt.1 hp])
    rw [abs_of_nonpos hs]
    field_simp

/-- On a leg the ordinate has absolute value `8 / 5`. -/
theorem abs_halfY_eq (hφ : φ ∈ Ioo 0 (2 * π)) (h : 4 / 5 ≤ cos φ) : |halfY φ| = 8 / 5 := by
  rw [halfY_eq_leg hφ h]; split_ifs <;> norm_num

/-- The ordinate of a half never exceeds `8 / 5` in absolute value. -/
theorem abs_halfY_le (hφ : φ ∈ Ioo 0 (2 * π)) : |halfY φ| ≤ 8 / 5 := by
  obtain ⟨g0, g1⟩ := Clasper.GraphLink.frontWeight_mem φ
  obtain ⟨d0, d1⟩ := Clasper.GraphLink.dropWeight_mem φ
  have hlo : -1 ≤ Clasper.GraphLink.backRadius φ * sin φ :=
    (Clasper.GraphLink.back_mul_le (neg_one_le_sin φ) le_rfl (sin_le_one φ)).2.1
  have hhi : Clasper.GraphLink.backRadius φ * sin φ ≤ 8 / 5 :=
    (Clasper.GraphLink.back_mul_le (neg_one_le_sin φ) le_rfl (sin_le_one φ)).2.2
  have hin := (convex_Icc (-(8 / 5) : ℝ) (8 / 5))
    (x := Clasper.GraphLink.backRadius φ * sin φ) ⟨by linarith, hhi⟩
    (y := if 0 ≤ sin φ then (8 / 5 : ℝ) else -(1 + 3 / 5 * Clasper.GraphLink.dropWeight φ))
    (by split_ifs <;> constructor <;> linarith) (sub_nonneg.2 g1) g0 (sub_add_cancel 1 _)
  rw [halfY, Clasper.GraphLink.ovalRadius_mul_sin φ (Clasper.GraphLink.cos_lt_one_of_mem hφ)]
  exact abs_le.2 hin

/-- The first axial coordinate in terms of abscissa and ordinate. -/
theorem axialA_eq (φ : ℝ) : axialA φ = halfX φ / reach + halfY φ / (2 * breadth) := by
  simp only [axialA, halfX, halfY, reach]
  field_simp

/-- The second axial coordinate is the ordinate divided by the breadth. -/
theorem axialB_eq (φ : ℝ) : axialB φ = halfY φ / breadth := by
  simp only [axialB, halfY]; ring

/-- The second axial coordinate is at most `3 / 2` in absolute value along a half. -/
theorem abs_axialB_le (hφ : φ ∈ Ioo 0 (2 * π)) : |axialB φ| ≤ 3 / 2 := by
  rw [axialB_eq, abs_div, abs_of_pos breadth_pos, div_le_iff₀ breadth_pos, breadth]
  linarith [abs_halfY_le hφ]

/-- The reach of a slot lies between `7 / 5` and `3 / 2`. -/
theorem reach_bounds : 7 / 5 ≤ reach ∧ reach ≤ 3 / 2 := by
  have h3 : √3 ≤ 174 / 100 ∧ (173 / 100 : ℝ) ≤ √3 :=
    ⟨by rw [Real.sqrt_le_iff]; norm_num, Real.le_sqrt_of_sq_le (by norm_num)⟩
  have h0 : 0 < √3 := by positivity
  simp only [reach, breadth]
  constructor
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith

/-- The first axial coordinate is at least `-3`, and at most `3` as long as the abscissa is at
most `51 / 20`. -/
theorem axialA_bounds (hφ : φ ∈ Ioo 0 (2 * π)) :
    -3 ≤ axialA φ ∧ (halfX φ ≤ 51 / 20 → axialA φ ≤ 3) := by
  obtain ⟨r1, -⟩ := reach_bounds
  obtain ⟨y1, y2⟩ := abs_le.1 (abs_halfY_le hφ)
  have hy : -1 ≤ halfY φ / (2 * breadth) ∧ halfY φ / (2 * breadth) ≤ 1 := by
    rw [le_div_iff₀ (by linarith [breadth_pos]), div_le_iff₀ (by linarith [breadth_pos]), breadth]
    constructor <;> linarith
  rw [axialA_eq]
  refine ⟨?_, fun hx => ?_⟩
  · have : -2 ≤ halfX φ / reach := by
      rw [le_div_iff₀ reach_pos]
      rcases le_or_gt 0 (cos φ) with hc | hc
      · have := mul_nonneg (zero_le_one.trans (Clasper.GraphLink.one_le_ovalRadius
          (Clasper.GraphLink.cos_lt_one_of_mem hφ))) hc
        rw [halfX]; linarith
      · have h2 := (Clasper.GraphLink.radius_le_two (φ := φ) (by linarith)).2
        rw [halfX]
        nlinarith [neg_one_le_cos φ]
    linarith
  · have : halfX φ / reach ≤ 2 := by rw [div_le_iff₀ reach_pos]; linarith
    linarith

/-- The coordinate along moves only forwards. -/
theorem mul_axialA_le_halfAlong {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) (j : Fin 3)
    (hφ : φ ∈ Ioo 0 (2 * π)) (hx : halfX φ ≤ 51 / 20) :
    k * axialA φ ≤ halfAlong k j φ := by
  obtain ⟨y1, y2⟩ := abs_le.1 (abs_halfY_le hφ)
  have hb := breadth_pos
  refine le_add_of_nonneg_right (add_nonneg (mul_nonneg step_nonneg (mul_nonneg hk.le ?_)) ?_)
  · rw [sub_nonneg, div_le_iff₀ (by linarith), breadth]; linarith
  rcases le_or_gt (halfX φ) (127 / 50) with hl | hl
  · rw [growStep, step_eq_zero (by norm_num) hl, zero_mul]
  refine mul_nonneg step_nonneg (sub_nonneg.2 ?_)
  obtain ⟨r1, -⟩ := reach_bounds
  have e₁ : halfX φ / reach ≤ 2 := by rw [div_le_iff₀ reach_pos]; linarith
  have e₂ : (-1 / 10 : ℝ) ≤ 10 * (halfX φ - 51 / 20) / ![1, 2, 2] j := by
    rw [le_div_iff₀ (by fin_cases j <;> norm_num)]
    fin_cases j <;> norm_num <;> linarith
  rw [bandAlong]
  nlinarith [div_nonneg (show 0 ≤ halfX φ by linarith) reach_pos.le]

/-- Short of the line the coordinate along is short of `7/3`. -/
theorem halfAlong_le {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 10) (j : Fin 3)
    (hφ : φ ∈ Ioo 0 (2 * π)) (hx : halfX φ ≤ 51 / 20) : halfAlong k j φ ≤ 7 / 3 := by
  have hA := (axialA_bounds hφ).2 hx
  obtain ⟨y1, y2⟩ := abs_le.1 (abs_halfY_le hφ)
  have hw : halfY φ / (2 * breadth) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ (by linarith [breadth_pos]), div_le_iff₀ (by linarith [breadth_pos]),
      breadth]
    constructor <;> linarith
  have hs : straightStep (halfX φ) ∈ Icc (0 : ℝ) 1 := ⟨step_nonneg, step_le_one⟩
  have hk1 : k * (axialA φ + straightStep (halfX φ) * (1 - halfY φ / (2 * breadth))) ≤ 1 / 2 := by
    have : straightStep (halfX φ) * (1 - halfY φ / (2 * breadth)) ≤ 2 :=
      (mul_le_of_le_one_left (by linarith [hw.2]) hs.2).trans (by linarith [hw.1])
    nlinarith
  rcases le_or_gt (halfX φ) (127 / 50) with hl | hl
  · rw [halfAlong, alongShift, growStep, step_eq_zero (by norm_num) hl]
    nlinarith
  · have hone : straightStep (halfX φ) = 1 := step_eq_one (by norm_num) hl.le
    have hb : bandAlong j (halfX φ) ≤ 7 / 3 := by
      rw [bandAlong, add_le_iff_nonpos_right]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by fin_cases j <;> norm_num)
    rw [hone, one_mul] at hk1
    have e : halfAlong k j φ = (1 - growStep (halfX φ)) * (k * (axialA φ + (1 - halfY φ /
        (2 * breadth)))) + growStep (halfX φ) * bandAlong j (halfX φ) := by
      rw [halfAlong, alongShift, hone, axialA_eq]; ring
    rw [e]
    exact (convex_Iic (7 / 3 : ℝ)) (mem_Iic.2 (hk1.trans (by norm_num))) hb
      (sub_nonneg.2 step_le_one) step_nonneg (sub_add_cancel 1 _)

/-- At the apex `φ = π` the coordinate along the axis is the unshifted `k * axialA π`. -/
theorem halfAlong_pi (k : ℝ) (j : Fin 3) : halfAlong k j π = k * axialA π := by
  rw [halfAlong, alongShift_eq_zero _ _ _ ?_, add_zero]
  linarith [ovalRadius_mul_cos_le (φ := π) (by norm_num), show halfX π = ovalRadius π * cos π
    from rfl]

/-! ### The turn and the radial coordinate -/

/-- The turn about the axis along the half at the place `a`. -/
def halfTurn (fw : Fin d → Bool) (k c : ℝ) (β : Fin d × Fin 3 → ℝ) (a : Fin d × Fin 3) (φ : ℝ) :
    ℝ :=
  if cos φ ≤ 21 / 25 then
    slotClock d a.1 (fw a.1) c (slotTime a.2) +
      dirSign (fw a.1) * lineSign a.2 * c * (k * axialB φ) / (5 * d)
  else
    (lineAngle a.1 (fw a.1) c a.2 +
      bandAngle (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ)) / (2 * π)

/-- The radial coordinate along the half at the place `a`. -/
def halfRadial (fw : Fin d → Bool) (k c : ℝ) (β : Fin d × Fin 3 → ℝ) (a : Fin d × Fin 3)
    (φ : ℝ) : ℝ :=
  if halfX φ ≤ 2555 / 1000 then ![1, 2, 2] a.2 * (halfAlong k a.2 φ - 7 / 3)
  else -Real.log ‖bandPlane (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ)‖

variable {fw : Fin d → Bool} {k c : ℝ} {β : Fin d × Fin 3 → ℝ} {a : Fin d × Fin 3}

/-- Where `21 / 25 < cos φ` the turn is the slot's clock plus the angle of the band in full turns.
-/
theorem halfTurn_eq_band (h : 21 / 25 < cos φ) :
    halfTurn fw k c β a φ = slotClock d a.1 (fw a.1) c (slotTime a.2) +
      bandAngle (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ) / (2 * π) := by
  rw [halfTurn, if_neg (not_le.2 h), lineAngle]
  field_simp

/-- The band rate at height `y`, in full turns, is the signed coordinate across of the slot. -/
theorem bandRate_mul_div (fw : Fin d → Bool) (k c y : ℝ) (a : Fin d × Fin 3) :
    bandRate d (fw a.1) k c a.2 * y / (2 * π) =
      dirSign (fw a.1) * lineSign a.2 * c * (k * (y / breadth)) / (5 * d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
  have hb := breadth_pos
  rw [bandRate_eq]
  field_simp

/-- **In the window the turn follows the coordinate across.** -/
theorem halfTurn_eq_window (hx : halfX φ ≤ 639 / 250) :
    halfTurn fw k c β a φ = slotClock d a.1 (fw a.1) c (slotTime a.2) +
      dirSign (fw a.1) * lineSign a.2 * c * (k * axialB φ) / (5 * d) := by
  rcases le_or_gt (cos φ) (21 / 25) with h | h
  · rw [halfTurn, if_pos h]
  · rw [halfTurn_eq_band h, bandAngle_start hx, bandRate_mul_div, axialB_eq]

/-- Up to abscissa `2555 / 1000` the radial coordinate follows the coordinate along the axis. -/
theorem halfRadial_eq_window (hx : halfX φ ≤ 2555 / 1000) :
    halfRadial fw k c β a φ = ![1, 2, 2] a.2 * (halfAlong k a.2 φ - 7 / 3) := if_pos hx

/-- **From the line on the radial coordinate is that of the band.** -/
theorem halfRadial_eq_band (hx : 51 / 20 ≤ halfX φ) :
    halfRadial fw k c β a φ =
      -Real.log ‖bandPlane (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ)‖ := by
  rcases le_or_gt (halfX φ) (2555 / 1000) with h | h
  swap
  · exact if_neg (not_le.2 h)
  have hσ : (![1, 2, 2] a.2 : ℝ) ≠ 0 := by
    obtain ⟨v, j⟩ := a; fin_cases j <;> norm_num
  rw [halfRadial_eq_window h, bandPlane_of_le (by linarith), norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.log_exp, halfAlong, alongShift, straightStep, growStep,
    step_eq_one (by norm_num) (by linarith), step_eq_one (by norm_num) hx, axialA_eq, bandAlong]
  field_simp
  ring

/-- Up to the line the radial coordinate of a half is non-positive. -/
theorem halfRadial_nonpos (hk : 0 < k) (hk' : k ≤ 1 / 10) (hφ : φ ∈ Ioo 0 (2 * π))
    (hx : halfX φ ≤ 51 / 20) : halfRadial fw k c β a φ ≤ 0 := by
  rw [halfRadial_eq_window (by linarith)]
  refine mul_nonpos_of_nonneg_of_nonpos (by obtain ⟨v, j⟩ := a; fin_cases j <;> norm_num) ?_
  linarith [halfAlong_le hk hk' a.2 hφ hx]

/-- From the line to abscissa `13 / 5` the radial coordinate of a half is non-negative. -/
theorem halfRadial_nonneg (hβ : |β a| < 1) (hx : 51 / 20 ≤ halfX φ) (hx' : halfX φ ≤ 13 / 5) :
    0 ≤ halfRadial fw k c β a φ := by
  rw [halfRadial_eq_band hx, neg_nonneg]
  refine Real.log_nonpos (norm_nonneg _) ?_
  obtain ⟨h1, h2⟩ := norm_bandPlane_lt_one_iff (l := bandRate d (fw a.1) k c a.2) hβ hx'
    (halfY φ)
  rcases hx.eq_or_lt with h | h
  exacts [(h2.2 h.symm).le, (h1.2 h).le]

/-! ### Monotonicity -/

/-- Along the legs the abscissa grows towards the ends. -/
theorem halfX_le_halfX {ψ : ℝ} (h : 4 / 5 ≤ cos φ) (hle : cos φ ≤ cos ψ) (hψ : cos ψ < 1) :
    halfX φ ≤ halfX ψ := by
  rw [halfX_eq_leg h, halfX_eq_leg (h.trans hle)]
  have hne : ∀ x, cos x < 1 → 4 / 5 ≤ cos x → 0 < |sin x| := fun x a b =>
    abs_pos.2 (Clasper.GraphLink.sin_ne_zero_of_cos a (by linarith))
  have hs := hne ψ hψ (h.trans hle)
  have hs' : |sin ψ| ≤ |sin φ| := sq_le_sq.1 (by
    nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ])
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by linarith) hle hs hs') (by norm_num)

variable {Λ : SlotLayout d N} {ε : ℝ} (h : IsChartData Λ fw k c ε β)
include h

/-- For chart data the band turns a half by less than a quarter turn at any of its ordinates. -/
theorem bandSpeed_mul_halfY_lt (hφ : φ ∈ Ioo 0 (2 * π)) (a : Fin d × Fin 3) :
    |bandSpeed (β a) (bandRate d (fw a.1) k c a.2) * halfY φ| < π / 2 :=
  abs_bandSpeed_mul_lt (h.speed_lt a) ((abs_halfY_le hφ).trans (by norm_num))

/-- **The two coordinates are smooth.** -/
theorem contDiffAt_halfTurn_halfRadial (hφ : φ ∈ Ioo 0 (2 * π)) (a : Fin d × Fin 3) :
    ContDiffAt ℝ ∞ (halfTurn fw k c β a) φ ∧ ContDiffAt ℝ ∞ (halfRadial fw k c β a) φ := by
  have hc1 := Clasper.GraphLink.cos_lt_one_of_mem hφ
  have hR := Clasper.GraphLink.contDiffAt_ovalRadius hc1
  have hX : ContDiffAt ℝ ∞ halfX φ := hR.mul contDiff_cos.contDiffAt
  have hY : ContDiffAt ℝ ∞ halfY φ := hR.mul contDiff_sin.contDiffAt
  have hnear : ∀ᶠ x in 𝓝 φ, x ∈ Ioo 0 (2 * π) := isOpen_Ioo.mem_nhds hφ
  constructor
  · rcases lt_or_ge (cos φ) (847 / 1000) with hc | hc
    · have hB : ContDiffAt ℝ ∞ axialB φ := (hR.div_const _).mul contDiff_sin.contDiffAt
      have hW : ContDiffAt ℝ ∞ (fun x => slotClock d a.1 (fw a.1) c (slotTime a.2) +
          dirSign (fw a.1) * lineSign a.2 * c * (k * axialB x) / (5 * d)) φ :=
        contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.mul hB)).div_const _)
      refine hW.congr_of_eventuallyEq ?_
      filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds hc), hnear] with x hx hxJ
      refine halfTurn_eq_window ?_
      rcases le_or_gt (cos x) (21 / 25) with hl | hl
      · rw [halfX]; linarith [ovalRadius_mul_cos_le hl]
      · have hs : 531 / 1000 ≤ |sin x| := by
          rw [← abs_of_nonneg (show (0 : ℝ) ≤ 531 / 1000 by norm_num)]
          exact sq_le_sq.1 (by nlinarith [Real.sin_sq_add_cos_sq x])
        rw [halfX_eq_leg (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
        linarith
    · have hy : |halfY φ| = 8 / 5 := abs_halfY_eq hφ (by linarith)
      refine ((contDiffAt_const (c := lineAngle a.1 (fw a.1) c a.2)).add
        ((contDiffAt_bandAngle (x := halfX φ) (h.abs_twist_lt a) (h.rate_ne_zero a)
          (y := halfY φ) (by rw [hy]; norm_num) (bandSpeed_mul_halfY_lt h hφ a)).comp φ
          (f := fun x => (halfX x, halfY x)) (hX.prodMk hY))).div_const (2 * π)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_cos.continuousAt.eventually
        (lt_mem_nhds (show 21 / 25 < cos φ by linarith))] with x hx
      rw [halfTurn, if_neg (not_le.2 hx)]
      rfl
  · rcases lt_or_ge (halfX φ) (2555 / 1000) with hx | hx
    · have hA : ContDiffAt ℝ ∞ axialA φ := (hR.div_const _).mul
        ((contDiffAt_const.mul contDiff_cos.contDiffAt).add (contDiff_sin.contDiffAt.div_const _))
      have hS : ContDiffAt ℝ ∞ (fun x => alongShift a.2 k (halfX x) (halfY x)) φ :=
        ((contDiff_step.contDiffAt.comp φ hX).mul (contDiffAt_const.mul
          (contDiffAt_const.sub (hY.div_const _)))).add
          ((contDiff_step.contDiffAt.comp φ hX).mul ((contDiffAt_const.add
            ((contDiffAt_const.mul (hX.sub contDiffAt_const)).div_const _)).sub
              (contDiffAt_const.mul ((hX.div_const _).add contDiffAt_const))))
      have hW : ContDiffAt ℝ ∞ (fun x => ![1, 2, 2] a.2 * (halfAlong k a.2 x - 7 / 3)) φ :=
        contDiffAt_const.mul (((contDiffAt_const.mul hA).add hS).sub contDiffAt_const)
      refine hW.congr_of_eventuallyEq ?_
      filter_upwards [hX.continuousAt.eventually (gt_mem_nhds hx)] with x hx
      exact halfRadial_eq_window hx.le
    · have hc := lt_cos_of_lt_halfX (φ := φ) (by linarith)
      have hne := (bandPlane_eq_norm_mul_exp (x := halfX φ) (h.abs_twist_lt a) (h.rate_ne_zero a)
        (y := halfY φ) (by rw [abs_halfY_eq hφ (by linarith)]; norm_num)
        (bandSpeed_mul_halfY_lt h hφ a)).2
      refine (((contDiffAt_norm ℝ hne).comp φ
        ((contDiff_bandPlane (h.abs_twist_lt a) _).contDiffAt.comp φ
          (f := fun x => (halfX x, halfY x)) (hX.prodMk hY))).log
          (norm_ne_zero_iff.2 hne)).neg.congr_of_eventuallyEq ?_
      filter_upwards [hX.continuousAt.eventually
        (lt_mem_nhds (show 51 / 20 < halfX φ by linarith))] with x hx
      exact halfRadial_eq_band hx.le

/-- The turn of the band at a half, off that of its line, in the sense of the band. -/
theorem band_offset_bounds (hφ : φ ∈ Ioo 0 (2 * π)) (hc : 21 / 25 < cos φ) (a : Fin d × Fin 3) :
    (φ < π → c * (k * (8 / 5 / breadth)) / (5 * d) ≤ dirSign (fw a.1) * lineSign a.2 *
        (halfTurn fw k c β a φ - slotClock d a.1 (fw a.1) c (slotTime a.2))) ∧
      (π ≤ φ → dirSign (fw a.1) * lineSign a.2 *
          (halfTurn fw k c β a φ - slotClock d a.1 (fw a.1) c (slotTime a.2)) ≤
        -(c * (k * (8 / 5 / breadth)) / (5 * d))) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
  have hb := breadth_pos
  have hy := abs_halfY_eq hφ (show 4 / 5 ≤ cos φ by linarith)
  have hmono := monotone_mul_bandAngle (h.abs_twist_lt a) (h.rate_ne_zero a) (y := halfY φ)
    (by rw [hy]; norm_num) (bandSpeed_mul_halfY_lt h hφ a)
  have hsq : bandRate d (fw a.1) k c a.2 * halfY φ * (bandRate d (fw a.1) k c a.2 * halfY φ) ≤
      bandRate d (fw a.1) k c a.2 * halfY φ *
        bandAngle (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ) := by
    have := hmono (min_le_left (halfX φ) (639 / 250))
    simp only [bandAngle_start (min_le_right (halfX φ) (639 / 250 : ℝ))] at this
    exact this
  have hq : c * (k * (8 / 5 / breadth)) / (5 * d) =
      2 * π * c * k / (5 * breadth * d) * (8 / 5) / (2 * π) := by
    field_simp
  rw [halfTurn_eq_band hc, add_sub_cancel_left, hq]
  rw [bandRate_eq] at hsq ⊢
  have hC := h.rate_pos a
  generalize 2 * π * c * k / (5 * breadth * d) = C at hsq hC ⊢
  rw [halfY_eq_leg hφ (by linarith)] at hsq ⊢
  have hs : dirSign (fw a.1) * lineSign a.2 * (dirSign (fw a.1) * lineSign a.2) = 1 := by
    rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> norm_num [e]
  generalize dirSign (fw a.1) * lineSign a.2 = σ at hsq hs ⊢
  constructor <;> intro hp
  · rw [if_pos hp] at hsq ⊢
    generalize bandAngle (β a) (C * σ) (halfX φ) (8 / 5) = A at hsq ⊢
    rw [← mul_div_assoc σ]
    refine div_le_div_of_nonneg_right (le_of_mul_le_mul_left ?_
      (show (0 : ℝ) < C * (8 / 5) by positivity)) (by positivity)
    calc C * (8 / 5) * (C * (8 / 5)) = C * σ * (8 / 5) * (C * σ * (8 / 5)) := by
          linear_combination (-(C * (8 / 5)) ^ 2) * hs
      _ ≤ C * σ * (8 / 5) * A := hsq
      _ = C * (8 / 5) * (σ * A) := by ring
  · rw [if_neg (not_lt.2 hp)] at hsq ⊢
    generalize bandAngle (β a) (C * σ) (halfX φ) (-(8 / 5)) = A at hsq ⊢
    rw [← mul_div_assoc σ, ← neg_div]
    refine div_le_div_of_nonneg_right (le_of_mul_le_mul_left ?_
      (show (0 : ℝ) < C * (8 / 5) by positivity)) (by positivity)
    have : C * σ * (8 / 5) * (C * σ * (8 / 5)) = C * (8 / 5) * (C * (8 / 5)) := by
      linear_combination (C * (8 / 5)) ^ 2 * hs
    linarith

omit h in
/-- In the window the signed turn from the slot's clock is the scaled coordinate across. -/
theorem mul_axial_div_eq (hx : halfX φ ≤ 639 / 250) :
    dirSign (fw a.1) * lineSign a.2 *
        (halfTurn fw k c β a φ - slotClock d a.1 (fw a.1) c (slotTime a.2)) =
      c * (k * axialB φ) / (5 * d) := by
  rw [halfTurn_eq_window hx, add_sub_cancel_left]
  rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> rw [e] <;> ring

omit h in
/-- Where the cosine is at most `21 / 25` the abscissa is at most `639 / 250`. -/
theorem halfX_le_of_cos_le (hc : cos φ ≤ 21 / 25) : halfX φ ≤ 639 / 250 := by
  rw [halfX]; linarith [ovalRadius_mul_cos_le hc]

/-- **The turn is monotone along a half.** -/
theorem antitoneOn_halfTurn (a : Fin d × Fin 3) :
    AntitoneOn (fun φ => dirSign (fw a.1) * lineSign a.2 *
      (halfTurn fw k c β a φ - slotClock d a.1 (fw a.1) c (slotTime a.2))) (Ioo 0 (2 * π)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
  have hb := breadth_pos
  have hck : 0 ≤ c * k := (mul_pos h.speed_pos h.scale_pos).le
  have hmid : ∀ x ∈ Ioo 0 (2 * π), cos x ≤ 21 / 25 →
      |dirSign (fw a.1) * lineSign a.2 *
          (halfTurn fw k c β a x - slotClock d a.1 (fw a.1) c (slotTime a.2))| ≤
        c * (k * (8 / 5 / breadth)) / (5 * d) := fun x hx hc => by
    rw [mul_axial_div_eq (halfX_le_of_cos_le hc), axialB_eq, ← mul_assoc, ← mul_assoc,
      abs_div, abs_mul, abs_div, abs_of_pos hb, abs_of_nonneg hck, 
      abs_of_pos (mul_pos (by norm_num) hd)]
    have := abs_halfY_le hx
    gcongr
  intro φ hφ ψ hψ hle
  simp only
  rcases le_or_gt (cos φ) (21 / 25) with hc | hc <;>
    rcases le_or_gt (cos ψ) (21 / 25) with hc' | hc'
  · rw [mul_axial_div_eq (halfX_le_of_cos_le hc), mul_axial_div_eq (halfX_le_of_cos_le hc')]
    have := Clasper.GraphLink.antitoneOn_axialB hφ hψ hle
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  · refine le_trans ((band_offset_bounds h hψ hc' a).2 ?_) (abs_le.1 (hmid φ hφ hc)).1
    by_contra hp
    rw [not_le] at hp
    linarith [cos_le_cos_of_nonneg_of_le_pi hφ.1.le hp.le hle]
  · refine le_trans (abs_le.1 (hmid ψ hψ hc')).2 ((band_offset_bounds h hφ hc a).1 ?_)
    by_contra hp
    rw [not_lt] at hp
    have := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2 * π - ψ by linarith [hψ.2])
      (show 2 * π - φ ≤ π by linarith) (by linarith)
    rw [cos_two_pi_sub, cos_two_pi_sub] at this
    linarith
  · obtain ⟨u1, u2⟩ := band_offset_bounds h hφ hc a
    obtain ⟨v1, v2⟩ := band_offset_bounds h hψ hc' a
    rcases lt_or_ge φ π with hp | hp <;> rcases lt_or_ge ψ π with hp' | hp'
    rotate_left
    · have : 0 ≤ c * (k * (8 / 5 / breadth)) / (5 * d) :=
        div_nonneg (mul_nonneg h.speed_pos.le (mul_nonneg h.scale_pos.le (by positivity)))
          (by positivity)
      linarith [u1 hp, v2 hp']
    · linarith
    all_goals
      have hy : halfY ψ = halfY φ := by
        rw [halfY_eq_leg hψ (by linarith), halfY_eq_leg hφ (by linarith)]
        split_ifs <;> first | rfl | linarith
      have hmono := monotone_mul_bandAngle (h.abs_twist_lt a) (h.rate_ne_zero a) (y := halfY φ)
        (by rw [abs_halfY_eq hφ (by linarith)]; norm_num) (bandSpeed_mul_halfY_lt h hφ a)
      rw [halfTurn_eq_band hc, halfTurn_eq_band hc', hy, add_sub_cancel_left, add_sub_cancel_left,
        ← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [bandRate_eq] at hmono ⊢
      have hC := h.rate_pos a
      generalize 2 * π * c * k / (5 * breadth * d) = C at hmono hC ⊢
      generalize dirSign (fw a.1) * lineSign a.2 = σ at hmono ⊢
    · have hy' : halfY φ = -(8 / 5) := by rw [halfY_eq_leg hφ (by linarith), if_neg (not_lt.2 hp)]
      have hcc : cos φ ≤ cos ψ := by
        rw [← cos_two_pi_sub φ, ← cos_two_pi_sub ψ]
        exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith) (by linarith)
      have := hmono (halfX_le_halfX (by linarith) hcc (Clasper.GraphLink.cos_lt_one_of_mem hψ))
      simp only [hy'] at this ⊢
      nlinarith
    · have hy' : halfY φ = 8 / 5 := by rw [halfY_eq_leg hφ (by linarith), if_pos hp]
      have := hmono (halfX_le_halfX (by linarith)
        (cos_le_cos_of_nonneg_of_le_pi hφ.1.le hp'.le hle)
        (Clasper.GraphLink.cos_lt_one_of_mem hφ))
      simp only [hy'] at this ⊢
      nlinarith

/-! ### The point -/

omit h in
/-- **Short of the line the point is in the coordinate plane of the slot.** -/
theorem halfCurve_eq_window (Λ : SlotLayout d N) (η : ℝ) (hφ : φ ∈ Ioo 0 (2 * π))
    (hx : halfX φ ≤ 51 / 20) :
    halfCurve Λ fw k c β (fun u a φ => stageCurve η (!fw a.1) u a.2 φ) 3 a φ =
      frameSpace (Λ.pos a.1) d a.1 (fw a.1) c
        (slotPoint a.2 (halfAlong k a.2 φ) (k * axialB φ) 0) := by
  rw [halfCurve, nodeMap, nodeSpace_eq_slotPart, slotPart, nodePoint_stageCurve_three η _ k a.2 hφ]
  · rfl
  intro i
  rcases eq_or_ne i a.2 with rfl | hi
  · rw [slotX_stageCurve, nodeRadius_three]; exact hx.trans (by norm_num)
  · linarith [slotX_stageCurve_le_of_ne η (!fw a.1) 3 hi
      (Clasper.GraphLink.cos_lt_one_of_mem hφ)]

/-- **From the line on the point is in the disc of its strand.** -/
theorem halfCurve_eq_band (η : ℝ) (hφ : φ ∈ Ioo 0 (2 * π)) (hx : 51 / 20 ≤ halfX φ)
    (a : Fin d × Fin 3) :
    halfCurve Λ fw k c β (fun u a φ => stageCurve η (!fw a.1) u a.2 φ) 3 a φ =
      sweep (halfTurn fw k c β a φ)
        (halfRadial fw k c β a φ, -((Λ.pos a.1 (lineOfRank a.2) : ℕ) + 1 : ℝ)) := by
  have hc := lt_cos_of_lt_halfX (φ := φ) (by linarith)
  have h0 : (stageCurve η (!fw a.1) 3 a.2 φ).1 = 0 := by
    rw [stageCurve_fst,
      stageHeight_eq_zero η (by rw [nodeRadius_three]; exact le_trans (by norm_num) hx), mul_zero]
  have hX : slotX a.2 (stageCurve η (!fw a.1) 3 a.2 φ).2 = halfX φ := by
    rw [slotX_stageCurve, nodeRadius_three]; rfl
  have hY : slotY a.2 (stageCurve η (!fw a.1) 3 a.2 φ).2 = halfY φ := by
    rw [slotY_stageCurve, nodeRadius_three]; rfl
  obtain ⟨hz, hne⟩ := bandPlane_eq_norm_mul_exp (x := halfX φ) (h.abs_twist_lt a) (h.rate_ne_zero a)
    (y := halfY φ) (by rw [abs_halfY_eq hφ (by linarith)]; norm_num)
    (bandSpeed_mul_halfY_lt h hφ a)
  rw [halfCurve, nodeMap, nodeSpace_surface (j := a.2) _ _ _ _ h.scale_pos h.scale_le _ h0
    (by rw [hX]; exact hx) (by rw [hY]; linarith [abs_halfY_le hφ]), bandPart, hX, hY, h0,
    halfTurn_eq_band hc, halfRadial_eq_band hx, sweep]
  simp only [Prod.mk.eta, neg_neg, Real.exp_log (norm_pos_iff.2 hne)]
  have hang : 2 * π * (slotClock d a.1 (fw a.1) c (slotTime a.2) +
      bandAngle (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ) / (2 * π)) =
      lineAngle a.1 (fw a.1) c a.2 +
        bandAngle (β a) (bandRate d (fw a.1) k c a.2) (halfX φ) (halfY φ) := by
    rw [lineAngle]; field_simp
  rw [hz, mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hang]
  simp [Complex.norm_real, Complex.exp_re, Complex.exp_im]

/-! ### The ends -/

omit h in
/-- A point of a leg with abscissa at least `5 / 2` determines the two coordinates of the half. -/
theorem halfX_halfY_of_leg {φ x y : ℝ} (hx : 5 / 2 ≤ x)
    (e : Clasper.Polar.polarPoint φ (8 / 5 / |sin φ|) 0 = (0, ⟨x, y⟩)) :
    halfX φ = x ∧ halfY φ = y := by
  simp only [Clasper.Polar.polarPoint, Prod.mk.injEq, Complex.ext_iff, true_and, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at e
  have hs : sin φ ≠ 0 := fun e0 => by
    rw [e0] at e; norm_num at e; linarith [e.1]
  have hc : 4 / 5 ≤ cos φ := by
    have hs0 := abs_pos.2 hs
    have h1 : 5 / 2 ≤ 8 / 5 / |sin φ| * cos φ := e.1 ▸ hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0] at h1
    nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (sin φ)]
  rw [halfX, halfY, ovalRadius_eq_leg hc]
  exact e

/-- **The ends of a half are a half turn apart.** -/
theorem halfTurn_ends (a : Fin d × Fin 3) :
    halfTurn fw k c β a (runTurn fw a 0) =
        slotClock d a.1 (fw a.1) c (slotTime a.2) - 1 / 4 - arctan (β a) / π ∧
      halfTurn fw k c β a (runTurn fw a (1 / 2)) =
        slotClock d a.1 (fw a.1) c (slotTime a.2) + 1 / 4 - arctan (β a) / π := by
  have key : ∀ φ ∈ Ioo 0 (2 * π), ∀ y,
      halfX φ = 13 / 5 → halfY φ = y → |y| = 8 / 5 →
      halfTurn fw k c β a φ = slotClock d a.1 (fw a.1) c (slotTime a.2) +
        ((if 0 < bandRate d (fw a.1) k c a.2 * y then π / 2 else -(π / 2)) - 2 * arctan (β a)) /
          (2 * π) := by
    intro φ hφ y hx hy hy'
    rw [halfTurn_eq_band (lt_cos_of_lt_halfX (by linarith)), hx, hy,
      bandAngle_middle (h.abs_twist_lt a) (h.rate_ne_zero a) (by rw [hy']; norm_num)
        (abs_bandSpeed_mul_lt (h.speed_lt a) (by rw [hy']; norm_num))]
  have hC := h.rate_pos a
  have hs : |dirSign (fw a.1) * lineSign a.2| = 1 := by
    rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> norm_num [e]
  obtain ⟨x0, y0⟩ := halfX_halfY_of_leg (by norm_num)
    (leg_runTurn fw a (s := 0) (by norm_num))
  obtain ⟨x1, y1⟩ := halfX_halfY_of_leg (by norm_num)
    (leg_runTurn_half fw a (s := 0) (by norm_num))
  simp only [sub_zero, add_zero] at x0 x1 y1
  constructor
  · rw [key _ (runTurn_mem fw a 0) _ x0 y0 (by rw [abs_neg, abs_mul, hs]; norm_num), if_neg]
    · field_simp
      ring
    rw [bandRate_eq]
    rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> rw [e] <;> linarith
  · rw [key _ (runTurn_mem fw a _) _ x1 y1 (by rw [abs_mul, hs]; norm_num), if_pos]
    · field_simp
      ring
    rw [bandRate_eq]
    rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> rw [e] <;> linarith

/-- **The turn grows along a half in the direction of the band.** -/
theorem monotone_halfTurn_runTurn (a : Fin d × Fin 3) :
    Monotone fun s => halfTurn fw k c β a (runTurn fw a s) := by
  intro s t hst
  have hm := antitoneOn_halfTurn h a
  have he := strictMono_endTurn.monotone hst
  rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;>
    simp only [runTurn, e] at hm ⊢ <;> norm_num at hm ⊢
  · have := hm (show 2 * π - endTurn t ∈ Ioo 0 (2 * π) by
      obtain ⟨p, q⟩ := endTurn_mem t; constructor <;> linarith) (show 2 * π - endTurn s ∈ Ioo 0
      (2 * π) by obtain ⟨p, q⟩ := endTurn_mem s; constructor <;> linarith) (by linarith)
    simp only at this
    linarith
  · have := hm (endTurn_mem s) (endTurn_mem t) he
    simp only at this
    linarith

end Manifold3.GraphLink
