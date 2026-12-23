/-
The two columns of the ring of an open Hopf link turned back about their axis.
-/
import Canon.Lemmas.CGP.HopfRingStraighten

/-!
# The crossing of the two columns of the ring undone

The second move of an open Hopf link turns the part of the ring at each height about the vertical
line through `(1 / 2, 3 / 4)`, by a height-dependent similarity, so that the ring ends in the
plane `x = 1 / 2` with straight columns; its framing turns rigidly.

## Main results

* `RibbonDiagramB.HopfRing.isMove_turn`: the move.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-- The offset of the upward column from the axis, second coordinate. -/
def offsetY (z : ℝ) : ℝ :=
  swap (256 * z - 250) / 4 - 1 / 8

/-- The offset of the upward column from the axis, first coordinate. -/
def offsetX (z : ℝ) : ℝ :=
  bump (256 * z - 250)

/-- The angle of the half turn of the columns. -/
def turnAngle (z : ℝ) : ℝ :=
  Real.pi * swap (256 * z - 250)

/-- The real part of the similarity that rounds the crossing of the columns. -/
def roundRe (z : ℝ) : ℝ :=
  (-(Real.cos (turnAngle z) / 8) * offsetY z + Real.sin (turnAngle z) / 8 * offsetX z) /
    (offsetY z ^ 2 + offsetX z ^ 2)

/-- Its imaginary part. -/
def roundIm (z : ℝ) : ℝ :=
  (Real.sin (turnAngle z) / 8 * offsetY z + Real.cos (turnAngle z) / 8 * offsetX z) /
    (offsetY z ^ 2 + offsetX z ^ 2)

/-- The first half of the time, in which the crossing is rounded. -/
def roundPhase (t : ℝ) : ℝ :=
  smoothStep 0 (1 / 2) t

/-- The second half of the time, in which the columns turn. -/
def turnPhase (t : ℝ) : ℝ :=
  smoothStep (1 / 2) 1 t

/-- The real part of the similarity at the time `t`: rounding followed by turning. -/
def turnRe (t z : ℝ) : ℝ :=
  Real.cos (turnPhase t * turnAngle z) * (1 - roundPhase t + roundPhase t * roundRe z) -
    Real.sin (turnPhase t * turnAngle z) * (roundPhase t * roundIm z)

/-- Its imaginary part. -/
def turnIm (t z : ℝ) : ℝ :=
  Real.sin (turnPhase t * turnAngle z) * (1 - roundPhase t + roundPhase t * roundRe z) +
    Real.cos (turnPhase t * turnAngle z) * (roundPhase t * roundIm z)

/-- The ring while its columns are turned back. -/
def turnRing (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (turnIm t p.2.2 * (p.2.1 - 3 / 4) + turnRe t p.2.2 * (p.1 - 1 / 2)),
    3 / 4 + (turnRe t p.2.2 * (p.2.1 - 3 / 4) - turnIm t p.2.2 * (p.1 - 1 / 2)), p.2.2)

/-- The framing while the columns are turned back. -/
def turnField (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (turnPhase t * turnAngle p.2.2) * (straightenField 1 p).1 +
      Real.sin (turnPhase t * turnAngle p.2.2) * (straightenField 1 p).2.1,
    Real.cos (turnPhase t * turnAngle p.2.2) * (straightenField 1 p).2.1 -
      Real.sin (turnPhase t * turnAngle p.2.2) * (straightenField 1 p).1, 0)

/-- The upper arc with its two ends exchanged. -/
def mirroredArc (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 7 / 8 - smoothStep (1 / 3) (2 / 3) s / 4, 251 / 256 + arcHeight s / 256)

/-- The points of the plane ring. -/
def IsStadiumPoint : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop :=
  IsRingPoint (fun _ => 1 / 2) (fun _ => 5 / 8) (fun _ => 1 / 2) (fun _ => 7 / 8) mirroredArc

theorem hasDerivAt_mirroredArc (s : ℝ) : HasDerivAt mirroredArc
    (0, -(deriv (smoothStep (1 / 3) (2 / 3)) s / 4), deriv arcHeight s / 256) s :=
  (hasDerivAt_const s _).prodMk
    ((((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt.div_const 4
        |>.const_sub _).prodMk
      (((hasDerivAt_arcHeight s).differentiableAt.hasDerivAt.div_const 256).const_add _))

/-- The columns have crossed or not begun to, or are as far apart as in the crossing. -/
theorem offset_cases (z : ℝ) : swap (256 * z - 250) = 0 ∨ swap (256 * z - 250) = 1 ∨
    offsetX z = 1 / 4 := by
  rcases le_or_gt (256 * z - 250) (4 / 9) with h | h
  · exact Or.inl (swap_eq_zero h)
  rcases le_or_gt (5 / 9) (256 * z - 250) with h' | h'
  · exact Or.inr (Or.inl (swap_eq_one h'))
  · exact Or.inr (Or.inr (bump_eq_max ⟨by linarith, by linarith⟩))

theorem offset_sq_pos (z : ℝ) : 0 < offsetY z ^ 2 + offsetX z ^ 2 := by
  rcases offset_cases z with h | h | h
  · rw [offsetY, h]; positivity
  · rw [offsetY, h]; norm_num; positivity
  · rw [h]; positivity

/-- The similarity that rounds the crossing has positive real part. -/
theorem roundRe_pos (z : ℝ) : 0 < roundRe z := by
  refine div_pos ?_ (offset_sq_pos z)
  obtain ⟨h1, h2⟩ := swap_mem (256 * z - 250)
  have hb := (bump_mem (256 * z - 250)).1
  have hpi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (turnAngle z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le h1) (mul_le_of_le_one_right hpi.le h2)
  rcases offset_cases z with h | h | h
  · simp only [offsetY, offsetX, turnAngle, h, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · simp only [offsetY, offsetX, turnAngle, h, mul_one, Real.cos_pi, Real.sin_pi]
    norm_num
  rw [h]
  have hcos : 0 ≤ -(Real.cos (turnAngle z) / 8) * offsetY z := by
    rcases le_total (swap (256 * z - 250)) (1 / 2) with hs | hs
    · have : 0 ≤ Real.cos (turnAngle z) := Real.cos_nonneg_of_mem_Icc
        ⟨by rw [turnAngle]; nlinarith,
          by rw [turnAngle]; nlinarith⟩
      rw [neg_mul, ← mul_neg]
      exact mul_nonneg (by linarith) (by rw [offsetY]; linarith)
    · have : Real.cos (turnAngle z) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
        (by rw [turnAngle]; nlinarith) (by rw [turnAngle]; nlinarith)
      exact mul_nonneg (by linarith) (by rw [offsetY]; linarith)
  rcases hsin.eq_or_lt with h0 | h0
  · rcases le_total (swap (256 * z - 250)) (1 / 2) with hs | hs
    all_goals
      have hne : Real.cos (turnAngle z) ≠ 0 := fun e => by
        have := Real.sin_sq_add_cos_sq (turnAngle z)
        rw [← h0, e] at this
        norm_num at this
      rcases hcos.eq_or_lt with hc | hc
      · exfalso
        rcases mul_eq_zero.1 hc.symm with e | e
        · exact hne (by linarith)
        · have hs2 : swap (256 * z - 250) = 1 / 2 := by rw [offsetY] at e; linarith
          rw [turnAngle, hs2, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
            Real.sin_pi_div_two] at h0
          norm_num at h0
      · rw [← h0]; linarith
  · linarith

theorem roundPhase_zero : roundPhase 0 = 0 :=
  smoothStep_of_le (by norm_num) le_rfl

theorem turnPhase_zero : turnPhase 0 = 0 :=
  smoothStep_of_le (by norm_num) (by norm_num)

theorem roundPhase_one : roundPhase 1 = 1 :=
  smoothStep_of_ge (by norm_num) (by norm_num)

theorem turnPhase_one : turnPhase 1 = 1 :=
  smoothStep_of_ge (by norm_num) le_rfl

theorem phase_cases (t : ℝ) : turnPhase t = 0 ∨ roundPhase t = 1 := by
  rcases le_total t (1 / 2) with h | h
  · exact Or.inl (smoothStep_of_le (by norm_num) h)
  · exact Or.inr (smoothStep_of_ge (by norm_num) h)

theorem turn_sq_pos (t z : ℝ) : 0 < turnRe t z ^ 2 + turnIm t z ^ 2 := by
  have hr : 0 < 1 - roundPhase t + roundPhase t * roundRe z := by
    obtain ⟨h0, h1⟩ : 0 ≤ roundPhase t ∧ roundPhase t ≤ 1 :=
      ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (roundRe_pos z)]
  have e : turnRe t z ^ 2 + turnIm t z ^ 2 =
      (1 - roundPhase t + roundPhase t * roundRe z) ^ 2 + (roundPhase t * roundIm z) ^ 2 := by
    rw [turnRe, turnIm]
    linear_combination ((1 - roundPhase t + roundPhase t * roundRe z) ^ 2 +
      (roundPhase t * roundIm z) ^ 2) * Real.sin_sq_add_cos_sq (turnPhase t * turnAngle z)
  rw [e]
  positivity

theorem turnRing_injective (t : ℝ) :
    Function.Injective (turnRing t) := by
  intro p q h
  simp only [turnRing, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  rw [← hz] at hx hy
  have hn := turn_sq_pos t p.2.2
  refine Prod.ext ?_ (Prod.ext ?_ hz)
  · refine mul_left_cancel₀ hn.ne' ?_
    linear_combination turnRe t p.2.2 * hx - turnIm t p.2.2 * hy
  · refine mul_left_cancel₀ hn.ne' ?_
    linear_combination turnIm t p.2.2 * hx + turnRe t p.2.2 * hy

theorem turnRing_zero (p : ℝ × ℝ × ℝ) : turnRing 0 p = p := by
  simp [turnRing, turnRe, turnIm, roundPhase_zero, turnPhase_zero]

/-- Below the crossing of the columns nothing is turned. -/
theorem turn_low {z : ℝ} (h : z ≤ (250 + 1 / 9) / 256) (t : ℝ) :
    turnRe t z = 1 ∧ turnIm t z = 0 ∧ turnAngle z = 0 := by
  have hs := swap_eq_zero (u := 256 * z - 250) (by linarith)
  have hb := bump_eq_zero (u := 256 * z - 250) (Or.inl (by linarith))
  have ha : turnAngle z = 0 := by simp [turnAngle, hs]
  have hre : roundRe z = 1 := by
    norm_num [roundRe, offsetY, offsetX, ha, hs, hb]
  have him : roundIm z = 0 := by
    norm_num [roundIm, offsetY, offsetX, ha, hs, hb]
  simp [turnRe, turnIm, ha, hre, him]

/-- Above it the ring is turned rigidly. -/
theorem turn_high {z : ℝ} (h : (250 + 8 / 9) / 256 ≤ z) (t : ℝ) :
    turnRe t z = Real.cos (turnPhase t * Real.pi) ∧ turnIm t z = Real.sin (turnPhase t * Real.pi) ∧
      turnAngle z = Real.pi := by
  have hs := swap_eq_one (u := 256 * z - 250) (by linarith)
  have hb := bump_eq_zero (u := 256 * z - 250) (Or.inr (by linarith))
  have ha : turnAngle z = Real.pi := by simp [turnAngle, hs]
  have hre : roundRe z = 1 := by
    norm_num [roundRe, offsetY, offsetX, ha, hs, hb]
  have him : roundIm z = 0 := by
    norm_num [roundIm, offsetY, offsetX, ha, hs, hb]
  simp [turnRe, turnIm, ha, hre, him]

/-- The similarity carries the offset of the column along the chord to the round offset, turned. -/
theorem turn_offset (t z : ℝ) :
    turnRe t z * offsetY z - turnIm t z * offsetX z =
      Real.cos (turnPhase t * turnAngle z) * ((1 - roundPhase t) * offsetY z - roundPhase t *
        (Real.cos (turnAngle z) / 8)) -
        Real.sin (turnPhase t * turnAngle z) * ((1 - roundPhase t) * offsetX z + roundPhase t *
          (Real.sin (turnAngle z) / 8)) ∧
    turnIm t z * offsetY z + turnRe t z * offsetX z =
      Real.sin (turnPhase t * turnAngle z) * ((1 - roundPhase t) * offsetY z - roundPhase t *
        (Real.cos (turnAngle z) / 8)) +
        Real.cos (turnPhase t * turnAngle z) * ((1 - roundPhase t) * offsetX z + roundPhase t *
          (Real.sin (turnAngle z) / 8)) := by
  have hn := (offset_sq_pos z).ne'
  have h1 : roundRe z * offsetY z - roundIm z * offsetX z = -(Real.cos (turnAngle z) / 8) := by
    rw [roundRe, roundIm]
    field_simp
    ring
  have h2 : roundIm z * offsetY z + roundRe z * offsetX z = Real.sin (turnAngle z) / 8 := by
    rw [roundRe, roundIm]
    field_simp
    ring
  simp only [turnRe, turnIm]
  constructor
  · linear_combination roundPhase t * Real.cos (turnPhase t * turnAngle z) * h1 -
      roundPhase t * Real.sin (turnPhase t * turnAngle z) * h2
  · linear_combination roundPhase t * Real.sin (turnPhase t * turnAngle z) * h1 +
      roundPhase t * Real.cos (turnPhase t * turnAngle z) * h2

/-- A column keeps within `1 / 8` of the axis across and `1 / 4` in front. -/
theorem turn_offset_small (t z : ℝ) :
    |turnRe t z * offsetY z - turnIm t z * offsetX z| ≤ 1 / 8 ∧
      |turnIm t z * offsetY z + turnRe t z * offsetX z| ≤ 1 / 4 := by
  obtain ⟨e1, e2⟩ := turn_offset t z
  rw [e1, e2]
  obtain ⟨r0, r1⟩ : 0 ≤ roundPhase t ∧ roundPhase t ≤ 1 :=
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  obtain ⟨s1, s2⟩ := swap_mem (256 * z - 250)
  obtain ⟨b1, b2⟩ := bump_mem (256 * z - 250)
  have c1 := Real.cos_le_one (turnAngle z)
  have c2 := Real.neg_one_le_cos (turnAngle z)
  have d1 := Real.sin_le_one (turnAngle z)
  have d2 := Real.neg_one_le_sin (turnAngle z)
  rcases phase_cases t with h | h
  · simp only [h, zero_mul, Real.cos_zero, Real.sin_zero, one_mul, sub_zero, zero_add,
      offsetY, offsetX, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · simp only [h, sub_self, zero_mul, zero_sub, zero_add, one_mul]
    have k1 := Real.sin_sq_add_cos_sq (turnPhase t * turnAngle z)
    have k2 := Real.sin_sq_add_cos_sq (turnAngle z)
    constructor <;> refine abs_le_of_sq_le_sq ?_ (by norm_num) <;>
      nlinarith [sq_nonneg (Real.sin (turnPhase t * turnAngle z) * Real.cos (turnAngle z) -
          Real.cos (turnPhase t * turnAngle z) * Real.sin (turnAngle z)),
        sq_nonneg (Real.cos (turnPhase t * turnAngle z) * Real.cos (turnAngle z) +
          Real.sin (turnPhase t * turnAngle z) * Real.sin (turnAngle z))]

theorem turnRing_up (t τ : ℝ) : turnRing t (crossedUpX τ, crossedUpY τ, τ) =
    (1 / 2 + (turnIm t τ * offsetY τ + turnRe t τ * offsetX τ),
      3 / 4 + (turnRe t τ * offsetY τ - turnIm t τ * offsetX τ), τ) := by
  simp only [turnRing, crossedUpX, crossedUpY, offsetX, offsetY, Prod.mk.injEq, and_true]
  constructor <;> ring

theorem turnRing_down (t τ : ℝ) : turnRing t (downX τ, crossedDownY τ, τ) =
    (1 / 2 - (turnIm t τ * offsetY τ + turnRe t τ * offsetX τ),
      3 / 4 - (turnRe t τ * offsetY τ - turnIm t τ * offsetX τ), τ) := by
  simp only [turnRing, downX, crossedDownY, offsetX, offsetY, Prod.mk.injEq, and_true]
  constructor <;> ring

theorem turnRing_low (t : ℝ) {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 3 / 4) : turnRing t p = p := by
  obtain ⟨h1, h2, -⟩ := turn_low (z := p.2.2) (by linarith) t
  simp [turnRing, h1, h2]

theorem turnRing_highArc (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : turnRing t (highArc s) =
    (1 / 2 + Real.sin (turnPhase t * Real.pi) * (smoothStep (1 / 3) (2 / 3) s / 4 - 1 / 8),
      3 / 4 + Real.cos (turnPhase t * Real.pi) * (smoothStep (1 / 3) (2 / 3) s / 4 - 1 / 8),
      251 / 256 + arcHeight s / 256) := by
  obtain ⟨h1, h2, -⟩ := turn_high (z := (highArc s).2.2)
    (by linarith [(highArc_box hs).2.2.1]) t
  simp only [turnRing, h1, h2]
  simp only [highArc, Prod.mk.injEq, and_true]
  constructor <;> ring

theorem turn_offset_one (z : ℝ) :
    turnRe 1 z * offsetY z - turnIm 1 z * offsetX z = -(1 / 8) ∧
      turnIm 1 z * offsetY z + turnRe 1 z * offsetX z = 0 := by
  obtain ⟨e1, e2⟩ := turn_offset 1 z
  rw [e1, e2]
  simp only [turnPhase_one, roundPhase_one, one_mul, sub_self, zero_mul, zero_sub, zero_add]
  have := Real.sin_sq_add_cos_sq (turnAngle z)
  constructor
  · linear_combination (-(1 / 8 : ℝ)) * this
  · ring

theorem contDiff_offsetY : ContDiff ℝ ∞ offsetY :=
  ((contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _).sub
    contDiff_const

theorem contDiff_offsetX : ContDiff ℝ ∞ offsetX :=
  contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_const.mul (contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_turnRing : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => turnRing z.1 z.2 := by
  have hc := Real.contDiff_cos.comp contDiff_turnAngle (n := ∞)
  have hs := Real.contDiff_sin.comp contDiff_turnAngle (n := ∞)
  simp only [Function.comp_def] at hc hs
  have hY := contDiff_offsetY
  have hX := contDiff_offsetX
  have ha := contDiff_turnAngle
  have hre : ContDiff ℝ ∞ roundRe :=
    ContDiff.div (by fun_prop) (by fun_prop) fun z => (offset_sq_pos z).ne'
  have him : ContDiff ℝ ∞ roundIm :=
    ContDiff.div (by fun_prop) (by fun_prop) fun z => (offset_sq_pos z).ne'
  have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 := by fun_prop
  have h1 := hre.comp hz
  have h2 := him.comp hz
  have h3 := ha.comp hz
  simp only [Function.comp_def] at h1 h2 h3
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Real.cos (turnPhase z.1 * turnAngle z.2.2.2) :=
    Real.contDiff_cos.comp (((contDiff_smoothStep _ _).comp contDiff_fst).mul h3)
  have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Real.sin (turnPhase z.1 * turnAngle z.2.2.2) :=
    Real.contDiff_sin.comp (((contDiff_smoothStep _ _).comp contDiff_fst).mul h3)
  have h6 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => roundPhase z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  unfold turnRing turnRe turnIm
  fun_prop

theorem contDiff_turnField : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => turnField z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => straightenField 1 z.2 :=
    ContDiff.comp (g := fun z : ℝ × ℝ × ℝ × ℝ => straightenField z.1 z.2)
      (f := fun z : ℝ × ℝ × ℝ × ℝ => ((1 : ℝ), z.2)) contDiff_straightenField
      (contDiff_const.prodMk contDiff_snd)
  have h3 := contDiff_turnAngle.comp
    (show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 by fun_prop)
  simp only [Function.comp_def] at h3
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Real.cos (turnPhase z.1 * turnAngle z.2.2.2) :=
    Real.contDiff_cos.comp (((contDiff_smoothStep _ _).comp contDiff_fst).mul h3)
  have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Real.sin (turnPhase z.1 * turnAngle z.2.2.2) :=
    Real.contDiff_sin.comp (((contDiff_smoothStep _ _).comp contDiff_fst).mul h3)
  exact ((h4.mul h1.fst).add (h5.mul h1.snd.fst)).prodMk
    (((h4.mul h1.snd.fst).sub (h5.mul h1.fst)).prodMk contDiff_const)

/-- Between the twist and the crossing of the columns the first framing is `(1, 0, 0)`. -/
theorem straightenField_eq {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ≤ (124 + 4 / 9) / 128 ∨ (124 + 5 / 9) / 128 ≤ p.2.2) (t : ℝ) :
    straightenField t p = (1, 0, 0) := by
  rcases h with h | h
  · simp [straightenField, swap_eq_zero (by linarith : 128 * p.2.2 - 124 ≤ 4 / 9)]
  · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * p.2.2 - 124)]

theorem straightenField_turnRing {t : ℝ} (p : ℝ × ℝ × ℝ) :
    straightenField 1 (turnRing t p) = straightenField 1 p := by
  rcases le_or_gt p.2.2 ((124 + 4 / 9) / 128) with h | h
  · rw [straightenField_eq (Or.inl h), straightenField_eq (p := turnRing t p) (Or.inl h)]
  rcases le_or_gt ((124 + 5 / 9) / 128) p.2.2 with h' | h'
  · rw [straightenField_eq (Or.inr h'), straightenField_eq (p := turnRing t p) (Or.inr h')]
  obtain ⟨h1, h2, -⟩ := turn_low (z := p.2.2) (by linarith) t
  simp [turnRing, h1, h2]

/-- A crossed point is framed by a horizontal vector that is not zero. -/
theorem straightenField_ne_zero {p v : ℝ × ℝ × ℝ} (h : IsCrossedPoint p v) :
    (straightenField 1 p).1 ≠ 0 ∨ (straightenField 1 p).2.1 ≠ 0 := by
  rcases le_or_gt p.2.2 ((124 + 4 / 9) / 128) with h1 | h1
  · rw [straightenField_eq (Or.inl h1)]
    simp
  rcases le_or_gt ((124 + 5 / 9) / 128) p.2.2 with h2 | h2
  · rw [straightenField_eq (Or.inr h2)]
    simp
  rcases h with ⟨τ, -, a, -, rfl, -⟩ | ⟨τ, -, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
    ⟨s, hs, a, -, rfl, -⟩
  · have hy : crossedUpY τ = 5 / 8 := by
      simp only [crossedUpY, swap_eq_zero (u := 256 * τ - 250) (by linarith)]
      norm_num
    simp only [straightenField, hy, smoothStep_of_le (a := (11 / 16 : ℝ)) (b := 13 / 16)
      (t := 5 / 8) (by norm_num) (by norm_num)]
    by_contra hne
    simp only [not_or, not_not, sub_zero, add_zero, one_mul, sub_self, zero_div, zero_add,
      mul_one] at hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * swap (128 * τ - 124))
    rw [hne.1, hne.2] at this
    norm_num at this
  · have hy : crossedDownY τ = 7 / 8 := by
      simp only [crossedDownY, swap_eq_zero (u := 256 * τ - 250) (by linarith)]
      norm_num
    left
    simp [straightenField, hy, smoothStep_of_ge (a := (11 / 16 : ℝ)) (b := 13 / 16)
      (t := 7 / 8) (by norm_num) (by norm_num)]
  · linarith [(lowArc_box hs).2.2.2]
  · linarith [(highArc_box hs).2.2.1]

theorem straightenStrand_one (ε τ : ℝ) :
    straightenStrand ε 1 τ = (1 / 2 + ε * pierce τ, piercedY τ) := by
  simp [straightenStrand]

/-- Where the columns cross, the strand stands at `y = 1 / 4`. -/
theorem piercedY_top {τ : ℝ} (h : τ ∈ Icc (250 / 256 : ℝ) (63 / 64 + 1 / 192)) :
    piercedY τ = 1 / 4 := by
  obtain ⟨h1, h2, -, -⟩ := profiles_high (t := τ) (by linarith [h.1])
  rw [piercedY, relOffset, h1, h2, outerSlide_top ⟨by linarith [h.1], h.2⟩]
  norm_num

/-- **The crossing of the two columns undone.** -/
theorem isMove_turn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsMove (fun _ => straightenStrand ε 1) turnRing turnField
      (Framed IsCrossedPoint (straightenField 1)) (Framed IsStadiumPoint (turnField 1)) where
  contDiff_strand :=
    ContDiff.comp (g := fun z : ℝ × ℝ => straightenStrand ε z.1 z.2)
      (f := fun z : ℝ × ℝ => ((1 : ℝ), z.2)) (isMove_straighten hε).contDiff_strand
      (contDiff_const.prodMk contDiff_snd)
  contDiff_ring := contDiff_turnRing
  contDiff_field := contDiff_turnField
  strand_rest _ τ hτ := (isMove_straighten hε).strand_rest 1 τ hτ
  strand_mem _ _ τ := straightenStrand_mem ε hε (by simp) τ
  ring_zero := turnRing_zero
  field_zero p v n h := by
    obtain ⟨-, b, hb, e, hn⟩ := h
    refine ⟨b, hb, e, ?_⟩
    have h0 : turnField 0 p = straightenField 1 p := by
      simp [turnField, straightenField, turnPhase_zero]
    rw [hn, h0]
  ring_mem t ht p v n h := by
    rcases h.1 with ⟨τ, hτ, a, -, rfl, -⟩ | ⟨τ, hτ, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
      ⟨s, hs, a, -, rfl, -⟩
    · obtain ⟨hu, hw⟩ := turn_offset_small t τ
      rw [abs_le] at hu hw
      rw [turnRing_up]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [hτ.1, hτ.2]
    · obtain ⟨hu, hw⟩ := turn_offset_small t τ
      rw [abs_le] at hu hw
      rw [turnRing_down]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [hτ.1, hτ.2]
    · obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := lowArc_box hs
      rw [turnRing_low _ e5]
      exact ⟨⟨⟨by rw [e1]; norm_num, by rw [e1]; norm_num⟩, by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · rw [turnRing_highArc _ hs]
      have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
      have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
      have h3 := arcHeight_nonneg hs
      have h4 := arcHeight_le_half s
      have h5 := Real.sin_le_one (turnPhase t * Real.pi)
      have h6 := Real.neg_one_le_sin (turnPhase t * Real.pi)
      have h7 := Real.cos_le_one (turnPhase t * Real.pi)
      have h8 := Real.neg_one_le_cos (turnPhase t * Real.pi)
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  ring_injective t ht p v n p' v' n' _ _ e := turnRing_injective t e
  ring_off_strand t ht p v n h := by
    rw [straightenStrand_one]
    intro hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hx, hy⟩ := hc
    rcases h.1 with ⟨τ, hτ, a, -, rfl, -⟩ | ⟨τ, hτ, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
      ⟨s, hs, a, -, rfl, -⟩
    · rw [turnRing_up] at hx hy
      rcases le_or_gt τ ((250 + 1 / 9) / 256) with hl | hl
      · obtain ⟨h1, h2, -⟩ := turn_low hl t
        have hs0 := swap_eq_zero (u := 256 * τ - 250) (by linarith)
        have hb0 := bump_eq_zero (u := 256 * τ - 250) (Or.inl (by linarith))
        simp only [h1, h2, offsetX, offsetY, hs0, hb0, piercedY] at hx hy
        have hi := (innerSlide_mem τ).2
        have hprod : relOffset τ * (1 - innerSlide τ / 2) = 0 := by linarith
        have hf := (mul_eq_zero.1 hprod).resolve_right (by linarith)
        have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        have hp : pierce τ = 0 := mul_left_cancel₀ hεne (by linarith)
        rcases link_cases hf with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith
      · obtain ⟨hu, -⟩ := turn_offset_small t τ
        rw [abs_le] at hu
        rw [piercedY_top ⟨by linarith, by linarith [hτ.2]⟩] at hy
        linarith
    · rw [turnRing_down] at hx hy
      rcases le_or_gt τ ((250 + 1 / 9) / 256) with hl | hl
      · obtain ⟨h1, h2, -⟩ := turn_low hl t
        have hs0 := swap_eq_zero (u := 256 * τ - 250) (by linarith)
        simp only [h1, h2, offsetY, hs0, piercedY] at hy
        obtain ⟨hi0, hi1⟩ := innerSlide_mem τ
        obtain ⟨ho0, ho1⟩ := outerSlide_mem τ
        rcases exchange_cases τ with he | ⟨-, -, hi, ho, -, -⟩
        · have : relOffset τ ≤ 0 := by rw [relOffset, he]; linarith
          nlinarith
        · simp only [relOffset, hi, ho] at hy
          linarith [(exchange_mem τ).2]
      · obtain ⟨hu, -⟩ := turn_offset_small t τ
        rw [abs_le] at hu
        rw [piercedY_top ⟨by linarith, by linarith [hτ.2]⟩] at hy
        linarith
    · obtain ⟨-, ⟨e2, -⟩, -, e5⟩ := lowArc_box hs
      rw [turnRing_low _ e5] at hy
      obtain ⟨h1, h2, -⟩ := profiles_low e5
      simp only [piercedY, relOffset, h1, h2] at hy
      linarith [(outerSlide_mem (lowArc s).2.2).1]
    · obtain ⟨-, -, e4, e5⟩ := highArc_box hs
      rw [turnRing_highArc _ hs] at hy
      simp only [highArc] at e4 e5
      rw [piercedY_top ⟨by linarith, by linarith⟩] at hy
      have h1 := smoothStep_nonneg (1 / 3) (2 / 3) s
      have h2 := smoothStep_le_one (1 / 3) (2 / 3) s
      have h7 := Real.cos_le_one (turnPhase t * Real.pi)
      have h8 := Real.neg_one_le_cos (turnPhase t * Real.pi)
      simp only at hy
      nlinarith
  independent t ht p v n h := by
    have hg : Differentiable ℝ (turnRing t) :=
      (contDiff_turnRing.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hz : ∀ q w : ℝ × ℝ × ℝ, (fderiv ℝ (turnRing t) q w).2.2 = w.2.2 := by
      intro q w
      have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q (hg q).hasFDerivAt
      have he : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :
          ℝ × ℝ × ℝ → ℝ) ∘ turnRing t = fun q => q.2.2 := rfl
      rw [he] at hd
      have := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L w) (hd.unique (hasFDerivAt_snd.snd))
      simpa using this
    have hne := straightenField_ne_zero h.1
    have hrot : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
        Real.cos (turnPhase t * turnAngle p.2.2) * x + Real.sin (turnPhase t * turnAngle p.2.2) *
          y ≠ 0 ∨
          Real.cos (turnPhase t * turnAngle p.2.2) * y - Real.sin (turnPhase t * turnAngle p.2.2)
            * x ≠ 0 := by
      intro x y hxy
      by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨c1, c2⟩ := hc
      have key := Real.sin_sq_add_cos_sq (turnPhase t * turnAngle p.2.2)
      rcases hxy with hh | hh
      · refine hh ?_
        linear_combination Real.cos (turnPhase t * turnAngle p.2.2) * c1 -
          Real.sin (turnPhase t * turnAngle p.2.2) * c2 - x * key
      · refine hh ?_
        linear_combination Real.sin (turnPhase t * turnAngle p.2.2) * c1 +
          Real.cos (turnPhase t * turnAngle p.2.2) * c2 - y * key
    rcases h.1 with ⟨τ, -, a, ha, rfl, rfl⟩ | ⟨τ, -, a, ha, rfl, rfl⟩ |
      ⟨s, hs, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩
    · exact independent_horizontal (by rw [hz]; simp [ha.ne']) (hrot _ _ hne)
    · exact independent_horizontal (by rw [hz]; simp [ha.ne']) (hrot _ _ hne)
    · obtain ⟨-, -, -, e5⟩ := lowArc_box hs
      have hf : turnField t (lowArc s) = (1, 0, 0) := by
        simp [turnField, (turn_low (z := (lowArc s).2.2) (by linarith) t).2.2,
          straightenField_flat 1 (p := lowArc s) (Or.inl e5)]
      rw [hf, map_smul, fderiv_of_eqOn zero_lt_one (fun u => (hasDerivAt_lowArc u).differentiableAt)
          (fun u => (hasDerivAt_lowArc u).differentiableAt) hg
          (fun u hu => turnRing_low t (lowArc_box hu).2.2.2) hs]
      refine independent_arc (by simp [(hasDerivAt_lowArc s).deriv]) ?_
      simp only [(hasDerivAt_lowArc s).deriv, Prod.smul_mk, smul_eq_mul, ne_eq, Prod.mk_eq_zero,
        not_and_or]
      rcases deriv_arc_ne_zero s with h | h
      · exact Or.inl (mul_ne_zero (by linarith) (div_ne_zero h (by norm_num)))
      · exact Or.inr (mul_ne_zero (by linarith) (div_ne_zero (neg_ne_zero.2 h) (by norm_num)))
    · obtain ⟨-, -, e4, -⟩ := highArc_box hs
      have hf : turnField t (highArc s) =
          (Real.cos (turnPhase t * Real.pi), -Real.sin (turnPhase t * Real.pi), 0) := by
        simp [turnField, (turn_high (z := (highArc s).2.2) (by linarith) t).2.2,
          straightenField_flat 1 (p := highArc s) (Or.inr e4)]
      set γ : ℝ → ℝ × ℝ × ℝ := fun s =>
        (1 / 2 + Real.sin (turnPhase t * Real.pi) * (smoothStep (1 / 3) (2 / 3) s / 4 - 1 / 8),
          3 / 4 + Real.cos (turnPhase t * Real.pi) * (smoothStep (1 / 3) (2 / 3) s / 4 - 1 / 8),
          251 / 256 + arcHeight s / 256) with hγ
      have hd : ∀ s, HasDerivAt γ
          (Real.sin (turnPhase t * Real.pi) * (deriv (smoothStep (1 / 3) (2 / 3)) s / 4),
            Real.cos (turnPhase t * Real.pi) * (deriv (smoothStep (1 / 3) (2 / 3)) s / 4),
            deriv arcHeight s / 256) s := fun s => by
        have hs' := ((((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp)
          s).hasDerivAt.div_const 4).sub_const (1 / 8))
        exact ((hs'.const_mul _).const_add _).prodMk (((hs'.const_mul _).const_add _).prodMk
          (((hasDerivAt_arcHeight s).differentiableAt.hasDerivAt.div_const 256).const_add _))
      rw [hf, map_smul, fderiv_of_eqOn zero_lt_one
          (fun u => (hasDerivAt_highArc u).differentiableAt)
          (fun u => (hd u).differentiableAt) hg (fun u hu => turnRing_highArc t hu) hs,
        (hd s).deriv, LinearIndependent.pair_iff]
      intro x y e
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero,
        add_zero] at e
      obtain ⟨e1, e2, e3⟩ := e
      have key := Real.sin_sq_add_cos_sq (turnPhase t * Real.pi)
      have hy : y = 0 := by
        linear_combination Real.cos (turnPhase t * Real.pi) * e1 - Real.sin (turnPhase t *
          Real.pi) * e2 - y * key
      refine ⟨?_, hy⟩
      by_contra hx
      rw [hy] at e1 e2
      rcases deriv_arc_ne_zero s with h | h
      · have : x * -a * (deriv (smoothStep (1 / 3) (2 / 3)) s / 4) = 0 := by
          linear_combination Real.sin (turnPhase t * Real.pi) * e1 + Real.cos (turnPhase t *
            Real.pi) * e2 -
            x * -a * (deriv (smoothStep (1 / 3) (2 / 3)) s / 4) * key
        exact mul_ne_zero (mul_ne_zero hx (neg_ne_zero.2 ha.ne'))
          (div_ne_zero h (by norm_num)) this
      · simp [hx, ha.ne', h] at e3
  arrive p v n h := by
    have hg : Differentiable ℝ (turnRing 1) :=
      (contDiff_turnRing.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    refine framed_self (h.1.map hg (contDiff_crossedUpX.differentiable (by simp))
      (contDiff_crossedUpY.differentiable (by simp)) (contDiff_downX.differentiable (by simp))
      (contDiff_crossedDownY.differentiable (by simp)) (differentiable_const _)
      (differentiable_const _) (differentiable_const _) (differentiable_const _)
      (fun u => (hasDerivAt_highArc u).differentiableAt)
      (fun u => (hasDerivAt_mirroredArc u).differentiableAt)
      (fun u => (hasDerivAt_lowArc u).differentiableAt)
      (fun τ _ => ?_) (fun τ _ => ?_) (fun u hu => turnRing_low 1 (lowArc_box hu).2.2.2)
      fun u hu => ?_) ?_
    · obtain ⟨h1, h2⟩ := turn_offset_one τ
      rw [turnRing_up, h1, h2]
      norm_num
    · obtain ⟨h1, h2⟩ := turn_offset_one τ
      rw [turnRing_down, h1, h2]
      norm_num
    · rw [turnRing_highArc _ hu, mirroredArc]
      simp only [turnPhase_one, one_mul, Real.cos_pi, Real.sin_pi, Prod.mk.injEq, and_true]
      constructor <;> ring
    · simp only [turnField, straightenField_turnRing]
      rfl

end RibbonDiagramB.HopfRing

end
