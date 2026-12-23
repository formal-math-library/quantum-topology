import Canon.Lemmas.AndersenKashaev.Semiclassical
import Canon.Lemmas.StateIntegral.Volume
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The saddle line of the state integral of the figure-eight knot

The exponent of the state integral of the figure-eight knot on the horizontal line through its
saddle point `2πi/3`: its value there is minus the volume over `2π`, its real part is concave on
the left half line, and its second derivative at the saddle is `-√3 / 2π`.
-/

open Filter Topology Complex
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The exponent along the saddle line, as a function of the real part `r`. -/
def saddleExponent (r : ℝ) : ℂ :=
  2 * sinhMoment 0 (r + (2 * π / 3 : ℝ) * I) - π * I / 12 -
    I * ((r : ℂ) + (2 * π / 3 : ℝ) * I) ^ 2 / (4 * π)

/-- The derivative of the exponent along the saddle line. -/
def saddleSlope (r : ℝ) : ℂ :=
  I / π * log (1 + exp (r + (2 * π / 3 : ℝ) * I)) - I * (r + (2 * π / 3 : ℝ) * I) / (2 * π)

/-- The second derivative of the exponent along the saddle line. -/
def saddleCurvature (r : ℝ) : ℂ :=
  I / π * (exp (r + (2 * π / 3 : ℝ) * I) / (1 + exp (r + (2 * π / 3 : ℝ) * I))) - I / (2 * π)

/-- The saddle line lies in the strip `|Im u| < π`. -/
theorem abs_im_saddleLine_lt (r : ℝ) : |((r : ℂ) + (2 * π / 3 : ℝ) * I).im| < π := by
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero]
  rw [abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- The exponent is differentiable along the line. -/
theorem hasDerivAt_saddleExponent (r : ℝ) : HasDerivAt saddleExponent (saddleSlope r) r := by
  have hu := abs_im_saddleLine_lt r
  have h : HasDerivAt (fun u : ℂ => 2 * sinhMoment 0 u - π * I / 12 - I * u ^ 2 / (4 * π))
      (saddleSlope r) (r + (2 * π / 3 : ℝ) * I) := by
    refine ((((hasDerivAt_sinhMoment zero_le_one hu).const_mul 2).sub_const _).sub
      ((((hasDerivAt_id' _).fun_pow 2).const_mul I).div_const _)).congr_deriv ?_
    rw [sinhMoment_one hu, saddleSlope]
    ring
  have h' := h.comp (r : ℂ) ((hasDerivAt_id' (r : ℂ)).add_const ((2 * π / 3 : ℝ) * I))
  rw [mul_one] at h'
  exact h'.comp_ofReal

/-- The slope is differentiable along the line. -/
theorem hasDerivAt_saddleSlope (r : ℝ) : HasDerivAt saddleSlope (saddleCurvature r) r := by
  have hu := abs_im_saddleLine_lt r
  have h : HasDerivAt (fun u : ℂ => I / π * log (1 + exp u) - I * u / (2 * π))
      (saddleCurvature r) (r + (2 * π / 3 : ℝ) * I) := by
    refine (((hasDerivAt_log_one_add_exp hu).const_mul (I / π)).sub
      (((hasDerivAt_id' _).const_mul I).div_const _)).congr_deriv ?_
    rw [saddleCurvature]
    ring
  have h' := h.comp (r : ℂ) ((hasDerivAt_id' (r : ℂ)).add_const ((2 * π / 3 : ℝ) * I))
  rw [mul_one] at h'
  exact h'.comp_ofReal

/-- `exp (2πi/3)` in coordinates. -/
theorem exp_two_pi_div_three_mul_I :
    exp (((2 * π / 3 : ℝ) : ℂ) * I) = ⟨-(1 / 2), √3 / 2⟩ := by
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  · rw [exp_ofReal_mul_I_im, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]

/-- The slope vanishes at the saddle. -/
theorem saddleSlope_zero : saddleSlope 0 = 0 := by
  have h : 1 + exp (((2 * π / 3 : ℝ) : ℂ) * I) = exp (((π / 3 : ℝ) : ℂ) * I) := by
    rw [exp_two_pi_div_three_mul_I]
    apply Complex.ext
    · simp only [add_re, one_re, exp_ofReal_mul_I_re, Real.cos_pi_div_three]
      norm_num
    · simp only [add_im, one_im, exp_ofReal_mul_I_im, Real.sin_pi_div_three]
      norm_num
  rw [saddleSlope, ofReal_zero, zero_add, h, log_exp (by simp; linarith [Real.pi_pos])
    (by simp; linarith [Real.pi_pos])]
  push_cast
  ring

/-- The curvature at the saddle is `-√3 / 2π`. -/
theorem saddleCurvature_zero : saddleCurvature 0 = ((-(√3 / (2 * π)) : ℝ) : ℂ) := by
  rw [saddleCurvature, ofReal_zero, zero_add, exp_two_pi_div_three_mul_I]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : (⟨-(1 / 2), √3 / 2⟩ : ℂ) / (1 + ⟨-(1 / 2), √3 / 2⟩) = ⟨1 / 2, √3 / 2⟩ := by
    have hne : (1 : ℂ) + ⟨-(1 / 2), √3 / 2⟩ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      norm_num at this
    rw [div_eq_iff hne]
    apply Complex.ext
    · simp only [mul_re, add_re, one_re, add_im, one_im]
      linarith
    · simp only [mul_im, add_re, one_re, add_im, one_im]
      ring
  rw [e, show (⟨1 / 2, √3 / 2⟩ : ℂ) = 1 / 2 + (√3 / 2 : ℝ) * I by
    apply Complex.ext <;> simp]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  push_cast
  field_simp
  linear_combination (√3 : ℂ) * I_sq

/-- The exponent at the saddle is real: minus the volume over `2π`. -/
theorem saddleExponent_zero :
    saddleExponent 0 = ((-(Hyperbolic.figureEightVolume 0 / (2 * π)) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have hu : |(((2 * π / 3 : ℝ) : ℂ) * I).im| < π := by
    simpa using abs_im_saddleLine_lt 0
  have e1 : -exp (((2 * π / 3 : ℝ) : ℂ) * I) = exp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [exp_two_pi_div_three_mul_I]
    apply Complex.ext
    · simp only [neg_re, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]
      norm_num
    · simp only [neg_im, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]
  have e2 : exp (((-(π / 3) : ℝ) : ℂ) * I) = exp (((5 * π / 3 : ℝ) : ℂ) * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have hre : (dilog (exp (((-(π / 3) : ℝ) : ℂ) * I))).re = π ^ 2 / 36 := by
    rw [e2, dilog_exp_mul_I_re (by positivity) (by linarith)]
    ring
  have him : (dilog (exp (((-(π / 3) : ℝ) : ℂ) * I))).im =
      -(Hyperbolic.figureEightVolume 0 / 2) := by
    rw [dilog_exp_mul_I_im, neg_div, Hyperbolic.lobachevsky_neg,
      Hyperbolic.figureEightVolume_zero, show π / 3 / 2 = π / 6 by ring,
      Hyperbolic.lobachevsky_pi_div_six]
    ring
  rw [saddleExponent, ofReal_zero, zero_add, sinhMoment_zero hu, e1,
    ← re_add_im (dilog _), hre, him]
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three]
  ring

/-- The real part of the curvature is at most `-1/4π` on `[-1, 0]` and nowhere positive. -/
theorem re_saddleCurvature_le (r : ℝ) :
    (saddleCurvature r).re ≤ 0 ∧ (-1 ≤ r → r ≤ 0 → (saddleCurvature r).re ≤ -(1 / (4 * π))) := by
  set p := Real.exp r with hp
  have hp0 : 0 < p := Real.exp_pos r
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have he : exp ((r : ℂ) + (2 * π / 3 : ℝ) * I) = ⟨-(p / 2), p * √3 / 2⟩ := by
    rw [exp_add, exp_two_pi_div_three_mul_I, ← ofReal_exp, ← hp]
    apply Complex.ext <;> simp <;> ring
  have hden : 0 < 1 - p + p ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hval : (saddleCurvature r).re = -(1 / π) * (p * √3 / 2 / (1 - p + p ^ 2)) := by
    rw [saddleCurvature, he]
    simp only [sub_re, mul_re, div_re, div_im, add_re, add_im, one_re, one_im, normSq_apply,
      I_re, I_im, ofReal_re, ofReal_im, mul_im, re_ofNat, im_ofNat]
    have : (1 + -(p / 2)) * (1 + -(p / 2)) + (0 + p * √3 / 2) * (0 + p * √3 / 2) =
        1 - p + p ^ 2 := by linear_combination p ^ 2 / 4 * h3
    rw [this]
    have hπ := Real.pi_pos
    field_simp
    ring
  rw [hval]
  refine ⟨?_, fun h1 h0 => ?_⟩
  · have : 0 ≤ 1 / π * (p * √3 / 2 / (1 - p + p ^ 2)) := by positivity
    linarith
  · have hp1 : p ≤ 1 := Real.exp_le_one_iff.2 h0
    have hpl : (1 / 3 : ℝ) ≤ p := by
      refine le_trans ?_ (Real.exp_le_exp.2 h1)
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le
    have hs2 : (3 / 2 : ℝ) ≤ √3 := by nlinarith
    have hkey : (1 / 4 : ℝ) ≤ p * √3 / 2 / (1 - p + p ^ 2) := by
      rw [le_div_iff₀ hden]
      nlinarith [mul_le_mul hpl hs2 (by norm_num) hp0.le]
    have := mul_le_mul_of_nonneg_left hkey (one_div_nonneg.2 Real.pi_pos.le)
    rw [show 1 / (4 * π) = 1 / π * (1 / 4) by ring]
    linarith

/-- On the left half line the real part of the exponent decreases at least like
`min (r², |r|) / 8π`. -/
theorem re_saddleExponent_le {r : ℝ} (hr : r ≤ 0) :
    (saddleExponent r).re - (saddleExponent 0).re ≤ -(1 / (8 * π)) * min (r ^ 2) (-r) := by
  set q : ℝ := 1 / (4 * π) with hq
  have hq0 : 0 < q := by positivity
  set g : ℝ → ℝ := fun x => (saddleExponent x).re - (saddleExponent 0).re with hg
  set g' : ℝ → ℝ := fun x => (saddleSlope x).re with hg'
  have d1 : ∀ x, HasDerivAt g (g' x) x := fun x =>
    ((reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_saddleExponent x))).sub_const _
  have d2 : ∀ x, HasDerivAt g' (saddleCurvature x).re x := fun x =>
    reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_saddleSlope x)
  have hanti : Antitone g' := antitone_of_deriv_nonpos (fun x => (d2 x).differentiableAt)
    fun x => by rw [(d2 x).deriv]; exact (re_saddleCurvature_le x).1
  have hnear : ∀ x, -1 ≤ x → x ≤ 0 → q * (-x) ≤ g' x := by
    intro x hx hx0
    have := antitoneOn_of_deriv_nonpos (convex_Icc (-1 : ℝ) 0) (f := fun x => g' x + q * x)
      (fun y _ => (((d2 y).add ((hasDerivAt_id' y).const_mul q))).continuousAt.continuousWithinAt)
      (fun y _ => (((d2 y).add ((hasDerivAt_id' y).const_mul q))).differentiableAt
        |>.differentiableWithinAt) (fun y hy => by
        rw [interior_Icc] at hy
        rw [show deriv (fun x => g' x + q * x) y = _ from
          ((d2 y).add ((hasDerivAt_id' y).const_mul q)).deriv, mul_one]
        linarith [(re_saddleCurvature_le y).2 hy.1.le hy.2.le])
      ⟨hx, hx0⟩ (Set.right_mem_Icc.2 (by norm_num)) hx0
    simp only [mul_zero, add_zero, hg', saddleSlope_zero, zero_re] at this
    simp only [hg']
    linarith
  have hfar : ∀ x, x ≤ -1 → q ≤ g' x := fun x hx => by
    have := hanti hx
    have := hnear (-1) le_rfl (by norm_num)
    linarith
  have hquad : ∀ x, -1 ≤ x → x ≤ 0 → g x ≤ -(q / 2) * x ^ 2 := by
    intro x hx hx0
    have hd : ∀ y, HasDerivAt (fun x => g x + q / 2 * x ^ 2) (g' y + q * y) y := fun y =>
      ((d1 y).add ((hasDerivAt_pow 2 y).const_mul (q / 2))).congr_deriv (by push_cast; ring)
    have := monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) 0)
      (f := fun x => g x + q / 2 * x ^ 2)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hd y).deriv]
        linarith [hnear y hy.1.le hy.2.le])
      ⟨hx, hx0⟩ (Set.right_mem_Icc.2 (by norm_num)) hx0
    have h0 : g 0 + q / 2 * 0 ^ 2 = 0 := by simp [hg]
    linarith
  have e : -(1 / (8 * π)) = -(q / 2) := by rw [hq]; ring
  rw [e]
  rcases le_total (-1) r with h | h
  · refine (hquad r h hr).trans ?_
    have := min_le_left (r ^ 2) (-r)
    nlinarith
  · have hd : ∀ y, HasDerivAt (fun x => g x - q * x) (g' y - q) y := fun y =>
      ((d1 y).sub ((hasDerivAt_id' y).const_mul q)).congr_deriv (by ring)
    have := monotoneOn_of_deriv_nonneg (convex_Iic (-1 : ℝ)) (f := fun x => g x - q * x)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => by
        rw [interior_Iic] at hy
        rw [(hd y).deriv]
        linarith [hfar y hy.le])
      (Set.mem_Iic.2 h) Set.self_mem_Iic h
    have := hquad (-1) le_rfl (by norm_num)
    rw [min_eq_right (by nlinarith)]
    change g r ≤ _
    nlinarith

/-- Second order expansion at the saddle. -/
theorem isLittleO_saddleExponent :
    (fun r : ℝ => saddleExponent r - saddleExponent 0 + (√3 / (4 * π) : ℝ) * (r : ℂ) ^ 2)
      =o[𝓝 0] fun r : ℝ => r ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h := (hasDerivAt_saddleSlope 0).isLittleO
  rw [saddleSlope_zero, saddleCurvature_zero, Asymptotics.isLittleO_iff] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
  set D : ℝ → ℂ := fun x =>
    saddleExponent x - saddleExponent 0 + (√3 / (4 * π) : ℝ) * (x : ℂ) ^ 2 with hD
  have hd : ∀ x : ℝ, HasDerivAt D (saddleSlope x + (√3 / (2 * π) : ℝ) * (x : ℂ)) x := fun x => by
    refine (((hasDerivAt_saddleExponent x).sub_const _).add
      ((((hasDerivAt_id' x).ofReal_comp).fun_pow 2).const_mul _)).congr_deriv ?_
    push_cast
    ring
  have := (convex_closedBall (0 : ℝ) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := D) (C := ε * |r|) (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_)
    (Metric.mem_closedBall_self (abs_nonneg r)) (show r ∈ _ by simp)
  · have h0 : D 0 = 0 := by simp [hD]
    rw [h0, sub_zero, sub_zero] at this
    refine this.trans_eq ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    ring
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have := hball (y := x) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    rw [sub_zero, sub_zero, real_smul, ofReal_neg, mul_neg, sub_neg_eq_add, Real.norm_eq_abs,
      mul_comm (x : ℂ)] at this
    exact this.trans (by gcongr)

end AndersenKashaev
