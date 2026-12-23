import Canon.Lemmas.AndersenKashaev.Residue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions

/-!
# The logarithm of the quantum dilogarithm: analyticity and exponential bounds

For a complex parameter `b` with positive real part the exponential of the line integral of the
kernel is holomorphic and non-zero on the strip `|Im z| < Q / 2`, is bounded above and below on
its left half and behaves like `exp (π i z ^ 2)` on its right half.
-/

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The logarithm of the quantum dilogarithm, as the line integral at height `c`. -/
def logPhi (b : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, kernel b z (t + c * Complex.I)

/-- The line integral of the kernel is holomorphic on the strip, with derivative the integral of
the derivative of the kernel. -/
theorem hasDerivAt_logPhi {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) {z₀ : ℂ}
    (hz : |z₀.im| < width b / 2) :
    HasDerivAt (logPhi b c)
      (-Complex.I / 2 * ∫ t : ℝ, Complex.exp (-2 * Complex.I * z₀ * (t + c * Complex.I)) /
        (Complex.sinh (b * (t + c * Complex.I)) * Complex.sinh ((t + c * Complex.I) / b))) z₀ := by
  obtain ⟨K, hK0, hK⟩ := norm_kernel_le hb hc
  set δ : ℝ := (width b - 2 * |z₀.im|) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  set C : ℝ := 2 * (|c| + δ⁻¹) * K * Real.exp (2 * (|z₀.re| + δ) * |c|) with hC
  have hw0 : ∀ t : ℝ, (t : ℂ) + c * Complex.I ≠ 0 := fun t h =>
    hc.1 (by simpa using congrArg Complex.im h)
  have e : (fun t : ℝ => -Complex.I / 2 *
      (Complex.exp (-2 * Complex.I * z₀ * (t + c * Complex.I)) /
        (Complex.sinh (b * (t + c * Complex.I)) * Complex.sinh ((t + c * Complex.I) / b)))) =
      fun t : ℝ => -2 * Complex.I * (t + c * Complex.I) * kernel b z₀ (t + c * Complex.I) := by
    funext t
    simp only [kernel]
    have hw := hw0 t
    generalize (t : ℂ) + c * Complex.I = w at hw ⊢
    generalize Complex.sinh (b * w) = σ
    generalize Complex.sinh (w / b) = τ
    field_simp
    ring
  rw [← integral_const_mul, e]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ0)
    (F' := fun z t =>
      -2 * Complex.I * (t + c * Complex.I) * kernel b z (t + c * Complex.I))
    (bound := fun t => C * Real.exp (-δ * |t|))
    (Eventually.of_forall fun z => (continuous_kernel hb hc z).aestronglyMeasurable)
    (integrable_kernel hb hc hz)
    (Continuous.aestronglyMeasurable ((by fun_prop : Continuous fun t : ℝ =>
      -2 * Complex.I * ((t : ℂ) + c * Complex.I)).mul (continuous_kernel hb hc z₀)))
    (Eventually.of_forall fun t z hzs => ?_)
    ((StateIntegral.integrable_exp_neg_mul_abs hδ0).const_mul C)
    (Eventually.of_forall fun t z _ => ?_)).2
  · have hd : ‖z - z₀‖ < δ := mem_ball_iff_norm.1 hzs
    have hre : |z.re| ≤ |z₀.re| + δ := by
      have := (Complex.abs_re_le_norm (z - z₀)).trans hd.le
      rw [Complex.sub_re] at this
      linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
    have him : |z.im| ≤ |z₀.im| + δ := by
      have := (Complex.abs_im_le_norm (z - z₀)).trans hd.le
      rw [Complex.sub_im] at this
      linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    have hw : ‖(t : ℂ) + c * Complex.I‖ ≤ (|c| + δ⁻¹) * Real.exp (δ * |t|) := by
      have h1 : |t| ≤ δ⁻¹ * Real.exp (δ * |t|) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ0]
        linarith [Real.add_one_le_exp (δ * |t|)]
      have h2 : |c| ≤ |c| * Real.exp (δ * |t|) :=
        le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp (by positivity))
      calc ‖(t : ℂ) + c * Complex.I‖ ≤ |t| + |c| := by
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ _ := by linarith
    have hexp : Real.exp (2 * z.re * c) ≤ Real.exp (2 * (|z₀.re| + δ) * |c|) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_abs_self (z.re * c), abs_mul z.re c, abs_nonneg c]
    have hdec : Real.exp (-(width b - 2 * |z.im|) * |t|) ≤ Real.exp (-(2 * δ) * |t|) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
      linarith
    calc ‖-2 * Complex.I * (t + c * Complex.I) * kernel b z (t + c * Complex.I)‖
        = 2 * ‖(t : ℂ) + c * Complex.I‖ * ‖kernel b z (t + c * Complex.I)‖ := by simp
      _ ≤ 2 * ((|c| + δ⁻¹) * Real.exp (δ * |t|)) * (K * Real.exp (2 * (|z₀.re| + δ) * |c|) *
            Real.exp (-(2 * δ) * |t|)) := by
          gcongr
          exact (hK z t).trans (by gcongr)
      _ = C * Real.exp (-δ * |t|) := by
          have : Real.exp (-δ * |t|) = Real.exp (δ * |t|) * Real.exp (-(2 * δ) * |t|) := by
            rw [← Real.exp_add]; ring_nf
          rw [this, hC]; ring
  · have h : HasDerivAt (fun z : ℂ => -2 * Complex.I * z * (t + c * Complex.I))
        (-2 * Complex.I * (t + c * Complex.I)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 * Complex.I)).mul_const
        ((t : ℂ) + c * Complex.I)
    refine (h.cexp.div_const _).congr_deriv ?_
    simp only [kernel]
    ring

/-- The jump of the logarithm across the origin. -/
theorem logPhi_sub_neg {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) (h0 : 0 < c) {z : ℂ}
    (hz : |z.im| < width b / 2) :
    logPhi b c z - logPhi b (-c) z =
      π * Complex.I * z ^ 2 + π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12 :=
  integral_kernel_sub_neg_height hb hc h0 hz

/-- On the half strip `c Re z ≤ 0` the logarithm is bounded. -/
theorem exists_abs_re_logPhi_le {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c) {Y : ℝ}
    (hY : Y < width b / 2) :
    ∃ C : ℝ, ∀ z : ℂ, z.re * c ≤ 0 → |z.im| ≤ Y → |(logPhi b c z).re| ≤ C := by
  obtain ⟨K, hK0, hK⟩ := norm_kernel_le hb hc
  refine ⟨∫ t : ℝ, K * Real.exp (-(width b - 2 * Y) * |t|), fun z hre him => ?_⟩
  refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
    ((StateIntegral.integrable_exp_neg_mul_abs (by linarith)).const_mul _)
    (Eventually.of_forall fun t => ?_))
  refine (hK z t).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0.le
  refine (mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith))).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)

/-- The real part of the logarithm is within a constant of `-2π max (Re z, 0) Im z`. -/
theorem exists_abs_re_logPhi_add_le {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c)
    (h0 : 0 < c) {Y : ℝ} (hY : Y < width b / 2) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ Y →
      |(logPhi b c z).re + 2 * π * max z.re 0 * z.im| ≤ C := by
  obtain ⟨C₁, h₁⟩ := exists_abs_re_logPhi_le hb hc hY
  obtain ⟨C₂, h₂⟩ := exists_abs_re_logPhi_le hb hc.neg hY
  set k : ℝ := (π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12).re with hk
  refine ⟨max C₁ (C₂ + |k|), fun z him => ?_⟩
  rcases le_total z.re 0 with h | h
  · rw [max_eq_right h]
    simpa using le_max_of_le_left (h₁ z (by nlinarith) him)
  · have hj := congrArg Complex.re (logPhi_sub_neg hb hc h0 (him.trans_lt hY))
    rw [Complex.sub_re, Complex.add_re, ← hk] at hj
    have hq : (π * Complex.I * z ^ 2).re = -(2 * π * z.re * z.im) := by
      simp [pow_two]; ring
    rw [hq] at hj
    rw [max_eq_left h]
    refine le_max_of_le_right ?_
    calc |(logPhi b c z).re + 2 * π * z.re * z.im| = |(logPhi b (-c) z).re + k| := by
          congr 1; linarith
      _ ≤ C₂ + |k| := (abs_add_le _ _).trans (add_le_add (h₂ z (by nlinarith) him) le_rfl)

/-- The exponent of the piecewise exponential bound of the weight function: `-(λ u)` is the
exponential rate, with slope `-α` on the left and `β` on the right. -/
def rate (α β u : ℝ) : ℝ :=
  if u ≤ 0 then -α * u else β * u

end AndersenKashaev
