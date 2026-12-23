/-
Bounds of the quantum dilogarithm that are uniform in the parameter.
-/
import Canon.Lemmas.AndersenKashaev.Parameter

/-!
# The quantum dilogarithm near a parameter

Conjugating the parameter and the argument negates the conjugate of the logarithm of the quantum
dilogarithm, and the piecewise linear estimate of its real part on the strip is uniform for
parameters near a given one.

## Main results

* `AndersenKashaev.conj_faddeevPhiLog`
* `AndersenKashaev.exists_abs_re_faddeevPhiLog_le_nhds`
-/

open MeasureTheory Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace AndersenKashaev

/-- Conjugation of the kernel reflects its line. -/
theorem conj_kernel (b z : ℂ) (t c : ℝ) :
    conj (kernel b z (t + c * Complex.I)) =
      -kernel (conj b) (conj z) ((-t : ℝ) + c * Complex.I) := by
  simp only [kernel, map_div₀, map_mul, ← Complex.exp_conj, ← Complex.sinh_conj, map_neg, map_add,
    Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]
  set v : ℂ := -(t : ℂ) + c * Complex.I with hv
  rw [show (t : ℂ) + c * -Complex.I = -v by rw [hv]; ring]
  simp only [mul_neg, neg_mul, neg_neg, neg_div, Complex.sinh_neg]
  rw [div_neg]

/-- Conjugation negates the logarithm of the quantum dilogarithm. -/
theorem conj_faddeevPhiLog (b z : ℂ) :
    conj (Complex.faddeevPhiLog b z) = -Complex.faddeevPhiLog (conj b) (conj z) := by
  simp only [faddeevPhiLog_eq_logPhi, logPhi, ← map_inv₀, Complex.conj_re]
  rw [← integral_conj, ← integral_neg]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t : ℝ => conj_kernel b z t _)) ?_
  exact integral_neg_eq_self (fun t : ℝ => -kernel (conj b) (conj z)
    (t + ((b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ : ℝ) * Complex.I)) volume

/-- The kernel decays exponentially along a line, uniformly on a compact set of parameters. -/
theorem norm_kernel_le_uniform {S : Set ℂ} (hS : IsCompact S) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ b ∈ S, 0 < b.re ∧ IsHeight b c) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ S, ∀ (z : ℂ) (t : ℝ), ‖kernel b z (t + c * Complex.I)‖ ≤
      K * Real.exp (2 * z.re * c) * Real.exp (-(width b - 2 * |z.im|) * |t|) := by
  obtain ⟨K₁, h₁, d₁⟩ := exists_exp_le_norm_sinh_line_uniform hS hc
    fun b hb => ⟨(h b hb).1, (h b hb).2.2.2⟩
  obtain ⟨K₂, h₂, d₂⟩ := exists_exp_le_norm_sinh_line_uniform
    (hS.image_of_continuousOn (f := fun b : ℂ => b⁻¹) fun b hb =>
      (continuousAt_inv₀ (ne_zero_of_re_pos (h b hb).1)).continuousWithinAt) hc
    (by rintro _ ⟨b, hb, rfl⟩
        exact ⟨inv_re_pos (h b hb).1, by rw [inv_inv]; exact (h b hb).2.2.1⟩)
  have h₃ : 0 < |c| := abs_pos.2 hc
  refine ⟨(4 * K₁ * K₂ * |c|)⁻¹, by positivity, fun b hb z t => ?_⟩
  set w : ℂ := t + c * Complex.I with hw
  have hD : 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|) ≤
      ‖4 * Complex.sinh (b * w) * Complex.sinh (w / b) * w‖ := by
    simp only [norm_mul, RCLike.norm_ofNat, div_eq_inv_mul w b]
    calc 4 * K₁ * K₂ * |c| * Real.exp (width b * |t|)
        = 4 * (K₁ * Real.exp (b.re * |t|)) * (K₂ * Real.exp (b⁻¹.re * |t|)) * |c| := by
          rw [width, add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          · exact d₁ b hb t
          · exact d₂ b⁻¹ ⟨b, hb, rfl⟩ t
          · simpa [hw] using Complex.abs_im_le_norm w
  rw [kernel, norm_div, Complex.norm_exp, StateIntegral.re_exponent]
  have hw' : w.re = t ∧ w.im = c := by simp [hw]
  rw [hw'.1, hw'.2]
  refine (div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (?_ : _ ≤ 2 * z.re * c + 2 * |z.im| * |t|)) (by positivity) hD).trans
    (le_of_eq ?_)
  · nlinarith [le_abs_self (z.im * t), abs_mul z.im t]
  · have e : -(width b - 2 * |z.im|) * |t| = 2 * |z.im| * |t| - width b * |t| := by ring
    rw [e, Real.exp_sub, Real.exp_add]
    field_simp

/-- **A uniform estimate.**  Near a parameter with positive real part, on the part `s` of the
strip, the real part of the logarithm is within one constant of `-2π max (Re z, 0) Im z`. -/
theorem exists_abs_re_faddeevPhiLog_le_nhds {b₀ : ℂ} (hb : 0 < b₀.re) {s : ℝ} (hs : s < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ∀ b ∈ closedBall b₀ ε, 0 < b.re ∧
      ∀ z : ℂ, |z.im| ≤ s * (width b / 2) →
        |(Complex.faddeevPhiLog b z).re + 2 * π * max z.re 0 * z.im| ≤ C := by
  obtain ⟨c, h0, hc⟩ := exists_isHeight hb
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 (eventually_isHeight hb hc)
  have hS : IsCompact (closedBall b₀ ε) := isCompact_closedBall b₀ ε
  have hinv : ContinuousOn (fun b : ℂ => b⁻¹) (closedBall b₀ ε) := fun b hb' =>
    (continuousAt_inv₀ (ne_zero_of_re_pos (hball hb').1)).continuousWithinAt
  obtain ⟨b₁, hb₁, hmin⟩ := hS.exists_isMinOn (nonempty_closedBall.2 hε.le)
    ((Complex.continuous_re.continuousOn).add (Complex.continuous_re.comp_continuousOn hinv) :
      ContinuousOn (fun b : ℂ => b.re + b⁻¹.re) _)
  set δ : ℝ := (1 - s) * width b₁
  have hδ : 0 < δ := mul_pos (by linarith) (width_pos (hball hb₁).1)
  obtain ⟨K₁, -, hK₁⟩ := norm_kernel_le_uniform hS hc.1 fun b hb' => hball hb'
  obtain ⟨K₂, -, hK₂⟩ := norm_kernel_le_uniform hS hc.neg.1
    fun b hb' => ⟨(hball hb').1, (hball hb').2.neg⟩
  obtain ⟨k, hk⟩ := hS.exists_bound_of_continuousOn
    (f := fun b : ℂ => π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12)
    (ContinuousOn.div_const (continuousOn_const.mul ((continuousOn_id.pow 2).add
      ((continuousOn_id.pow 2).inv₀ fun b hb' =>
        pow_ne_zero _ (ne_zero_of_re_pos (hball hb').1)))) _)
  set I₀ : ℝ := ∫ t : ℝ, Real.exp (-δ * |t|)
  have key : ∀ (d K : ℝ), 0 ≤ K → (∀ b ∈ closedBall b₀ ε, ∀ (z : ℂ) (t : ℝ),
      ‖kernel b z (t + d * Complex.I)‖ ≤
        K * Real.exp (2 * z.re * d) * Real.exp (-(width b - 2 * |z.im|) * |t|)) →
      ∀ b ∈ closedBall b₀ ε, ∀ z : ℂ, z.re * d ≤ 0 → |z.im| ≤ s * (width b / 2) →
        |(logPhi b d z).re| ≤ K * I₀ := fun d K hK h b hb' z hz hY => by
    rw [← integral_const_mul]
    refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
      ((StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul _)
      (Eventually.of_forall fun t => (h b hb' z t).trans ?_))
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK
      (Real.exp_le_one_iff.2 (by linarith))) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
    refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (abs_nonneg t)
    have : δ ≤ (1 - s) * width b := mul_le_mul_of_nonneg_left (hmin hb') (by linarith)
    linarith
  refine ⟨ε, max (|K₁| * I₀) (|K₂| * I₀ + k), hε, fun b hb' => ⟨(hball hb').1, fun z hY => ?_⟩⟩
  have hre := (hball hb').1
  have hI : ∀ K : ℝ, ∀ z : ℂ, ∀ t : ℝ,
      K * Real.exp (2 * z.re * t) ≤ |K| * Real.exp (2 * z.re * t) := fun K z t =>
    mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
  have hw : |z.im| < width b / 2 := hY.trans_lt (by nlinarith [width_pos hre])
  obtain ⟨d0, hd⟩ := isHeight_default hre
  have hlog : Complex.faddeevPhiLog b z = logPhi b c z :=
    integral_kernel_height_eq hre hd d0 (hball hb').2 h0 hw
  rw [hlog]
  rcases le_total z.re 0 with h | h
  · rw [max_eq_right h]
    refine le_max_of_le_left ?_
    simpa using key c |K₁| (abs_nonneg _) (fun b hb z t => (hK₁ b hb z t).trans
      (mul_le_mul_of_nonneg_right (hI _ _ _) (Real.exp_pos _).le)) b hb' z
      (mul_nonpos_of_nonpos_of_nonneg h h0.le) hY
  · have hj := congrArg Complex.re (logPhi_sub_neg hre (hball hb').2 h0 hw)
    have hq : (π * Complex.I * z ^ 2).re = -(2 * π * z.re * z.im) := by
      simp [pow_two]; ring
    rw [Complex.sub_re, Complex.add_re, hq] at hj
    rw [max_eq_left h]
    refine le_max_of_le_right ?_
    have h2 := key (-c) |K₂| (abs_nonneg _) (fun b hb z t => (hK₂ b hb z t).trans
      (mul_le_mul_of_nonneg_right (hI _ _ _) (Real.exp_pos _).le)) b hb' z
      (mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.2 h0.le)) hY
    have h3 := (Complex.abs_re_le_norm _).trans (hk b hb')
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end AndersenKashaev

end
