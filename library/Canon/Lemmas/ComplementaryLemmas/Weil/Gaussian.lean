/-
Gaussians are Schwartz functions.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Euclidean

/-!
# Gaussians are Schwartz functions

For a complex number `b` with positive real part the function `exp(-b |x|²)` on a Euclidean space is
a Schwartz function, and so are its products with functions of temperate growth.
-/

noncomputable section

open SchwartzMap Complex Real
open scoped ComplexConjugate Nat ContDiff

namespace ComplementaryLemmas.Weil

theorem one_add_pow_mul_exp_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N * Real.exp (-c * r ^ 2) ≤ N ! / c ^ N * Real.exp (2 * c) := by
  have h1 : (c * (2 + r ^ 2)) ^ N / N ! ≤ Real.exp (c * (2 + r ^ 2)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) N
  have h2 : (1 + r) ^ N ≤ (2 + r ^ 2) ^ N :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (r - 1)]) N
  have h3 : Real.exp (c * (2 + r ^ 2)) * Real.exp (-c * r ^ 2) = Real.exp (2 * c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h3, ← mul_assoc]
  gcongr
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hc N]

theorem contDiff_cexp_mul_const (b : ℂ) : ContDiff ℝ ∞ fun t : ℝ => cexp (t * b) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The Gaussian `exp(-b |x|²)`. -/
def gaussian {b : ℂ} (hb : 0 < b.re) : 𝓢(V, ℂ) where
  toFun x := cexp ((‖x‖ ^ 2 : ℝ) * -b)
  smooth' := (contDiff_cexp_mul_const (-b)).comp (Function.hasTemperateGrowth_norm_sq V).1
  decay' k n := by
    obtain ⟨l, C, hC, h1⟩ :=
      (Function.hasTemperateGrowth_norm_sq V).norm_iteratedFDeriv_le_uniform n
    refine ⟨n ! * (1 + ‖b‖) ^ n * (1 + C) ^ n *
      ((k + l * n) ! / b.re ^ (k + l * n) * Real.exp (2 * b.re)), fun x => ?_⟩
    have h2 := norm_iteratedFDeriv_comp_le (n := n) (contDiff_cexp_mul_const (-b))
      (Function.hasTemperateGrowth_norm_sq V).1 (mod_cast le_top) x
      (C := (1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2)) (D := (1 + C) * (1 + ‖x‖) ^ l)
      (fun i hi => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mul_const, norm_mul,
          norm_pow, norm_neg, Complex.norm_exp, Complex.re_ofReal_mul, Complex.neg_re,
          mul_comm (‖x‖ ^ 2)]
        gcongr ?_ * _
        exact (pow_le_pow_left₀ (norm_nonneg _) (by simp) i).trans
          (pow_le_pow_right₀ (by simp) hi))
      (fun i hi hi' => (h1 i hi' x).trans ((mul_le_mul_of_nonneg_right (by simp)
        (by positivity)).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp [hC])
          (one_le_pow₀ (by simp))) (by lia))))
    calc ‖x‖ ^ k * _ ≤ (1 + ‖x‖) ^ k * (n ! * ((1 + ‖b‖) ^ n * Real.exp (-b.re * ‖x‖ ^ 2)) *
          ((1 + C) * (1 + ‖x‖) ^ l) ^ n) := by
          gcongr
          · simp
          · exact h2
      _ = n ! * (1 + ‖b‖) ^ n * (1 + C) ^ n *
          ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-b.re * ‖x‖ ^ 2)) := by
          rw [mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_le hb (norm_nonneg x) _)
          (by positivity)

theorem gaussian_apply {b : ℂ} (hb : 0 < b.re) (x : V) :
    gaussian V hb x = cexp (-b * ‖x‖ ^ 2) := by
  change cexp _ = _
  push_cast
  ring_nf

/-- The products of the powers of `x` and of its conjugate with a Gaussian are Schwartz functions on
the complex numbers. -/
theorem exists_pow_mul_gaussian {b : ℂ} (hb : 0 < b.re) (m n : ℕ) :
    ∃ Φ : 𝓢(ℂ, ℂ), ∀ x, Φ x = x ^ m * conj x ^ n * cexp (-b * ‖x‖ ^ 2) := by
  have h : (fun x : ℂ => x ^ m * conj x ^ n).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.id'.pow m).mul
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasTemperateGrowth.pow n)
  exact ⟨smulLeftCLM ℂ (fun x : ℂ => x ^ m * conj x ^ n) (gaussian ℂ hb), fun x =>
    (smulLeftCLM_apply_apply h _ x).trans (congrArg _ (gaussian_apply hb x))⟩

end ComplementaryLemmas.Weil

end
