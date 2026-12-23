/-
The Gaussian moments behind the formal Gaussian integral of a series.
-/
import Canon.ChernSimons.SeifertGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian moments

The even moments of `exp (-b β²)` are `(2k)! / (k! (4b)^k) √(π / b)`, so for `e > 0` the formal
Gaussian integral of a series is its integral against `√(e³ / (π h)) exp (-h e β² / 4)`, term by
term in the powers of `h β / 2`.

## Main results

* `ChernSimons.integral_pow_two_mul_gaussian`: the moments.
* `ChernSimons.integrable_gaussianBracket_term`, `ChernSimons.coeff_gaussianBracket_mul_pow`.
* `ChernSimons.coeff_rescale_exp_mul_gaussianBracket`: with an exponential factor.
-/

open MeasureTheory PowerSeries Real

noncomputable section

namespace ChernSimons

/-- Powers times a Gaussian are integrable. -/
theorem integrable_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (lt_of_lt_of_le neg_one_lt_zero k.cast_nonneg)
  simpa only [Real.rpow_natCast] using h

/-- **The even moments of a Gaussian.** -/
theorem integral_pow_two_mul_gaussian {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2) =
      ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) * (4 * b) ^ k) * √(π / b) := by
  induction k with
  | zero => simpa using integral_gaussian b
  | succ k ih =>
    have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
        ((2 * k + 1 : ℝ) * x ^ (2 * k)) x := fun x => by
      simpa using hasDerivAt_pow (2 * k + 1) x
    have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := fun x => by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
      (((integrable_pow_mul_gaussian hb (2 * k + 2)).const_mul (-b * 2)).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
      (((integrable_pow_mul_gaussian hb (2 * k)).const_mul (2 * k + 1 : ℝ)).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring))
      (integrable_pow_mul_gaussian hb (2 * k + 1))
    rw [show (∫ x : ℝ, x ^ (2 * k + 1) * (Real.exp (-b * x ^ 2) * (-b * (2 * x)))) =
        -(2 * b) * ∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-b * x ^ 2) by
      rw [← integral_const_mul]; congr 1; ext x; ring] at h
    rw [show (∫ x : ℝ, (2 * (k : ℝ) + 1) * x ^ (2 * k) * Real.exp (-b * x ^ 2)) =
        (2 * k + 1) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2) by
      rw [← integral_const_mul]; congr 1; ext x; ring, ih] at h
    have hb2 : -(2 * b) ≠ 0 := by linarith
    rw [← mul_right_inj' hb2, h, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_succ]
    push_cast
    field_simp
    ring

/-- The terms are integrable. -/
theorem integrable_gaussianBracket_term {e h : ℝ} (he : 0 < e) (hh : 0 < h) (g : ℝ) (m : ℕ) :
    Integrable fun β : ℝ => Real.exp (-(h * e * β ^ 2 / 4)) * (g * (h * β / 2) ^ m) := by
  refine ((integrable_pow_mul_gaussian (b := h * e / 4) (by positivity) m).const_mul
    (g * (h / 2) ^ m)).congr (Filter.Eventually.of_forall fun β => ?_)
  simp only [div_pow, mul_pow]
  ring_nf

/-- **The formal Gaussian integral is the Gaussian integral, term by term.** -/
theorem coeff_gaussianBracket_mul_pow {e : ℚ} (he : 0 < e) {h : ℝ} (hh : 0 < h)
    (G : PowerSeries ℚ) (m : ℕ) :
    ((coeff m (gaussianBracket e G) : ℚ) : ℝ) * h ^ m =
      √((e : ℝ) ^ 3 / (π * h)) * ∫ β : ℝ, Real.exp (-(h * e * β ^ 2 / 4)) *
        (((coeff m G : ℚ) : ℝ) * (h * β / 2) ^ (2 * m + 2)) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hb : (0 : ℝ) < h * e / 4 := by positivity
  have hint : (∫ β : ℝ, Real.exp (-(h * e * β ^ 2 / 4)) *
      (((coeff m G : ℚ) : ℝ) * (h * β / 2) ^ (2 * m + 2))) =
        ((coeff m G : ℚ) : ℝ) * (h / 2) ^ (2 * (m + 1)) *
          ∫ β : ℝ, β ^ (2 * (m + 1)) * Real.exp (-(h * e / 4) * β ^ 2) := by
    rw [← integral_const_mul]
    congr 1
    ext β
    rw [show -(h * e / 4) * β ^ 2 = -(h * e * β ^ 2 / 4) by ring, show 2 * m + 2 = 2 * (m + 1) by
      ring, div_pow, div_pow, mul_pow]
    ring
  have hsqrt : √((e : ℝ) ^ 3 / (π * h)) * √(π / (h * e / 4)) = 2 * e / h := by
    rw [← Real.sqrt_mul (by positivity), show (e : ℝ) ^ 3 / (π * h) * (π / (h * e / 4)) =
      (2 * e / h) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
  rw [hint, integral_pow_two_mul_gaussian hb (m + 1), mul_left_comm, mul_assoc,
    mul_comm (√_) _, mul_assoc, mul_comm (√(π / _)), hsqrt, gaussianBracket, coeff_mk,
    show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m,
    show 4 * (h * (e : ℝ) / 4) = h * e by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
  push_cast
  rw [div_pow h 2, show (2 : ℝ) ^ 2 = 4 by norm_num, div_pow, mul_pow, mul_pow, ← pow_mul, pow_succ 4,
    pow_succ (e : ℝ), pow_succ h m, show h ^ (2 * (m + 1)) = h ^ m * h ^ m * h * h by ring]
  field_simp
  ring

/-- The formal Gaussian integral times an exponential, term by term. -/
theorem coeff_rescale_exp_mul_gaussianBracket {e : ℚ} (he : 0 < e) {h : ℝ} (hh : 0 < h) (c : ℚ)
    (G : PowerSeries ℚ) (m : ℕ) :
    ((coeff m (rescale c (PowerSeries.exp ℚ) * gaussianBracket e G) : ℚ) : ℝ) * h ^ m =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, ((c : ℝ) * h) ^ a.1 / (a.1.factorial : ℝ) *
        (√((e : ℝ) ^ 3 / (π * h)) * ∫ β : ℝ, Real.exp (-(h * e * β ^ 2 / 4)) *
          (((coeff a.2 G : ℚ) : ℝ) * (h * β / 2) ^ (2 * a.2 + 2))) := by
  rw [coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← coeff_gaussianBracket_mul_pow he hh, ← Finset.HasAntidiagonal.mem_antidiagonal.1 ha,
    coeff_rescale, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  push_cast
  ring

end ChernSimons

end
