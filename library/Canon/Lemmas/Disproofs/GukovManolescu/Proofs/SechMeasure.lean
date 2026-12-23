/-
The moments of the density `1 / cosh (π t)` and alternating sums of polynomials.
-/
import Canon.GukovManolescu.Proofs.ConjectureProofs.SechMoments
import Canon.Lemmas.VonNeumann.Modular.Kernel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Moments.ComplexMGF

/-!
# The measure with density `1 / cosh (π t)`

The alternating sum `∑_b (-1) ^ b p(2 b + 1)` of a polynomial, summed in the sense of Abel, is the
mean of `p (2 i t)` against the density `1 / cosh (π t)`, up to a factor.

* `Disproofs.GukovManolescu.charFun_sechMeasure_mul`: the Fourier transform of the measure.
* `Disproofs.GukovManolescu.abelValue_comp_eq_integral`: alternating sums as integrals.
* `Disproofs.GukovManolescu.abelValue_thetaPoly_eq_integral`: the coefficients of the partial
  theta series `∑_b (-1) ^ b q ^ (b (b + 1) / 2 - 1)` at `q = e ^ h` as integrals.
-/

open MeasureTheory ProbabilityTheory Complex Polynomial
open ConjectureProofs.GukovManolescu TomitaTakesaki

namespace Disproofs.GukovManolescu

/-- The measure with density `1 / cosh (π t)`. -/
noncomputable def sechMeasure : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (kernel 0 t)

/-- The density is integrable. -/
theorem integrable_kernel_zero : Integrable (kernel 0) :=
  integrable_kernel (by simpa using Real.pi_pos)

instance : IsFiniteMeasure sechMeasure :=
  isFiniteMeasure_withDensity_ofReal integrable_kernel_zero.2

/-- Integrals against the measure. -/
theorem integral_sechMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t, f t ∂sechMeasure = ∫ t, kernel 0 t • f t := by
  rw [sechMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal (kernel_nonneg _ _)]

/-- The total mass. -/
noncomputable def sechMass : ℝ := ∫ t, kernel 0 t

/-- The total mass is positive. -/
theorem sechMass_pos : 0 < sechMass := integral_kernel_zero_pos

/-- Exponential moments. -/
theorem integrable_exp_sechMeasure {θ : ℝ} (hθ : |θ| < Real.pi) :
    Integrable (fun t => Real.exp (θ * t)) sechMeasure := by
  rw [sechMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrable_kernel (θ := -θ) (by rwa [abs_neg])).congr (Filter.Eventually.of_forall
    fun t => ?_)
  show _ = (ENNReal.ofReal (kernel 0 t)).toReal • Real.exp (θ * t)
  rw [ENNReal.toReal_ofReal (kernel_nonneg _ _), smul_eq_mul, kernel, kernel, neg_neg, neg_zero,
    zero_mul, Real.exp_zero]
  ring

/-- The exponential moments exist near `0`. -/
theorem zero_mem_interior_sechMeasure : 0 ∈ interior (integrableExpSet id sechMeasure) := by
  refine mem_interior.2 ⟨Set.Ioo (-1) 1, fun θ hθ => integrable_exp_sechMeasure ?_, isOpen_Ioo,
    by norm_num⟩
  exact (abs_lt.2 hθ).trans (by linarith [Real.pi_gt_three])

/-- All moments exist. -/
theorem memLp_sechMeasure (k : ℕ) : MemLp id k sechMeasure := by
  exact_mod_cast memLp_of_mem_interior_integrableExpSet zero_mem_interior_sechMeasure (k : NNReal)

/-- The Fourier transform of the measure. -/
theorem charFun_sechMeasure_mul (y : ℝ) :
    charFun sechMeasure (2 * y) * (exp (2 * y) + 1) = 2 * sechMass * exp y := by
  have h := integral_kernel_strip (G := fun z => exp (2 * I * y * z)) (by fun_prop)
    (C := Real.exp |y|) (fun z hz => ?_) (θ := 0) (by simpa using Real.pi_pos)
  · have e : ∀ t : ℝ, (kernel 0 t : ℂ) * (exp ((0 : ℝ) / 2 * I) * exp (2 * I * y *
          (t + (-1 / 2 : ℝ) * I)) + exp (-((0 : ℝ) / 2) * I) *
            exp (2 * I * y * (t + (1 / 2 : ℝ) * I))) =
        (exp y + exp (-y)) * (kernel 0 t • exp ((2 * y : ℝ) * t * I)) := fun t => by
      have e1 : 2 * I * y * (t + (-1 / 2 : ℝ) * I) = y + (2 * y : ℝ) * t * I := by
        push_cast
        linear_combination (-y : ℂ) * I_sq
      have e2 : 2 * I * y * (t + (1 / 2 : ℝ) * I) = -y + (2 * y : ℝ) * t * I := by
        push_cast
        linear_combination (y : ℂ) * I_sq
      rw [e1, e2, exp_add, exp_add, real_smul]
      simp
      ring
    simp only [e] at h
    rw [integral_const_mul] at h
    rw [charFun_apply_real, integral_sechMeasure]
    have e3 : (exp (2 * y) + 1 : ℂ) = exp y * (exp y + exp (-y)) := by
      rw [mul_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero]
      ring_nf
    rw [e3]
    simp only [mul_zero, exp_zero, mul_one] at h
    rw [sechMass]
    linear_combination exp (y : ℂ) * h
  · rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 : (2 * I * y * z).re = -(2 * y * z.im) := by
      simp
    rw [h1]
    have h2 : |2 * y * z.im| ≤ |y| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg y]
    exact (neg_le_abs _).trans h2

/-- The derivatives of an exponential along the real line. -/
theorem iteratedDeriv_exp_mul (a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => exp (a * y)) = fun y : ℝ => a ^ n * exp (a * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h := (((hasDerivAt_id y).ofReal_comp.const_mul a).cexp).const_mul (a ^ n)
    simp only [id, ofReal_one, mul_one] at h
    rw [h.deriv]
    ring

/-- The moments of the measure. -/
theorem oddMoment_eq_integral (n : ℕ) :
    ((oddMoment n : ℚ) : ℂ) * (2 * sechMass) = ∫ t : ℝ, (2 * I * t) ^ n ∂sechMeasure := by
  set c : ℝ → ℂ := fun y => charFun sechMeasure (2 * y) with hc
  have hcd : ∀ k : ℕ, ContDiff ℝ k (charFun sechMeasure) := fun k => by
    exact_mod_cast contDiff_charFun' (n := k) memLp_sechMeasure
  have hcd' : ∀ k : ℕ, ContDiff ℝ k c := fun k => (hcd k).comp (by fun_prop)
  have hexp : ∀ (a : ℂ) (k : ℕ), ContDiff ℝ k fun y : ℝ => exp (a * y) := fun a k =>
    (contDiff_const.mul ofRealCLM.contDiff).cexp
  have hder : ∀ k, iteratedDeriv k c 0 = ∫ t : ℝ, (2 * I * t) ^ k ∂sechMeasure := fun k => by
    rw [hc, iteratedDeriv_comp_const_smul (hcd k) 2]
    beta_reduce
    rw [mul_zero, iteratedDeriv_charFun_zero (memLp_sechMeasure k)]
    simp only [mul_pow, integral_const_mul]
    rw [← integral_complex_ofReal]
    push_cast
    rw [real_smul]
    push_cast
    ring
  have hid : c * (fun y : ℝ => exp (2 * y)) + c =
      fun y : ℝ => (2 * sechMass : ℂ) * exp (1 * y) := by
    funext y
    have h := charFun_sechMeasure_mul y
    simp only [Pi.add_apply, Pi.mul_apply, hc, one_mul]
    linear_combination h
  have hrec : ∀ k : ℕ, ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℂ) * iteratedDeriv l c 0 * 2 ^ (k - l) + iteratedDeriv k c 0 =
        2 * sechMass := fun k => by
    have h := congrArg (fun f => iteratedDeriv k f 0) hid
    beta_reduce at h
    have hm : ContDiffAt ℝ k (c * fun y : ℝ => exp (2 * y)) 0 :=
      ((hcd' k).mul (hexp 2 k)).contDiffAt
    rw [iteratedDeriv_add hm (hcd' k).contDiffAt,
      iteratedDeriv_mul (hcd' k).contDiffAt (hexp 2 k).contDiffAt,
      iteratedDeriv_const_mul_field] at h
    simpa only [iteratedDeriv_exp_mul, ofReal_zero, mul_zero, exp_zero, mul_one, one_pow] using h
  rw [← hder]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hrec n
    have h2 := congrArg (fun r : ℚ => (r : ℂ) * (2 * sechMass)) (oddMoment_recursion n)
    beta_reduce at h2
    rw [Finset.sum_range_succ] at h1 h2
    push_cast at h2
    have h3 : ∑ l ∈ Finset.range n, (n.choose l : ℂ) * iteratedDeriv l c 0 * 2 ^ (n - l) =
        (∑ l ∈ Finset.range n, 2 ^ (n - l) * (n.choose l : ℂ) * (oddMoment l : ℂ)) *
          (2 * sechMass) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← ih l (Finset.mem_range.1 hl)]
      ring
    rw [h3] at h1
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one] at h1 h2
    linear_combination (h2 - h1) / 2

/-- Polynomials are integrable. -/
theorem integrable_aeval_sechMeasure (q : ℚ[X]) :
    Integrable (fun t : ℝ => aeval (2 * I * (t : ℂ)) q) sechMeasure := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    have h : Integrable (fun t : ℝ => t ^ n) sechMeasure :=
      (memLp_sechMeasure n).integrable_norm_pow'.mono'
        (continuous_pow n).aestronglyMeasurable (Filter.Eventually.of_forall fun t => by simp)
    refine (h.ofReal.const_mul (algebraMap ℚ ℂ a * (2 * I) ^ n)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp [aeval_monomial, mul_pow, mul_assoc]

/-- Alternating sums as integrals. -/
theorem abelValue_comp_eq_integral (q : ℚ[X]) :
    ((abelValue (q.comp (C 2 * X + 1)) : ℚ) : ℂ) * (2 * sechMass) =
      ∫ t : ℝ, aeval (2 * I * (t : ℂ)) q ∂sechMeasure := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, map_add, Rat.cast_add, add_mul, hp, hq]
    rw [integral_add (integrable_aeval_sechMeasure p) (integrable_aeval_sechMeasure q)]
  | monomial n a =>
    simp only [aeval_monomial]
    rw [integral_const_mul, ← oddMoment_eq_integral, monomial_comp, ← smul_eq_C_mul, map_smul,
      oddMoment]
    simp
    ring

/-- The coefficients of the partial theta series as integrals. -/
theorem abelValue_thetaPoly_eq_integral (k : ℕ) :
    (abelValue (thetaPoly k) : ℝ) * (2 * sechMass) * k.factorial =
      (-1) ^ k * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure := by
  have h := abelValue_comp_eq_integral
    (C (k.factorial : ℚ)⁻¹ * (C (1 / 8) * (X ^ 2 - C 9)) ^ k)
  have e : (C (k.factorial : ℚ)⁻¹ * (C (1 / 8) * (X ^ 2 - C 9)) ^ k).comp (C 2 * X + 1) =
      thetaPoly k := by
    rw [thetaPoly]
    simp
  rw [e] at h
  have e2 : ∀ t : ℝ, aeval (2 * I * (t : ℂ))
        (C (k.factorial : ℚ)⁻¹ * (C (1 / 8) * (X ^ 2 - C 9)) ^ k) =
      (((k.factorial : ℝ)⁻¹ * (-1) ^ k * ((4 * t ^ 2 + 9) / 8) ^ k : ℝ) : ℂ) := fun t => by
    have e3 : aeval (2 * I * (t : ℂ)) (C (1 / 8 : ℚ) * (X ^ 2 - C 9)) =
        ((-((4 * t ^ 2 + 9) / 8) : ℝ) : ℂ) := by
      simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast]
      push_cast
      linear_combination (t ^ 2 / 2 : ℂ) * I_sq
    rw [map_mul, map_pow, e3, aeval_C, neg_eq_neg_one_mul ((4 * t ^ 2 + 9) / 8)]
    push_cast
    rw [mul_pow]
    simp
    ring
  simp only [e2] at h
  rw [integral_complex_ofReal, integral_const_mul] at h
  have h' : (abelValue (thetaPoly k) : ℝ) * (2 * sechMass) =
      (k.factorial : ℝ)⁻¹ * (-1) ^ k * ∫ t : ℝ, ((4 * t ^ 2 + 9) / 8) ^ k ∂sechMeasure := by
    exact_mod_cast h
  rw [h']
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

end Disproofs.GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
