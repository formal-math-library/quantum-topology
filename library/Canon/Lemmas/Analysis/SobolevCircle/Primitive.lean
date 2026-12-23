/-
Inclusion, derivative and primitive on the Sobolev spaces of the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Space
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Derivative and primitive on Sobolev spaces of the circle

Differentiation lowers the order by one and the primitive without mean raises it by one; both are
multipliers on the Fourier coefficients, as is the inclusion of a space in one of lower order.

## Main definitions

* `SobolevCircle.Space.incl`: the inclusion of `H^s` in `H^t` for `t ≤ s`.
* `SobolevCircle.Space.primitive`: the primitive of mean zero, from `H^(s - 1)` to `H^s`.
* `SobolevCircle.Space.constCoeff`: the mean.

## Main results

* `SobolevCircle.Space.hasDerivAt_primitive`: the primitive of an element of order above one half
  has as derivative that element minus its mean.
-/

open MeasureTheory AddCircle Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate Real

noncomputable section

namespace SobolevCircle

namespace Space

variable {s t : ℝ}

/-- A multiplier with a weight bound maps the spaces continuously. -/
def multiplier (m : ℤ → ℂ) (hm : ∀ n, conj (m n) = m (-n)) (C : ℝ≥0)
    (hC : ∀ n, weight t n * ‖m n‖ ^ 2 ≤ C ^ 2 * weight s n) : Space s →L[ℝ] Space t :=
  have key : ∀ a : Space s, ∑' n, ENNReal.ofReal (weight t n) * ‖m n * coeff a n‖ₑ ^ 2 ≤
      (C : ℝ≥0∞) ^ 2 * ‖a‖ₑ ^ 2 := fun a => by
    rw [← tsum_weight_mul_enorm_sq_coeff, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [enorm_mul, mul_pow, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow C.coe_nonneg, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (weight_pos _ _).le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  LinearMap.mkContinuous
    { toFun := fun a => ofCoeff (fun n => m n * coeff a n)
        (fun n => by rw [map_mul, hm, conj_coeff])
        (ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (key a))
      map_add' := fun a b => coeff_injective (funext fun n => by simp [mul_add])
      map_smul' := fun c a => coeff_injective (funext fun n => by simp [mul_left_comm]) }
    C fun a => by
      have h := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) (key a)
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, ← toReal_enorm, ← ENNReal.toReal_pow, ← tsum_weight_mul_enorm_sq_coeff]
      simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using h

/-- The coefficients of a multiplier. -/
@[simp] theorem coeff_multiplier (m : ℤ → ℂ) (hm : ∀ n, conj (m n) = m (-n)) (C : ℝ≥0)
    (hC : ∀ n, weight t n * ‖m n‖ ^ 2 ≤ C ^ 2 * weight s n) (a : Space s) (n : ℤ) :
    coeff (multiplier m hm C hC a) n = m n * coeff a n := by
  simp [multiplier]

/-- The inclusion of a space in one of lower order. -/
def incl (h : t ≤ s) : Space s →L[ℝ] Space t :=
  multiplier (fun _ => 1) (fun _ => map_one _) 1 fun n => by simpa using weight_mono h n

/-- The coefficients of an inclusion. -/
@[simp] theorem coeff_incl (h : t ≤ s) (a : Space s) (n : ℤ) :
    coeff (incl h a) n = coeff a n := by
  simp [incl]

/-- The mean. -/
def constCoeff : Space s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => (coeff a 0).re
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    1 fun a => by
      have h := (ENNReal.le_tsum 0).trans_eq (tsum_weight_mul_enorm_sq_coeff a)
      rw [show ENNReal.ofReal (weight s 0) = 1 by simp [weight], one_mul] at h
      have h := ENNReal.toReal_mono (by simp) h
      rw [ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm,
        pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h
      rw [one_mul]
      exact (Complex.abs_re_le_norm _).trans h

/-- The mean is the coefficient of degree zero. -/
theorem ofReal_constCoeff (a : Space s) : ((constCoeff a : ℝ) : ℂ) = coeff a 0 :=
  Complex.conj_eq_iff_re.1 (by simpa using conj_coeff a 0)

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The primitive of mean zero of an element. -/
def primitive : Space (s - 1) →L[ℝ] Space s :=
  multiplier (fun n => if n = 0 then 0 else T / (2 * π * I * n))
    (fun n => by
      split_ifs with h h' h'
      · simp
      · omega
      · omega
      · simp [map_div₀, map_ofNat, Complex.conj_ofReal])
    (T / π).toNNReal fun n => by
      rw [Real.coe_toNNReal _ (div_nonneg hT.out.le Real.pi_pos.le)]
      split_ifs with hn
      · simpa using mul_nonneg (sq_nonneg (T / π)) (weight_pos (s - 1) n).le
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [one_le_sq_iff_one_le_abs]
        exact_mod_cast Int.one_le_abs hn
      have hw : weight s n = weight (s - 1) n * (1 + (n : ℝ) ^ 2) := by
        conv_lhs => rw [show s = s - 1 + 1 by ring, weight_add]
        rw [show weight 1 n = 1 + (n : ℝ) ^ 2 from Real.rpow_one _]
      have hnorm : ‖(T / (2 * π * I * n) : ℂ)‖ = T / (2 * π * |(n : ℝ)|) := by
        simp [abs_of_pos hT.out, abs_of_pos Real.pi_pos]
      rw [hw, hnorm, mul_comm ((T / π) ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (weight_pos _ _).le
      rw [div_pow, div_pow, mul_pow, sq_abs, mul_pow, mul_div_assoc', div_le_div_iff₀
        (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg π)) (sub_nonneg.2 hn1)]

/-- The coefficients of a primitive. -/
@[simp] theorem coeff_primitive (a : Space (s - 1)) (n : ℤ) :
    coeff (primitive T a) n = if n = 0 then 0 else T / (2 * π * I * n) * coeff a n := by
  rw [primitive, coeff_multiplier, ite_mul, zero_mul]

variable {T}

/-- The primitive of an element of order above one half has as derivative that element minus its
mean. -/
theorem hasDerivAt_primitive (hs : 1 / 2 < s - 1) (hs' : 1 / 2 < s) (a : Space (s - 1)) (y : ℝ) :
    HasDerivAt (fun z : ℝ => toFun (T := T) hs' (primitive T a) z)
      (toFun hs a (y : AddCircle T) - constCoeff a) y := by
  have hu : Summable fun n => ‖coeff a n‖ := (summable_coeff hs a).norm
  set g : ℤ → ℝ → ℂ := fun n z => coeff (primitive T a) n * fourier n (z : AddCircle T) with hg
  set g' : ℤ → ℝ → ℂ := fun n z =>
    if n = 0 then 0 else coeff a n * fourier n (z : AddCircle T) with hg'
  have hd : ∀ n z, HasDerivAt (g n) (g' n z) z := by
    intro n z
    refine ((hasDerivAt_fourier T n z).const_mul (coeff (primitive T a) n)).congr_deriv ?_
    simp only [g', coeff_primitive]
    split_ifs with hn
    · simp
    · have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.out.ne'
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      field_simp
  have hb : ∀ n z, ‖g' n z‖ ≤ ‖coeff a n‖ := fun n z => by
    simp only [g']
    split_ifs
    · simp
    · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have h0 : Summable fun n => g n 0 :=
    ((ContinuousMap.evalCLM ℂ ((0 : ℝ) : AddCircle T)).summable
      (hasSum_toComplexFun hs' (primitive T a)).summable)
  have h := hasDerivAt_tsum hu hd hb h0 y
  have hval : ∀ z : ℝ, ∑' n, g n z = toComplexFun hs' (primitive T a) (z : AddCircle T) :=
    fun z => ((ContinuousMap.evalCLM ℂ (z : AddCircle T)).hasSum
      (hasSum_toComplexFun hs' (primitive T a))).tsum_eq
  have hsum : ∑' n, g' n y = toComplexFun hs a (y : AddCircle T) - coeff a 0 := by
    have h1 := (ContinuousMap.evalCLM ℂ (y : AddCircle T)).hasSum
      (hasSum_toComplexFun (T := T) hs a)
    have h2 : HasSum (fun n : ℤ => if n = 0 then coeff a 0 else 0) (coeff a 0) :=
      hasSum_ite_eq 0 _
    refine ((h1.sub h2).congr_fun fun n => ?_).tsum_eq
    simp only [g']
    split_ifs with hn
    · subst hn; simp
    · simp
  rw [hsum] at h
  simp only [hval] at h
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z => rfl)
  simp [← ofReal_toFun hs, ← ofReal_constCoeff]

end Space

end SobolevCircle
