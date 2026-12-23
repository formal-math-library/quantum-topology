/-
Functions on the circle with an integrable weak derivative.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Weak derivatives on the circle

A bounded function on the circle that has an integrable weak derivative, tested against the
functions `exp (i k t)`, is a primitive of this derivative almost everywhere.

## Main results

* `EmbeddedContact.exists_ae_eq_add_primitive`: this statement.
-/

open Complex MeasureTheory Real Set
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

/-- Integration by parts with a primitive of an integrable function. -/
theorem integral_deriv_mul_primitive {l f : ℝ → ℝ} {a b : ℝ} (hl : IntervalIntegrable l volume a b)
    (h0 : ∫ t in a..b, l t = 0) (hf : ContDiff ℝ 1 f) :
    ∫ x in a..b, deriv f x * (∫ t in a..x, l t) = -∫ x in a..b, f x * l x := by
  have h1 : AbsolutelyContinuousOnInterval f a b := hf.contDiffOn.absolutelyContinuousOnInterval
  have h2 := h1.integral_mul_deriv_eq_deriv_mul
    (hl.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  rw [h0, intervalIntegral.integral_same] at h2
  rw [intervalIntegral.integral_congr_ae (g := fun x => f x * l x)] at h2
  · linarith
  · filter_upwards [hl.ae_hasDerivAt_integral] with x hx hxab
    rw [(hx (uIoc_subset_uIcc hxab) a (by simp)).deriv]

/-- A square integrable real function on the circle whose Fourier coefficients vanish is zero. -/
theorem ae_eq_zero_of_integral_exp_eq_zero {u : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (volume.restrict (Ioc (-π) π)))
    (h : ∀ k : ℕ, ∫ x in (-π)..π, exp (k * x * I) * (u x : ℂ) = 0) :
    ∀ᵐ x ∂(volume.restrict (Ioc (-π) π)), u x = 0 := by
  have hπ : -π < π := by linarith [Real.pi_pos]
  have h1 (k : ℤ) : ∫ x in (-π)..π, exp (k * x * I) * (u x : ℂ) = 0 := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact_mod_cast h n
    · have h2 := congrArg conj (h n)
      rw [intervalIntegral.integral_of_le hπ.le, ← integral_conj, map_zero,
        ← intervalIntegral.integral_of_le hπ.le] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [← Complex.exp_conj]
  have h2 := hasSum_sq_fourierCoeffOn hπ hu
  have h3 (k : ℤ) : fourierCoeffOn hπ (fun x => (u x : ℂ)) k = 0 := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_congr
      (g := fun x => exp ((-k : ℤ) * x * I) * (u x : ℂ)), h1, smul_zero]
    intro x _
    have h4 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [fourier_coe_apply, smul_eq_mul]
    congr 2
    push_cast
    field_simp
    ring
  simp only [h3, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  have h4 := h2.unique hasSum_zero
  rw [smul_eq_zero, inv_eq_zero, or_iff_right (by linarith), intervalIntegral.integral_of_le hπ.le,
    integral_eq_zero_iff_of_nonneg (fun x => by positivity)
      (hu.integrable_norm_pow two_ne_zero)] at h4
  filter_upwards [h4] with x hx
  simpa using hx

/-- **Weak derivatives on the circle.**  A bounded function with an integrable weak derivative is
a primitive. -/
theorem exists_ae_eq_add_primitive {v l : ℝ → ℝ} {M : ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioc (-π) π))) (hM : ∀ x, |v x| ≤ M)
    (hl : IntervalIntegrable l volume (-π) π)
    (h : ∀ k : ℕ, ∫ x in (-π)..π, exp (k * x * I) * (k * I * v x + l x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Ioc (-π) π)), v x = c + ∫ t in (-π)..x, l t := by
  have hπ : -π < π := by linarith [Real.pi_pos]
  have h0 : ∫ t in (-π)..π, l t = 0 := by
    have h1 := h 0
    simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, zero_add, one_mul,
      intervalIntegral.integral_ofReal] at h1
    exact_mod_cast h1
  set W : ℝ → ℝ := fun x => ∫ t in (-π)..x, l t with hW
  have hWc : ContinuousOn W (uIcc (-π) π) :=
    intervalIntegral.continuousOn_primitive_interval' hl (by simp)
  have hvi : IntervalIntegrable v volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).2 (.of_bound (by simp) hv M
      (.of_forall hM))
  have hexp (k : ℕ) (x : ℝ) :
      exp (k * x * I) = (Real.cos (k * x) : ℂ) + Real.sin (k * x) * I := by
    rw [Complex.exp_mul_I]
    push_cast
    rfl
  have hcos (k : ℕ) : ContDiff ℝ 1 fun x : ℝ => Real.cos (k * x) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin (k : ℕ) : ContDiff ℝ 1 fun x : ℝ => Real.sin (k * x) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hi {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-π) π) (k : ℕ) :
      IntervalIntegrable (fun x : ℝ => exp (k * x * I) * (g x : ℂ)) volume (-π) π :=
    IntervalIntegrable.continuousOn_mul ⟨hg.1.ofReal, hg.2.ofReal⟩ (by fun_prop)
  have hint {g : ℝ → ℝ} (hg : IntervalIntegrable g volume (-π) π) (k : ℕ) :
      ∫ x in (-π)..π, exp (k * x * I) * (g x : ℂ) =
        (∫ x in (-π)..π, Real.cos (k * x) * g x : ℝ) +
          (∫ x in (-π)..π, Real.sin (k * x) * g x : ℝ) * I := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hexp]
      push_cast
      ring
    · have h1 := hg.continuousOn_mul (hcos k).continuous.continuousOn
      exact ⟨h1.1.ofReal, h1.2.ofReal⟩
    · have h1 := hg.continuousOn_mul (hsin k).continuous.continuousOn
      exact ⟨h1.1.ofReal.mul_const _, h1.2.ofReal.mul_const _⟩
  -- the coefficients of the primitive
  have hk (k : ℕ) : k * I * ∫ x in (-π)..π, exp (k * x * I) * (W x : ℂ) =
      -∫ x in (-π)..π, exp (k * x * I) * (l x : ℂ) := by
    have h1 := integral_deriv_mul_primitive hl h0 (hcos k)
    have h2 := integral_deriv_mul_primitive hl h0 (hsin k)
    have h3 (x : ℝ) : deriv (fun x : ℝ => Real.cos (k * x)) x = -(k * Real.sin (k * x)) :=
      ((hasDerivAt_id' x).const_mul (k : ℝ)).cos.deriv.trans (by ring)
    have h4 (x : ℝ) : deriv (fun x : ℝ => Real.sin (k * x)) x = k * Real.cos (k * x) :=
      ((hasDerivAt_id' x).const_mul (k : ℝ)).sin.deriv.trans (by ring)
    simp only [h3, h4, neg_mul, mul_assoc, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, neg_inj] at h1 h2
    rw [hint hWc.intervalIntegrable, hint hl, ← h1]
    have h5 := congrArg (fun x : ℝ => (x : ℂ)) h2
    push_cast at h5 ⊢
    linear_combination h5 * I +
      k * ((∫ x in (-π)..π, Real.sin (k * x) * W x : ℝ) : ℂ) * I_sq
  have hk' (k : ℕ) (hk0 : k ≠ 0) :
      ∫ x in (-π)..π, exp (k * x * I) * ((v x - W x : ℝ) : ℂ) = 0 := by
    have h1 := h k
    have h2 : ∫ x in (-π)..π, exp (k * x * I) * (k * I * v x + l x) =
        k * I * (∫ x in (-π)..π, exp (k * x * I) * (v x : ℂ)) +
          ∫ x in (-π)..π, exp (k * x * I) * (l x : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hi hvi k).const_mul _) (hi hl k)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    have h3 : ∫ x in (-π)..π, exp (k * x * I) * ((v x - W x : ℝ) : ℂ) =
        (∫ x in (-π)..π, exp (k * x * I) * (v x : ℂ)) -
          ∫ x in (-π)..π, exp (k * x * I) * (W x : ℂ) := by
      rw [← intervalIntegral.integral_sub (hi hvi k) (hi hWc.intervalIntegrable k)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      push_cast
      ring
    rw [h2] at h1
    have h4 : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk0) I_ne_zero
    refine (mul_eq_zero.1 (?_ : (k : ℂ) * I * _ = 0)).resolve_left h4
    rw [h3]
    linear_combination h1 - hk k
  set c : ℝ := (2 * π)⁻¹ * ∫ x in (-π)..π, (v x - W x) with hc
  have hvW : IntervalIntegrable (fun x => v x - W x) volume (-π) π :=
    hvi.sub hWc.intervalIntegrable
  refine ⟨c, ?_⟩
  have h5 := ae_eq_zero_of_integral_exp_eq_zero (u := fun x => v x - W x - c) ?_ fun k => ?_
  · filter_upwards [h5] with x hx
    linarith
  · obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hWc
    refine .of_bound ?_ (M + B + |c|) ?_
    · exact continuous_ofReal.comp_aestronglyMeasurable
        ((hv.sub hWc.intervalIntegrable.1.aestronglyMeasurable).sub aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h6 := hB x (by rw [uIcc_of_le hπ.le]; exact Ioc_subset_Icc_self hx)
      rw [Complex.norm_real, Real.norm_eq_abs] at *
      have h7 := abs_sub (v x - W x) c
      have h8 := abs_sub (v x) (W x)
      linarith [hM x]
  · have h6 : ∫ x in (-π)..π, exp (k * x * I) * ((v x - W x - c : ℝ) : ℂ) =
        (∫ x in (-π)..π, exp (k * x * I) * ((v x - W x : ℝ) : ℂ)) -
          c * ∫ x in (-π)..π, exp (k * x * I) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi hvW k)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      push_cast
      ring
    rw [h6]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, one_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_const, sub_neg_eq_add,
        Complex.real_smul, mul_one]
      rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
      field_simp
      ring
    · rw [hk' k hk0, zero_sub, neg_eq_zero, mul_eq_zero]
      right
      have h7 : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk0) I_ne_zero
      have h8 : ∀ x : ℝ, exp (k * x * I) = exp (k * I * x) := fun x => by ring_nf
      simp only [h8]
      rw [integral_exp_mul_complex h7, div_eq_zero_iff]
      left
      have h9 : (k : ℂ) * I * π = (k : ℂ) * I * (-π : ℝ) + k * (2 * π * I) := by
        push_cast
        ring
      rw [h9, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, sub_self]

end EmbeddedContact
