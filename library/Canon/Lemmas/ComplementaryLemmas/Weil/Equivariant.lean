/-
Schwartz functions of the complex numbers that transform by a character of the circle.
-/
import Canon.Lemmas.ComplementaryLemmas.Weil.Gaussian
import Mathlib.Algebra.Polynomial.Roots

/-!
# Schwartz functions of the complex numbers that transform by a character of the circle

For every character of the circle there are infinitely many linearly independent Schwartz functions
on the complex numbers that transform by it under rotations.

## Main results

* `ComplementaryLemmas.Weil.exists_linearIndependent_equivariant`
-/

open SchwartzMap Complex Polynomial
open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.Weil

/-- The products of the powers of `|x|²` with a function without zeros on the positive real numbers
are linearly independent. -/
theorem linearIndependent_norm_sq_pow_mul {Φ : ℕ → 𝓢(ℂ, ℂ)} {g : ℂ → ℂ}
    (hΦ : ∀ k x, Φ k x = (‖x‖ ^ 2 : ℝ) ^ k * g x) (hg : ∀ t : ℝ, 0 < t → g t ≠ 0) :
    LinearIndependent ℂ Φ := by
  refine linearIndependent_iff'.2 fun s c hc k hk => ?_
  let P : ℂ[X] := ∑ i ∈ s, C (c i) * X ^ i
  have hP : P = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.Infinite.mono
      (s := (fun n : ℕ => ((n + 1 : ℝ) ^ 2 : ℂ)) '' Set.univ) ?_
      (Set.infinite_univ.image fun m _ n _ h => ?_))
    · rintro _ ⟨n, -, rfl⟩
      have h1 := congrArg (fun φ : 𝓢(ℂ, ℂ) => φ ((n + 1 : ℝ) : ℂ)) hc
      simp only [sum_apply, smul_apply, hΦ, smul_eq_mul,
        zero_apply, ← mul_assoc, ← Finset.sum_mul] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_right (hg _ (by positivity))
      rw [Set.mem_ofPred_eq, IsRoot.def, eval_finsetSum, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, norm_real, Real.norm_eq_abs, sq_abs]
      push_cast
      rfl
    · have h1 : ((m + 1 : ℝ) ^ 2) = (n + 1 : ℝ) ^ 2 := by exact_mod_cast h
      have h2 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1
      exact_mod_cast add_right_cancel h2
  have h1 := congrArg (coeff · k) hP
  simpa [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hk] using h1

/-- For every integer `n` there are infinitely many linearly independent Schwartz functions on `ℂ`
with `Φ(x h) = h⁻ⁿ Φ(x)` for all `h` of absolute value one. -/
theorem exists_linearIndependent_equivariant (n : ℤ) :
    ∃ Φ : ℕ → 𝓢(ℂ, ℂ), LinearIndependent ℂ Φ ∧
      ∀ k (h : ℂˣ), ‖(h : ℂ)‖ = 1 → ∀ x, Φ k (x * h) = ((h ^ (-n) : ℂˣ) : ℂ) * Φ k x := by
  have hb : 0 < (1 : ℂ).re := by simp
  have hh (h : ℂˣ) (h1 : ‖(h : ℂ)‖ = 1) : ((h⁻¹ : ℂˣ) : ℂ) = conj (h : ℂ) := by
    rw [Units.val_inv_eq_inv_val, inv_def, normSq_eq_norm_sq, h1]
    simp
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · choose Φ hΦ using fun k => exists_pow_mul_gaussian hb k (k + m)
    have h1 : ∀ k x, Φ k x = (‖x‖ ^ 2 : ℝ) ^ k * (conj x ^ m * cexp (-1 * ‖x‖ ^ 2)) :=
      fun k x => by
        rw [hΦ, pow_add, ← normSq_eq_norm_sq, ← mul_conj, mul_pow]
        ring
    refine ⟨Φ, linearIndependent_norm_sq_pow_mul h1 fun t ht => ?_, fun k h h2 x => ?_⟩
    · rw [conj_ofReal]
      exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 ht.ne')) (exp_ne_zero _)
    · rw [h1, h1, norm_mul, h2, mul_one, map_mul, ← hh h h2, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
      ring
  · choose Φ hΦ using fun k => exists_pow_mul_gaussian hb (k + m) k
    have h1 : ∀ k x, Φ k x = (‖x‖ ^ 2 : ℝ) ^ k * (x ^ m * cexp (-1 * ‖x‖ ^ 2)) :=
      fun k x => by
        rw [hΦ, pow_add, ← normSq_eq_norm_sq, ← mul_conj, mul_pow]
        ring
    refine ⟨Φ, linearIndependent_norm_sq_pow_mul h1 fun t ht => ?_, fun k h h2 x => ?_⟩
    · exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 ht.ne')) (exp_ne_zero _)
    · rw [h1, h1, norm_mul, h2, mul_one, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val]
      ring

end ComplementaryLemmas.Weil

end
