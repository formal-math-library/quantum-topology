/-
Polynomial families in an algebra over an infinite field, and those that are homomorphisms.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial families in an algebra

A polynomial with coefficients in an algebra over a field gives a family of elements of the algebra,
with a parameter in the field. Over an infinite field the family determines the polynomial, and if
it turns sums into products then `n!` times its coefficient `n` is the power `n` of its coefficient
one.

## Main results

* `ComplementaryLemmas.PolynomialFamily.eq_of_forall_sum_eq`: the family determines the polynomial.
* `ComplementaryLemmas.PolynomialFamily.factorial_smul_coeff`: the coefficients of a homomorphism.
* `ComplementaryLemmas.PolynomialFamily.exists_sum_eq`: finite sums are polynomial families.
-/

open Polynomial

namespace ComplementaryLemmas.PolynomialFamily

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The value of the family at `t` is the value of the polynomial at the scalar `t`. -/
theorem sum_eq_eval (P : A[X]) (t : k) :
    (P.sum fun n a => t ^ n • a) = P.eval (algebraMap k A t) := by
  rw [eval_eq_sum]
  refine congrArg P.sum (funext fun n => funext fun a => ?_)
  rw [← map_pow, ← Algebra.commutes, Algebra.smul_def]

/-- The value of a product at a scalar is the product of the values. -/
theorem eval_mul_algebraMap (P Q : A[X]) (t : k) :
    (P * Q).eval (algebraMap k A t) = P.eval (algebraMap k A t) * Q.eval (algebraMap k A t) :=
  eval₂_mul_noncomm _ _ fun _ => (Algebra.commutes t _).symm

/-- The value of a linear form on the value of the polynomial at a scalar. -/
theorem exists_polynomial_dual (P : A[X]) (φ : Module.Dual k A) :
    ∃ p : k[X], (∀ n, p.coeff n = φ (P.coeff n)) ∧
      ∀ t : k, p.eval t = φ (P.eval (algebraMap k A t)) := by
  refine ⟨∑ n ∈ P.support, C (φ (P.coeff n)) * X ^ n, fun n => ?_, fun t => ?_⟩
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  · rw [← sum_eq_eval, Polynomial.sum_def, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul, mul_comm]

variable [Infinite k]

/-- A polynomial that vanishes at all scalars is zero. -/
theorem eq_zero_of_forall_eval_eq_zero {P : A[X]} (h : ∀ t : k, P.eval (algebraMap k A t) = 0) :
    P = 0 := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  obtain ⟨p, hp, hp'⟩ := exists_polynomial_dual P φ
  have hp0 : p = 0 := Polynomial.funext fun t => by rw [hp', h, map_zero, eval_zero]
  rw [← hp, hp0, coeff_zero]

/-- **A polynomial family over an infinite field determines its polynomial.** -/
theorem eq_of_forall_sum_eq {P Q : A[X]}
    (h : ∀ t : k, (P.sum fun n a => t ^ n • a) = Q.sum fun n a => t ^ n • a) : P = Q := by
  refine sub_eq_zero.1 (eq_zero_of_forall_eval_eq_zero (k := k) fun t => ?_)
  rw [eval_sub, ← sum_eq_eval, ← sum_eq_eval, h, sub_self]

/-- A polynomial family that turns sums into products solves the differential equation
`P' = P₁ P`. -/
theorem derivative_eq_of_map_add {P : A[X]}
    (h : ∀ s t : k, P.eval (algebraMap k A (s + t)) =
      P.eval (algebraMap k A s) * P.eval (algebraMap k A t)) :
    derivative P = C (P.coeff 1) * P := by
  refine sub_eq_zero.1 (eq_zero_of_forall_eval_eq_zero (k := k) fun t => ?_)
  rw [eval_sub, eval_C_mul, sub_eq_zero, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  obtain ⟨p, hp, hp'⟩ := exists_polynomial_dual P φ
  obtain ⟨q, hq, hq'⟩ := exists_polynomial_dual P
    (φ ∘ₗ LinearMap.mulRight k (P.eval (algebraMap k A t)))
  have hpq : taylor t p = q := Polynomial.funext fun s => by
    rw [taylor_eval, hp', hq', h]
    rfl
  have h1 := congrArg (fun r : k[X] => r.coeff 1) hpq
  simp only [taylor_coeff_one, hq] at h1
  refine Eq.trans ?_ h1
  obtain ⟨r, hr, hr'⟩ := exists_polynomial_dual (derivative P) φ
  rw [← hr']
  congr 1
  ext n
  rw [hr, coeff_derivative, coeff_derivative, hp, ← Nat.cast_succ, ← Nat.cast_succ,
    mul_comm, ← Nat.cast_comm, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

/-- **The coefficients of a polynomial homomorphism from the additive group**: `n!` times the
coefficient `n` is the power `n` of the coefficient one. -/
theorem factorial_smul_coeff {P : A[X]}
    (h : ∀ s t : k, P.eval (algebraMap k A (s + t)) =
      P.eval (algebraMap k A s) * P.eval (algebraMap k A t))
    (h0 : P.eval (algebraMap k A 0) = 1) (n : ℕ) : n.factorial • P.coeff n = P.coeff 1 ^ n := by
  induction n with
  | zero =>
    rw [map_zero, ← coeff_zero_eq_eval_zero] at h0
    rw [h0, Nat.factorial_zero, one_smul, pow_zero]
  | succ n ih =>
    have h1 := congrArg (fun r : A[X] => r.coeff n) (derivative_eq_of_map_add h)
    simp only [coeff_derivative, coeff_C_mul] at h1
    rw [Nat.factorial_succ, mul_comm, mul_smul, nsmul_eq_mul (n + 1), Nat.cast_comm, Nat.cast_succ,
      h1, ← mul_smul_comm, ih, pow_succ']

omit [Infinite k] in
/-- A finite sum `∑ tⁿ aₙ` is a polynomial family. -/
theorem exists_sum_eq (N : ℕ) (a : ℕ → A) :
    ∃ P : A[X], (∀ n < N, P.coeff n = a n) ∧
      ∀ t : k, (P.sum fun n b => t ^ n • b) = ∑ n ∈ Finset.range N, t ^ n • a n := by
  refine ⟨∑ n ∈ Finset.range N, C (a n) * X ^ n, fun n hn => ?_, fun t => ?_⟩
  · rw [finsetSum_coeff]
    simp [coeff_C_mul, coeff_X_pow, hn]
  · rw [sum_eq_eval, eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [eval_mul_X_pow, eval_C, ← map_pow, ← Algebra.commutes, Algebra.smul_def]

omit [Infinite k] in
/-- A truncated exponential `∑ tⁿ / n! xⁿ` is a polynomial family with the derivative `x` at zero. -/
theorem exists_sum_eq_of_forall_eq_exp {N : ℕ} (hN : 1 < N) {g : k → A} {x : A}
    (h : ∀ t, g t = ∑ n ∈ Finset.range N, (t ^ n / n.factorial) • x ^ n) :
    ∃ P : A[X], P.coeff 1 = x ∧ ∀ t, g t = P.sum fun n a => t ^ n • a := by
  obtain ⟨P, hP, hP'⟩ := exists_sum_eq (k := k) N fun n => (n.factorial : k)⁻¹ • x ^ n
  refine ⟨P, by simp [hP 1 hN], fun t => ?_⟩
  rw [h, hP']
  exact Finset.sum_congr rfl fun n _ => by rw [smul_smul, div_eq_mul_inv]

omit [Infinite k] in
/-- If `f` and `g` are polynomial families with value one at zero, then so is the family of operators
`x ↦ f(t) x g(t)`, with the derivative `x ↦ f'(0) x + x g'(0)` at zero. -/
theorem exists_mul_mul_eq (P Q : A[X]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) :
    ∃ R : (Module.End k A)[X], (∀ x, R.coeff 1 x = P.coeff 1 * x + x * Q.coeff 1) ∧
      ∀ (t : k) (x : A), (R.sum fun n B => t ^ n • B) x =
        (P.sum fun n a => t ^ n • a) * x * Q.sum fun n a => t ^ n • a := by
  refine ⟨(∑ i ∈ P.support, C (LinearMap.mulLeft k (P.coeff i)) * X ^ i) *
    ∑ j ∈ Q.support, C (LinearMap.mulRight k (Q.coeff j)) * X ^ j, fun x => ?_, fun t x => ?_⟩
  · have hl : ∀ n, (∑ i ∈ P.support, C (LinearMap.mulLeft k (P.coeff i)) * X ^ i).coeff n =
        LinearMap.mulLeft k (P.coeff n) := fun n => by
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.1 h, LinearMap.mulLeft_zero_eq_zero]
    have hr : ∀ n, (∑ i ∈ Q.support, C (LinearMap.mulRight k (Q.coeff i)) * X ^ i).coeff n =
        LinearMap.mulRight k (Q.coeff n) := fun n => by
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [notMem_support_iff.1 h, LinearMap.mulRight_zero_eq_zero]
    rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
    simp only [hl, hr, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hP, one_mul,
      Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
      Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, hQ, mul_one]
    rw [add_comm]
  · rw [sum_eq_eval, eval_mul_algebraMap]
    simp only [eval_finsetSum, eval_mul_X_pow, eval_C, ← map_pow, Module.End.mul_apply,
      LinearMap.sum_apply, Module.algebraMap_end_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end ComplementaryLemmas.PolynomialFamily
