/-
Polynomials with natural coefficients are determined by one value.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Kronecker's points

A polynomial with natural coefficients whose coefficients and exponents are bounded is determined
by its value at one point, whose coordinates are high powers of one number.

## Main results

* `Polynomial.eq_of_eval_eq_of_coeff_lt`: the value at `b`, if the coefficients are below `b`;
* `MvPolynomial.eq_of_eval_pow_eq`: the value where the unknown `i` is `b ^ d ^ i`, if the exponents
  are below `d` and the sum of the coefficients is below `b`.
-/

open Polynomial

/-- A polynomial with natural coefficients below `b` is determined by its value at `b`. -/
theorem Polynomial.eq_of_eval_eq_of_coeff_lt {b : ℕ} {p q : ℕ[X]} (hp : ∀ i, p.coeff i < b)
    (hq : ∀ i, q.coeff i < b) (h : p.eval b = q.eval b) : p = q := by
  induction hn : p.natDegree + q.natDegree using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
  have hdiv (r : ℕ[X]) : r.eval b = b * r.divX.eval b + r.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add r]
    simp [mul_comm]
  rw [hdiv p, hdiv q] at h
  have h0 : p.coeff 0 = q.coeff 0 := by
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using
      congrArg (· % b) h
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · rw [eq_C_of_natDegree_eq_zero (p := p) (by omega),
      eq_C_of_natDegree_eq_zero (p := q) (by omega), h0]
  · rw [← divX_mul_X_add p, ← divX_mul_X_add q, h0,
      ih (p.divX.natDegree + q.divX.natDegree)
        (by simp only [natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun i ↦ by simpa [coeff_divX] using hp (i + 1))
        (fun i ↦ by simpa [coeff_divX] using hq (i + 1))
        (Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt (hp 0))
          (Nat.add_right_cancel (h.trans (by rw [h0])))) rfl]

namespace MvPolynomial

/-- Exponents below `d` are determined by the number whose digits they are. -/
private theorem eq_of_sum_mul_pow_eq {d : ℕ} {v w : ℕ →₀ ℕ} (hv : ∀ i, v i < d)
    (hw : ∀ i, w i < d) (h : (v.sum fun i e ↦ e * d ^ i) = w.sum fun i e ↦ e * d ^ i) : v = w := by
  have hc (u : ℕ →₀ ℕ) (j : ℕ) : (u.sum fun i e ↦ Polynomial.monomial i e).coeff j = u j := by
    simp [Finsupp.sum, Polynomial.coeff_monomial, eq_comm]
  have he (u : ℕ →₀ ℕ) :
      (u.sum fun i e ↦ Polynomial.monomial i e).eval d = u.sum fun i e ↦ e * d ^ i := by
    simp [Finsupp.sum, eval_finsetSum]
  ext j
  rw [← hc v, Polynomial.eq_of_eval_eq_of_coeff_lt (fun i ↦ (hc v i).trans_lt (hv i))
    (fun i ↦ (hc w i).trans_lt (hw i)) ((he v).trans (h.trans (he w).symm)), hc w]

/-- Two polynomials with natural coefficients, all exponents below `d` and the sum of the
coefficients below `b`, are equal if they have the same value where the unknown `i` is
`b ^ d ^ i`. -/
theorem eq_of_eval_pow_eq {b d : ℕ} {p q : MvPolynomial ℕ ℕ} (hp : ∀ v ∈ p.support, ∀ i, v i < d)
    (hq : ∀ v ∈ q.support, ∀ i, v i < d) (hpb : eval 1 p < b) (hqb : eval 1 q < b)
    (h : eval (fun i ↦ b ^ d ^ i) p = eval (fun i ↦ b ^ d ^ i) q) : p = q := by
  let f : MvPolynomial ℕ ℕ →ₐ[ℕ] ℕ[X] := aeval fun i ↦ .X ^ d ^ i
  have hf (r : MvPolynomial ℕ ℕ) :
      f r = ∑ v ∈ r.support, Polynomial.monomial (v.sum fun i e ↦ e * d ^ i) (r.coeff v) := by
    simp only [f, aeval_def, eval₂_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    simp [← pow_mul, mul_comm]
  have he (r : MvPolynomial ℕ ℕ) (c : ℕ) : (f r).eval c = eval (fun i ↦ c ^ d ^ i) r := by
    simp [hf, eval_eq, eval_finsetSum, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm]
  have hlt (r : MvPolynomial ℕ ℕ) (hr : eval 1 r < b) (i : ℕ) : (f r).coeff i < b := by
    have h1 : (f r).eval 1 = eval 1 r := (he r 1).trans (by simp only [one_pow]; rfl)
    refine lt_of_le_of_lt ?_ (h1.trans_lt hr)
    rw [eval_eq_sum, Polynomial.sum]
    by_cases hi : i ∈ (f r).support
    · simpa using Finset.single_le_sum (f := fun i ↦ (f r).coeff i) (fun _ _ ↦ Nat.zero_le _) hi
    · simp [Polynomial.notMem_support_iff.mp hi]
  have hcoeff (r : MvPolynomial ℕ ℕ) (hr : ∀ v ∈ r.support, ∀ i, v i < d) (v : ℕ →₀ ℕ)
      (hv : ∀ i, v i < d) : (f r).coeff (v.sum fun i e ↦ e * d ^ i) = r.coeff v := by
    rw [hf, finsetSum_coeff, Finset.sum_eq_single v]
    · simp
    · intro w hw hne
      rw [Polynomial.coeff_monomial, if_neg fun he ↦ hne (eq_of_sum_mul_pow_eq (hr w hw) hv he)]
    · intro hv'
      simp [notMem_support_iff.mp hv']
  have hpq : f p = f q :=
    Polynomial.eq_of_eval_eq_of_coeff_lt (hlt p hpb) (hlt q hqb) (by rw [he, he, h])
  ext v
  by_cases hv : ∀ i, v i < d
  · rw [← hcoeff p hp v hv, hpq, hcoeff q hq v hv]
  · rw [notMem_support_iff.mp fun h ↦ hv (hp v h), notMem_support_iff.mp fun h ↦ hv (hq v h)]

end MvPolynomial

