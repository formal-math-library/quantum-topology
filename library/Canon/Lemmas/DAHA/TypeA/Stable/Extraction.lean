/-
The form of a superpolynomial, read off from the coefficients of the powers of `a`.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Extraction of the superpolynomial form

A polynomial in `a` whose coefficients are integer Laurent polynomials in `q` and `t = v²`, with
the constant one a polynomial with constant term `1` and the others divisible by `q`, has the
shape `HD₀(q, t) + (-a) t^(-e) HD₁(q, t, -a)` for integer polynomials `HD₀` and `HD₁`.

## Main results

* `DAHA.TypeA.exists_superpolynomial_form`: the two polynomials and the power of `t`.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K]

/-- A polynomial in `a` with coefficients `∑ z q^i t^j`, `i ≥ 0`, has the form
`HD₀ + (-a) t^(-e) HD₁(-a)`, with `HD₀(0, 0) = 1` if the constant coefficient has no negative
power of `t` and constant term `1`. -/
theorem exists_superpolynomial_form {q v : Kˣ} (Z : Polynomial K) (k : ℕ → (ℤ × ℤ →₀ ℤ))
    (hZ : ∀ i, Z.coeff i =
      (k i).sum fun p z => (z : K) * ((q ^ p.1 * v ^ (2 * p.2) : Kˣ) : K))
    (hfin : ∀ i, Z.natDegree < i → k i = 0) (hq : ∀ i p, k i p ≠ 0 → 0 ≤ p.1)
    (hq0 : ∀ i j, k i (0, j) = if i = 0 ∧ j = 0 then 1 else 0)
    (ht : ∀ p, k 0 p ≠ 0 → 0 ≤ p.2) :
    ∃ (HD0 : MvPolynomial (Fin 2) ℤ) (HD1 : MvPolynomial (Fin 3) ℤ) (e : ℕ),
      coeff 0 HD0 = 1 ∧ ∀ x : K, Z.eval x =
        eval₂ (Int.castRingHom K) ![(q : K), (v : K) ^ 2] HD0 +
          -x * (((v : K) ^ 2) ^ e)⁻¹ *
            eval₂ (Int.castRingHom K) ![(q : K), (v : K) ^ 2, -x] HD1 := by
  classical
  set N := Z.natDegree
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ i p, k i p ≠ 0 → 0 ≤ p.2 + e := by
    refine ⟨(Finset.range (N + 1)).sup fun i => (k i).support.sup fun p => (-p.2).toNat,
      fun i p hp => ?_⟩
    have hi : i ∈ Finset.range (N + 1) := Finset.mem_range.2 <| Nat.lt_succ_of_le <|
      not_lt.1 fun hlt => hp (by simp [hfin i hlt])
    have h := le_trans (Finset.le_sup (f := fun p : ℤ × ℤ => (-p.2).toNat)
        (Finsupp.mem_support_iff.2 hp))
      (Finset.le_sup (f := fun i => (k i).support.sup fun p => (-p.2).toNat) hi)
    omega
  refine ⟨(k 0).sum fun p z =>
      monomial (Finsupp.single 0 p.1.toNat + Finsupp.single 1 p.2.toNat) z,
    ∑ i ∈ Finset.range N, (k (i + 1)).sum fun p z =>
      monomial (Finsupp.single 0 p.1.toNat + Finsupp.single 1 (p.2 + e).toNat +
        Finsupp.single 2 i) ((-1) ^ (i + 1) * z), e, ?_, fun x => ?_⟩
  · have h1 : k 0 (0, 0) = 1 := by simpa using hq0 0 0
    rw [Finsupp.sum, coeff_sum, Finset.sum_eq_single (0, 0)]
    · simp [h1]
    · intro p hp hne
      rw [coeff_monomial, if_neg]
      intro h
      have hp' := Finsupp.mem_support_iff.1 hp
      have ha := congrArg (fun d => d 0) h
      have hb := congrArg (fun d => d 1) h
      simp at ha hb
      exact hne (Prod.ext (le_antisymm ha (hq 0 p hp')) (le_antisymm hb (ht p hp')))
    · simp [h1]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', add_comm]
  congr 1
  · rw [hZ, pow_zero, mul_one, Finsupp.sum, Finsupp.sum, eval₂_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finsupp.mem_support_iff.1 hp
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hq 0 p hp')
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (ht p hp')
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [ha, hb, zpow_mul]
  · rw [eval₂_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZ, Finsupp.sum, Finsupp.sum, eval₂_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finsupp.mem_support_iff.1 hp
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hq _ p hp')
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (he _ p hp')
    have hb : p.2 = (m : ℤ) - e := by omega
    have hv : (v : K) ≠ 0 := v.ne_zero
    have hsign : ((-1 : K) ^ i) * (-1) ^ i = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [ha, hm, hb, zpow_mul, zpow_sub₀ (zpow_ne_zero _ hv), zpow_natCast, zpow_natCast,
      zpow_natCast]
    simp only [pow_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    simp
    field_simp
    rw [neg_pow x i]
    linear_combination (-((k (i + 1) p : ℤ) : K) * x * x ^ i) * hsign

end DAHA.TypeA
