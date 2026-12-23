/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/MvPolynomial/PDeriv.lean
  Copyright (c) 2017 Johannes Hölzl. Authors: Shing Tak Lam, Yury Kudryashov
-/
/-
Constant coefficient differential operators on polynomials.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp

/-!
# Differential operators with constant coefficients on polynomials

A polynomial `q` acts on polynomials as `q(∂)`, the variable `X i` as `∂ / ∂ X i`.  Taylor's
formula writes a translation by `a` as the exponential of the derivative in the direction `a`.

## Main definitions and results

* `MvPolynomial.diffOperator`
* `MvPolynomial.coeff_diffOperator_monomial`
* `MvPolynomial.taylorShift`, `MvPolynomial.taylorShift_eq_sum`
* `MvPolynomial.linearSubstitution`, `MvPolynomial.diffOperator_linearSubstitution`
* `MvPolynomial.diffOperator_linearSubstitution_mul`
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ τ : Type*} {R : Type*} [CommRing R]

/-- The partial derivatives commute. -/
theorem pderiv_pderiv_swap (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hp, Pi.single_apply]
    split_ifs <;> simp <;> ring

/-- The operator `q(∂)` of a polynomial `q`. -/
def diffOperator : MvPolynomial σ R →ₐ[R] Module.End R (MvPolynomial σ R) :=
  haveI : IsMulCommutative (Algebra.adjoin R
      (Set.range fun i : σ => ((pderiv i).toLinearMap : Module.End R (MvPolynomial σ R)))) :=
    Algebra.isMulCommutative_adjoin R (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact LinearMap.ext fun p => pderiv_pderiv_swap i j p)
  open scoped IsMulCommutative in
  (Subalgebra.val _).comp (aeval fun i =>
    (⟨(pderiv i).toLinearMap, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin R
      (Set.range fun i : σ => ((pderiv i).toLinearMap : Module.End R (MvPolynomial σ R)))))

/-- A variable acts as the derivative by it. -/
@[simp]
theorem diffOperator_X (i : σ) (p : MvPolynomial σ R) : diffOperator (X i) p = pderiv i p := by
  simp [diffOperator]

/-- A constant acts by multiplication. -/
@[simp]
theorem diffOperator_C (r : R) (p : MvPolynomial σ R) : diffOperator (C r) p = C r * p := by
  rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, smul_eq_C_mul, algebraMap_eq]

/-- A product acts as the composite. -/
theorem diffOperator_mul (q q' p : MvPolynomial σ R) :
    diffOperator (q * q') p = diffOperator q (diffOperator q' p) := by
  rw [map_mul]
  rfl

/-- The coefficients of the image under a monomial operator. -/
theorem coeff_diffOperator_monomial (u e : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) :
    (diffOperator (monomial u r) p).coeff e =
      r * (((u.prod fun i k => (e i + 1).ascFactorial k : ℕ)) : R) * p.coeff (e + u) := by
  classical
  induction u using Finsupp.induction generalizing e p r with
  | zero => simp [← C_apply]
  | single_add i k u hi hk ih =>
    clear hi hk
    induction k generalizing e with
    | zero => simpa using ih e r p
    | succ k ihk =>
      rw [show Finsupp.single i (k + 1) + u = Finsupp.single i 1 + (Finsupp.single i k + u) by
          rw [← add_assoc, ← Finsupp.single_add, add_comm 1 k],
        show monomial (Finsupp.single i 1 + (Finsupp.single i k + u)) r =
          X i * monomial (Finsupp.single i k + u) r by rw [X, monomial_mul, one_mul],
        diffOperator_mul, diffOperator_X, coeff_pderiv, ihk]
      have hprod : (Finsupp.single i 1 + (Finsupp.single i k + u)).prod
            (fun j l => (e j + 1).ascFactorial l) =
          (e i + 1) * (Finsupp.single i k + u).prod
            (fun j l => ((e + Finsupp.single i 1 : σ →₀ ℕ) j + 1).ascFactorial l) := by
        set v := Finsupp.single i k + u
        set s := insert i v.support
        have hs : v.support ⊆ s := subset_insert _ _
        have hs' : (Finsupp.single i 1 + v).support ⊆ s := fun j hj => by
          rcases eq_or_ne j i with rfl | hj'
          · exact mem_insert_self _ _
          · refine mem_insert_of_mem (Finsupp.mem_support_iff.2 ?_)
            simpa [Finsupp.single_apply, hj'.symm] using hj
        rw [Finsupp.prod_of_support_subset _ hs _ (fun j _ => Nat.ascFactorial_zero _),
          Finsupp.prod_of_support_subset _ hs' _ (fun j _ => Nat.ascFactorial_zero _),
          ← mul_prod_erase s _ (mem_insert_self i _), ← mul_prod_erase s _ (mem_insert_self i _),
          ← mul_assoc]
        congr 1
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          rw [add_comm 1 (v i), Nat.ascFactorial_succ]
          exact (Nat.succ_ascFactorial _ _).symm
        · refine prod_congr rfl fun j hj => ?_
          simp [(mem_erase.1 hj).1]
      rw [hprod, add_assoc]
      push_cast
      ring

/-- The coefficients of the image under an operator. -/
theorem coeff_diffOperator (q p : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (diffOperator q p).coeff e = ∑ u ∈ q.support,
      q.coeff u * (((u.prod fun i k => (e i + 1).ascFactorial k : ℕ)) : R) * p.coeff (e + u) := by
  conv_lhs => rw [q.as_sum, map_sum, LinearMap.sum_apply, coeff_sum]
  exact sum_congr rfl fun u _ => coeff_diffOperator_monomial u e _ p

/-- A homogeneous operator lowers the degrees of the monomials by its degree. -/
theorem exists_coeff_ne_zero_of_diffOperator {q p : MvPolynomial σ R} {k : ℕ}
    (hq : q.IsHomogeneous k) {e : σ →₀ ℕ} (he : (diffOperator q p).coeff e ≠ 0) :
    ∃ e', p.coeff e' ≠ 0 ∧ e'.degree = e.degree + k := by
  rw [coeff_diffOperator] at he
  obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨e + u, right_ne_zero_of_mul hne, ?_⟩
  rw [map_add, ← hq (mem_support_iff.1 hu), Finsupp.degree_eq_weight_one, Pi.one_def]

/-- The derivatives after renaming the variables. -/
theorem pderiv_rename_apply (f : σ ≃ τ) (i : σ) (p : MvPolynomial σ R) :
    pderiv (f i) (rename f p) = rename f (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, pderiv_X, Pi.single_apply, apply_ite (rename f)]

/-- Operators commute with renaming the variables. -/
theorem rename_diffOperator (f : σ ≃ τ) (q p : MvPolynomial σ R) :
    rename f (diffOperator q p) = diffOperator (rename f q) (rename f p) := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r => simp
  | add q q' hq hq' => simp [hq, hq']
  | mul_X q i hq => simp [hq, pderiv_rename_apply]

/-- The substitution of linear forms for the variables. -/
def linearSubstitution [Fintype τ] (h : σ → τ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => ∑ j, C (h i j) * X j

/-- The chain rule for a linear substitution. -/
theorem pderiv_linearSubstitution [Fintype σ] [Fintype τ] (h : σ → τ → R) (j : τ)
    (p : MvPolynomial σ R) :
    pderiv j (linearSubstitution h p) =
      linearSubstitution h (∑ i, C (h i j) * pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearSubstitution]
  | add p q hp hq => simp [hp, hq, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    have hX : pderiv j (linearSubstitution h (X k)) = C (h k j) := by
      simp [linearSubstitution, pderiv_X, Pi.single_apply]
    rw [map_mul, pderiv_mul, hp, hX]
    simp only [pderiv_mul, pderiv_X, mul_add, sum_add_distrib, map_add, ← mul_assoc, ← sum_mul,
      map_mul]
    congr 1
    simp [Pi.single_apply, linearSubstitution, mul_comm]

/-- An operator in substituted variables on a substituted polynomial. -/
theorem diffOperator_linearSubstitution [Fintype σ] [Fintype τ] (v h : σ → τ → R)
    (q p : MvPolynomial σ R) :
    diffOperator (linearSubstitution v q) (linearSubstitution h p) =
      linearSubstitution h
        (diffOperator (linearSubstitution (fun i k => ∑ j, v i j * h k j) q) p) := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r => simp [linearSubstitution]
  | add q q' hq hq' => simp [hq, hq']
  | mul_X q i hq =>
    rw [map_mul, diffOperator_mul, map_mul, diffOperator_mul]
    have hX : diffOperator (linearSubstitution v (X i)) (linearSubstitution h p) =
        linearSubstitution h
          (diffOperator (linearSubstitution (fun i k => ∑ j, v i j * h k j) (X i)) p) := by
      simp only [linearSubstitution, aeval_X, map_sum, LinearMap.sum_apply, diffOperator_mul,
        diffOperator_C, diffOperator_X]
      simp only [← linearSubstitution.eq_def, pderiv_linearSubstitution, map_sum, map_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by
        simp [linearSubstitution]; ring
    rw [hX, hq]

/-- An operator that is shifted by a multiple of a killing sum of variables acts the same way. -/
theorem diffOperator_linearSubstitution_add [Fintype σ] [DecidableEq σ] (w : σ → R)
    (q p : MvPolynomial σ R) (hp : diffOperator (∑ k, X k) p = 0) :
    diffOperator (linearSubstitution (fun i k => (if i = k then 1 else 0) + w i) q) p =
      diffOperator q p := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C r => simp [linearSubstitution]
  | add q q' hq hq' => simp [hq p hp, hq' p hp]
  | mul_X q i hq =>
    have hi : diffOperator (∑ k, X k) (pderiv i p) = 0 := by
      rw [← diffOperator_X, ← diffOperator_mul, mul_comm, diffOperator_mul, hp, map_zero]
    have hX : linearSubstitution (fun i k => (if i = k then 1 else 0) + w i) (X i) =
        X i + C (w i) * ∑ k, X k := by
      simp [linearSubstitution, add_mul, sum_add_distrib, mul_sum, apply_ite C, ite_mul]
    rw [map_mul, diffOperator_mul, diffOperator_mul, hX, map_add, LinearMap.add_apply,
      diffOperator_mul (C (w i)), hp, map_zero, add_zero, diffOperator_X, hq _ hi]

/-- A factor without the variables of the substituted forms comes out of the operator. -/
theorem diffOperator_linearSubstitution_mul [Fintype τ] (v : σ → τ → R) (q : MvPolynomial σ R)
    (p : MvPolynomial τ R) {r : MvPolynomial τ R} (h : ∀ i j, v i j ≠ 0 → pderiv j r = 0) :
    diffOperator (linearSubstitution v q) (p * r) =
      diffOperator (linearSubstitution v q) p * r := by
  induction q using MvPolynomial.induction_on generalizing p with
  | C a => simp [linearSubstitution]
  | add q q' hq hq' => simp [hq, hq', add_mul]
  | mul_X q i hq =>
    have hX : ∀ p, diffOperator (linearSubstitution v (X i)) (p * r) =
        diffOperator (linearSubstitution v (X i)) p * r := fun p => by
      simp only [linearSubstitution, aeval_X, map_sum, LinearMap.sum_apply, diffOperator_mul,
        diffOperator_C, diffOperator_X, sum_mul, pderiv_mul]
      refine sum_congr rfl fun j _ => ?_
      rcases eq_or_ne (v i j) 0 with h0 | h0
      · simp [h0]
      · rw [h i j h0, mul_zero, add_zero, mul_assoc]
    rw [map_mul (linearSubstitution v), diffOperator_mul, diffOperator_mul, hX, hq]

/-- The linear form with coefficients `a`. -/
def linearForm [Fintype σ] (a : σ → R) : MvPolynomial σ R :=
  ∑ i, C (a i) * X i

/-- The derivative in the direction `a`. -/
def dirDeriv [Fintype σ] (a : σ → R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ i, a i • pderiv i

/-- The derivative in a direction is a combination of partial derivatives. -/
theorem dirDeriv_apply [Fintype σ] (a : σ → R) (p : MvPolynomial σ R) :
    dirDeriv a p = ∑ i, C (a i) * pderiv i p := by
  rw [dirDeriv, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [smul_eq_C_mul]

/-- A linear form acts as the derivative in its direction. -/
theorem diffOperator_linearForm [Fintype σ] (a : σ → R) (p : MvPolynomial σ R) :
    diffOperator (linearForm a) p = dirDeriv a p := by
  rw [linearForm, dirDeriv_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [diffOperator_mul, diffOperator_C, diffOperator_X]

/-- The derivative of a variable in a direction. -/
theorem dirDeriv_X [Fintype σ] (a : σ → R) (i : σ) : dirDeriv a (X i) = C (a i) := by
  classical
  rw [dirDeriv_apply, sum_eq_single i (fun j _ hj => by simp [pderiv_X_of_ne hj.symm])
    (by simp), pderiv_X_self, mul_one]

/-- The translation of the variables by `a`. -/
def taylorShift (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i + C (a i)

/-- The translation of a variable. -/
@[simp]
theorem taylorShift_X (a : σ → R) (i : σ) : taylorShift a (X i) = X i + C (a i) :=
  aeval_X _ i

/-- Translations fix constants. -/
@[simp]
theorem taylorShift_C (a : σ → R) (r : R) : taylorShift a (C r) = C r :=
  aeval_C _ r

/-- A power of the derivative in a direction on a product with a variable. -/
theorem dirDeriv_pow_X_mul [Fintype σ] (a : σ → R) (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    ((dirDeriv a).toLinearMap ^ (k + 1)) (X i * p) =
      X i * ((dirDeriv a).toLinearMap ^ (k + 1)) p +
        C (((k + 1 : ℕ) : R) * a i) * ((dirDeriv a).toLinearMap ^ k) p := by
  induction k generalizing p with
  | zero => simp [Derivation.leibniz, dirDeriv_X, mul_comm, add_comm]
  | succ k ih =>
    rw [pow_succ' _ (k + 1), Module.End.mul_apply, ih, map_add, Module.End.mul_apply,
      pow_succ' _ k, Module.End.mul_apply]
    simp only [Derivation.coeFn_coe, Derivation.leibniz, dirDeriv_X, derivation_C, smul_eq_mul,
      add_zero, mul_zero]
    push_cast
    simp only [map_mul, map_add, map_one]
    ring

/-- **Taylor's formula** for a translation. -/
theorem taylorShift_eq_sum {K : Type*} [Field K] [CharZero K] [Fintype σ] (a : σ → K)
    (p : MvPolynomial σ K) {B : ℕ} (hB : p.totalDegree < B) :
    taylorShift a p = ∑ k ∈ range B, C ((k.factorial : K)⁻¹) *
      diffOperator (linearForm a ^ k) p := by
  classical
  have hop : ∀ k : ℕ, ∀ q : MvPolynomial σ K,
      diffOperator (linearForm a ^ k) q = ((dirDeriv a).toLinearMap ^ k) q := fun k q => by
    rw [map_pow]
    congr 2
    exact LinearMap.ext fun x => diffOperator_linearForm a x
  simp only [hop]
  suffices key : ∀ n, ∀ e : σ →₀ ℕ, e.degree = n → ∀ B, n < B →
      taylorShift a (monomial e (1 : K)) = ∑ k ∈ range B, C ((k.factorial : K)⁻¹) *
        ((dirDeriv a).toLinearMap ^ k) (monomial e 1) by
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    simp only [map_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    have h1 : monomial e (p.coeff e) = p.coeff e • monomial e (1 : K) := by simp [smul_monomial]
    rw [h1, map_smul, key _ e rfl B ((le_totalDegree he).trans_lt hB), smul_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, mul_smul_comm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e he B hB
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  rcases eq_or_ne e 0 with rfl | h0
  · rw [sum_range_succ', ← C_apply, taylorShift_C, sum_eq_zero fun k _ => ?_]
    · simp
    · rw [pow_succ, Module.End.mul_apply]
      simp
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
  obtain ⟨e', rfl⟩ : ∃ e', e = Finsupp.single i 1 + e' :=
    ⟨e - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)))).symm⟩
  rw [map_add, Finsupp.degree_single] at he
  have hX : monomial (Finsupp.single i 1 + e') (1 : K) = X i * monomial e' 1 := by
    rw [X, monomial_mul, one_mul]
  rw [hX, map_mul, taylorShift_X, sum_range_succ', pow_zero, Module.End.one_apply, add_mul]
  conv_lhs => arg 1; rw [ih _ (by omega) e' rfl (B + 1) (by omega), sum_range_succ']
  conv_lhs => arg 2; rw [ih _ (by omega) e' rfl B (by omega)]
  rw [pow_zero, Module.End.one_apply]
  simp only [dirDeriv_pow_X_mul, mul_add, sum_add_distrib, mul_sum]
  have hsecond : ∀ k, C ((((k + 1).factorial : ℕ) : K)⁻¹) * (C (((k + 1 : ℕ) : K) * a i) *
      ((dirDeriv a).toLinearMap ^ k) (monomial e' 1)) =
        C (a i) * (C ((k.factorial : K)⁻¹) * ((dirDeriv a).toLinearMap ^ k) (monomial e' 1)) :=
    fun k => by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      rw [Nat.factorial_succ]
      have h1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      push_cast at h1 ⊢
      field_simp
  simp only [hsecond]
  have hc : ∀ x y z : MvPolynomial σ K, x * (y * z) = y * (x * z) := fun x y z => by ring
  simp only [hc (X i)]
  ring

end MvPolynomial

end
