/-
The pairing of a polynomial with the exponential of a quadratic form in the derivatives.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Wick pairing of polynomials

For a matrix `A` on the variables the Wick pairing takes a polynomial to the constant term of
`exp (-½ ∑ A x y ∂_x ∂_y)` applied to it. On a product of variables it is the sum over the ways
of joining the factors in pairs.

## Main definitions

* `MvPolynomial.quadraticOperator A`
* `MvPolynomial.wickPairing A`

## Main results

* `MvPolynomial.constantCoeff_quadraticOperator_pow_prod_X`
* `MvPolynomial.wickPairing_prod_X`
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]

/-- The operator `∑ A x y ∂_x ∂_y` on polynomials. -/
def quadraticOperator (A : σ → σ → K) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  ∑ x, ∑ y, A x y • (pderiv x).toLinearMap ∘ₗ (pderiv y).toLinearMap

/-- The Wick pairing: the constant term of `exp (-½ ∑ A x y ∂_x ∂_y)` applied to a
polynomial. -/
def wickPairing (A : σ → σ → K) : MvPolynomial σ K →ₗ[K] K :=
  (basisMonomials σ K).constr K fun s =>
    ((-2 : K)⁻¹ ^ ((∑ i, s i) / 2) / ((∑ i, s i) / 2).factorial) *
      constantCoeff ((quadraticOperator A ^ ((∑ i, s i) / 2)) (monomial s 1))

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype σ] in
/-- The derivative of a product of variables. -/
theorem pderiv_prod_X [DecidableEq σ] (v : L → σ) (x : σ) :
    pderiv x (∏ l, X (v l) : MvPolynomial σ K) =
      ∑ a : L, if v a = x then ∏ l : {l // l ≠ a}, X (v l) else 0 := by
  have key : ∀ s : Finset L, pderiv x (∏ l ∈ s, X (v l) : MvPolynomial σ K) =
      ∑ a ∈ s, if v a = x then ∏ l ∈ s.erase a, X (v l) else 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih =>
      rw [prod_insert hb, pderiv_mul, ih, sum_insert hb, erase_insert hb, mul_sum]
      congr 1
      · by_cases h : v b = x
        · rw [if_pos h, h, pderiv_X_self, one_mul]
        · rw [if_neg h, pderiv_X_of_ne h, zero_mul]
      · refine sum_congr rfl fun a ha => ?_
        have hab : a ≠ b := fun e => hb (e ▸ ha)
        rw [erase_insert_of_ne hab.symm, prod_insert (fun e => hb (mem_of_mem_erase e)), mul_ite,
          mul_zero]
  rw [key]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact prod_subtype _ (fun l => by simp) _
  · rfl

/-- The ways of joining `L` in `n + 1` ordered pairs are the choices of the first pair and the
ways of joining the rest. -/
def pairingSuccEquiv (n : ℕ) :
    (Fin (n + 1) × Bool ≃ L) ≃
      Σ a : L, Σ b : {l // l ≠ a}, (Fin n × Bool ≃ {l : {l // l ≠ a} // l ≠ b}) where
  toFun e := ⟨e (0, true), ⟨e (0, false), fun h => by simpa using e.injective h⟩,
    { toFun := fun p => ⟨⟨e (p.1.succ, p.2), fun h => by
          simpa [Fin.succ_ne_zero] using e.injective h⟩,
        fun h => by simpa [Fin.succ_ne_zero] using e.injective (congrArg Subtype.val h)⟩
      invFun := fun l => ((e.symm l.1.1).1.pred fun h => by
          rcases hb : (e.symm l.1.1).2
          · exact l.2 (Subtype.ext ((e.symm_apply_eq).1 (Prod.ext h hb)))
          · exact l.1.2 ((e.symm_apply_eq).1 (Prod.ext h hb)), (e.symm l.1.1).2)
      left_inv := fun p => by simp
      right_inv := fun l => by ext; simp }⟩
  invFun q :=
    { toFun := fun p => Fin.cases (bif p.2 then q.1 else q.2.1.1)
        (fun j => (q.2.2 (j, p.2)).1.1) p.1
      invFun := fun l => if ha : l = q.1 then (0, true) else
        if hb : (⟨l, ha⟩ : {l // l ≠ q.1}) = q.2.1 then (0, false) else
          ((q.2.2.symm ⟨⟨l, ha⟩, hb⟩).1.succ, (q.2.2.symm ⟨⟨l, ha⟩, hb⟩).2)
      left_inv := fun ⟨j, b⟩ => by
        cases j using Fin.cases with
        | zero =>
          cases b
          · simp [q.2.1.2]
          · simp
        | succ j => simp [(q.2.2 (j, b)).1.2, (q.2.2 (j, b)).2]
      right_inv := fun l => by
        by_cases ha : l = q.1
        · simp [ha]
        by_cases hb : (⟨l, ha⟩ : {l // l ≠ q.1}) = q.2.1
        · simp [show l = q.2.1.1 from congrArg Subtype.val hb, q.2.1.2]
        · simp [ha, hb] }
  left_inv e := by
    ext ⟨j, b⟩
    cases j using Fin.cases with
    | zero => cases b <;> simp
    | succ j => simp
  right_inv q := by
    obtain ⟨a, b, e⟩ := q
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Equiv.ext fun p => rfl))))

/-- The constant term of the `n`th power of the operator on a product of variables is the sum
over the joinings of the factors in `n` ordered pairs. -/
theorem constantCoeff_quadraticOperator_pow_prod_X (A : σ → σ → K) (n : ℕ) (v : L → σ) :
    constantCoeff ((quadraticOperator A ^ n) (∏ l, X (v l))) =
      ∑ e : Fin n × Bool ≃ L, ∏ j, A (v (e (j, false))) (v (e (j, true))) := by
  classical
  induction n generalizing L with
  | zero =>
    rw [pow_zero, Module.End.one_apply, map_prod]
    rcases isEmpty_or_nonempty L with hL | ⟨⟨l⟩⟩
    · simp [Fintype.card_equiv (Equiv.equivOfIsEmpty (Fin 0 × Bool) L)]
    · have : IsEmpty (Fin 0 × Bool ≃ L) := ⟨fun e => (e.symm l).1.elim0⟩
      simp [prod_eq_zero (mem_univ l)]
  | succ n ih =>
    have hstep : quadraticOperator A (∏ l, X (v l)) = ∑ a : L, ∑ b : {l // l ≠ a},
        A (v b) (v a) • ∏ l : {l : {l // l ≠ a} // l ≠ b}, X (v l.1.1) := by
      have h1 : ∀ x y, pderiv x (pderiv y (∏ l, X (v l) : MvPolynomial σ K)) =
          ∑ a : L, ∑ b : {l // l ≠ a}, if v a = y ∧ v b = x then
            ∏ l : {l : {l // l ≠ a} // l ≠ b}, X (v l.1.1) else 0 := fun x y => by
        rw [pderiv_prod_X v y, map_sum]
        refine sum_congr rfl fun a _ => ?_
        by_cases h : v a = y
        · simp only [h, if_true, true_and, pderiv_prod_X (fun l : {l // l ≠ a} => v l.1) x]
        · simp [h]
      simp only [quadraticOperator, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply]
      change ∑ x, ∑ y, A x y • pderiv x (pderiv y (∏ l, X (v l))) = _
      simp only [h1, smul_sum]
      calc _ = ∑ x, ∑ a : L, ∑ b : {l // l ≠ a}, ∑ y, A x y • (if v a = y ∧ v b = x then
            ∏ l : {l : {l // l ≠ a} // l ≠ b}, X (v l.1.1) else 0) :=
            sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun a _ => sum_comm)
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          simp [ite_and, smul_ite]
    rw [pow_succ, Module.End.mul_apply, hstep]
    simp only [map_sum, map_smul, constantCoeff_smul, smul_eq_mul, ih, mul_sum]
    rw [← (pairingSuccEquiv n).symm.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- The Wick pairing of a product of variables. -/
theorem wickPairing_prod_X (A : σ → σ → K) (v : L → σ) :
    wickPairing A (∏ l, X (v l)) =
      ((-2 : K)⁻¹ ^ (Fintype.card L / 2) / (Fintype.card L / 2).factorial) *
        ∑ e : Fin (Fintype.card L / 2) × Bool ≃ L,
          ∏ j, A (v (e (j, false))) (v (e (j, true))) := by
  classical
  have hm : (∏ l, X (v l) : MvPolynomial σ K) = monomial (∑ l, Finsupp.single (v l) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  have hd : ∑ i, (∑ l, Finsupp.single (v l) 1 : σ →₀ ℕ) i = Fintype.card L := by
    simp only [Finsupp.finsetSum_apply]
    rw [sum_comm]
    simp [Finsupp.single_apply]
  rw [← constantCoeff_quadraticOperator_pow_prod_X, hm]
  have := (basisMonomials σ K).constr_basis K (fun s =>
    ((-2 : K)⁻¹ ^ ((∑ i, s i) / 2) / ((∑ i, s i) / 2).factorial) *
      constantCoeff ((quadraticOperator A ^ ((∑ i, s i) / 2)) (monomial s 1)))
    (∑ l, Finsupp.single (v l) 1)
  rw [coe_basisMonomials, hd] at this
  exact this

end MvPolynomial

end
