/-
The recursions of a sequence are the elements of its recursion ideal.
-/
import Canon.QHolonomic.RecursionPolynomial
import Canon.Lemmas.QHolonomic.Relations
import Canon.Lemmas.QHolonomic.Action
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

/-!
# Recursions and operators

The page lets two operators act on a sequence `f`, the multiplication `Q` by `q ^ n` and the
shift `E`, takes the algebra that they generate and calls the operators that kill `f` its recursion
ideal. `QHolonomic.IsRecursion` speaks of polynomials `∑ α_i(Q) E ^ i` only, with `Q` on the left.
Nothing is lost:

* `Checks.RecursionOperators.isRecursion_iff_sum_apply_eq_zero`: a recursion of `f` is a polynomial
  whose operator kills `f`;
* `Checks.RecursionOperators.exists_linearEquiv`: each element of the `q`-Weyl algebra is the
  operator of exactly one polynomial, and it lies in the recursion ideal of `f` exactly when the
  polynomial is a recursion of `f`;
* `Checks.RecursionOperators.recursionIdeal_ne_bot_iff`: the ideal is not zero, and so `f` is
  `q`-holonomic, exactly when `f` has a recursion that is not the zero polynomial.
-/

noncomputable section

namespace Checks.RecursionOperators

open Polynomial QHolonomic QHolonomic.QWeylAlgebra Module

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- For the operators `(Q f) n = q ^ n f n` and `(E f) n = f (n + 1)` of the page, `α` is a
recursion of `f` exactly when the operator `∑ α_i(Q) E ^ i` kills `f`. -/
theorem isRecursion_iff_sum_apply_eq_zero {q : R} {Qop Eop : Module.End R (ℕ → M)}
    (hQ : ∀ f n, Qop f n = q ^ n • f n) (hE : ∀ f n, Eop f n = f (n + 1)) (f : ℕ → M)
    (α : R[X][X]) :
    IsRecursion q f α ↔ (α.sum fun i c => aeval Qop c * Eop ^ i) f = 0 := by
  have hEpow : ∀ (i : ℕ) (g : ℕ → M) (n : ℕ), (Eop ^ i) g n = g (n + i) := fun i => by
    induction i with
    | zero => exact fun g n => rfl
    | succ i ih =>
      intro g n
      rw [pow_succ, Module.End.mul_apply, ih, hE, add_assoc]
  have hQpow : ∀ (k : ℕ) (g : ℕ → M) (n : ℕ), (Qop ^ k) g n = (q ^ n) ^ k • g n := fun k => by
    induction k with
    | zero => exact fun g n => by rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      intro g n
      rw [pow_succ, Module.End.mul_apply, ih, hQ, smul_smul, ← pow_succ]
  have hQc : ∀ (c : R[X]) (g : ℕ → M) (n : ℕ), aeval Qop c g n = c.eval (q ^ n) • g n := fun c => by
    induction c using Polynomial.induction_on' with
    | add p r hp hr =>
      intro g n
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hr, eval_add, add_smul]
    | monomial k a =>
      intro g n
      rw [aeval_monomial, Module.End.mul_apply, eval_monomial, Module.algebraMap_end_apply,
        Pi.smul_apply, hQpow, smul_smul]
  rw [funext_iff]
  refine forall_congr' fun n => ?_
  rw [sum_def, sum_def, LinearMap.sum_apply, Finset.sum_apply, Pi.zero_apply]
  refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Module.End.mul_apply, hQc, hEpow]

/-- Each element of the `q`-Weyl algebra of one variable is `∑ α_i(Q) E ^ i` for exactly one
polynomial `α`, and it lies in the recursion ideal of a sequence exactly when `α` is a recursion of
the sequence. -/
theorem exists_linearEquiv (q : R) :
    ∃ e : R[X][X] ≃ₗ[R] QWeylAlgebra R q Unit,
      (∀ α, e α = α.sum fun i c => aeval (Q q ()) c * E q () ^ i) ∧
        ∀ (f : ℕ → M) (α : R[X][X]),
          IsRecursion q f α ↔ e α ∈ recursionIdeal q fun n : Unit → ℕ => f (n ()) := by
  let b : Basis (ℕ × ℕ) R (QWeylAlgebra R q Unit) :=
    Basis.mk (linearIndependent_Q_pow_mul_E_pow q ()) span_Q_pow_mul_E_pow.ge
  let e : R[X][X] ≃ₗ[R] QWeylAlgebra R q Unit :=
    ((basisMonomials R).smulTower (basisMonomials R[X])).equiv b (Equiv.refl _)
  have hmon : ∀ (i : ℕ) (c : R[X]), e (monomial i c) = aeval (Q q ()) c * E q () ^ i := by
    intro i c
    induction c using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, add_mul]
    | monomial k a =>
      have h1 : monomial i (monomial k a) =
          a • ((basisMonomials R).smulTower (basisMonomials R[X]) (k, i)) := by
        rw [Basis.smulTower_apply, coe_basisMonomials, coe_basisMonomials, smul_monomial,
          smul_monomial, smul_eq_mul, mul_one, smul_monomial, smul_eq_mul, mul_one]
      rw [h1, map_smul, Basis.equiv_apply, Basis.mk_apply, aeval_monomial, Equiv.refl_apply,
        Algebra.smul_def, mul_assoc]
  have he : ∀ α, e α = α.sum fun i c => aeval (Q q ()) c * E q () ^ i := fun α => by
    conv_lhs => rw [← sum_monomial_eq α]
    rw [sum_def, map_sum, sum_def]
    exact Finset.sum_congr rfl fun i _ => hmon i _
  refine ⟨e, he, fun f α => ?_⟩
  -- the operators on functions of one natural number
  let L : (ℕ → M) ≃ₗ[R] ((Unit → ℕ) → M) := LinearEquiv.funCongrLeft R M (Equiv.funUnique Unit ℕ)
  let ψ : QWeylAlgebra R q Unit →ₐ[R] Module.End R (ℕ → M) :=
    (L.symm.conjAlgEquiv R).toAlgHom.comp (toEnd M q)
  have hψ : ∀ P g, ψ P g = L.symm (toEnd M q P (L g)) := fun P g => rfl
  have hQ : ∀ (g : ℕ → M) n, ψ (Q q ()) g n = q ^ n • g n := fun g n =>
    toEnd_Q_apply () (L g) fun _ => n
  have hE : ∀ (g : ℕ → M) n, ψ (E q ()) g n = g (n + 1) := fun g n =>
    toEnd_E_apply () (L g) fun _ => n
  have hα : (α.sum fun i c => aeval (ψ (Q q ())) c * ψ (E q ()) ^ i) = ψ (e α) := by
    rw [he, sum_def, sum_def, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, aeval_algHom_apply]
  rw [isRecursion_iff_sum_apply_eq_zero hQ hE, hα, hψ, L.symm.map_eq_zero_iff, mem_recursionIdeal]
  rfl

/-- A sequence is `q`-holonomic in the sense of the page, its recursion ideal not being zero,
exactly when it has a recursion other than the zero polynomial. -/
theorem recursionIdeal_ne_bot_iff (q : R) (f : ℕ → M) :
    (recursionIdeal q fun n : Unit → ℕ => f (n ())) ≠ ⊥ ↔ ∃ α, α ≠ 0 ∧ IsRecursion q f α := by
  obtain ⟨e, -, he⟩ := exists_linearEquiv (M := M) q
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨P, hP, hP0⟩
    exact ⟨e.symm P, (map_ne_zero_iff _ e.symm.injective).2 hP0,
      (he f _).2 (by rwa [e.apply_symm_apply])⟩
  · rintro ⟨α, hα, h⟩
    exact ⟨e α, (he f α).1 h, (map_ne_zero_iff _ e.injective).2 hα⟩

end Checks.RecursionOperators

end
