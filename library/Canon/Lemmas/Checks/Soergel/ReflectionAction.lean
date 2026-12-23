import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RepresentationTheory.Basic
import Canon.Soergel.CartanRouquier

/-!
# The action of a Coxeter group on the polynomial functions of a realization

For a realization of a Coxeter system on `h = kⁿ` the polynomial ring `R` in the coordinate
functions is the symmetric algebra of `h*`.  The contragredient representation of the Coxeter group
on `h*` extends to an action on `R` by graded automorphisms, which is `(w f) v = f (w⁻¹ v)` on
polynomial functions, and a simple reflection acts by `Soergel.rootReflection`.

## Main results

* `Checks.RealizationPolynomials.isSymmetricAlgebra_linearForm`: `R = S(h*)`.
* `Checks.RealizationPolynomials.eq_rootReflection_iff`: the simple reflection is the only
  endomorphism of `R` that extends `γ ↦ γ - ⟨α_s^∨, γ⟩ α_s`.
* `Checks.RealizationPolynomials.exists_contragredient_action`: the action of the Coxeter group.
-/

open Module MvPolynomial Soergel

noncomputable section

namespace Checks.RealizationPolynomials

variable {k : Type} [Field k] {n : ℕ}

/-- A linear form on `kⁿ` as a polynomial in the coordinate functions. -/
def linearForm : Dual k (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k :=
  (Pi.basisFun k (Fin n)).dualBasis.constr k X

/-- A linear form is the combination of the coordinate functions by its values. -/
theorem linearForm_apply (γ : Dual k (Fin n → k)) :
    linearForm γ = ∑ j, γ (Pi.single j 1) • X j := by
  rw [linearForm, Basis.constr_apply_fintype]
  simp

/-- The polynomial of a linear form has its values. -/
theorem eval_linearForm (γ : Dual k (Fin n → k)) (v : Fin n → k) :
    eval v (linearForm γ) = γ v := by
  rw [linearForm_apply, map_sum]
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp [mul_comm]

/-- **The polynomials are the symmetric algebra** of the linear forms. -/
theorem isSymmetricAlgebra_linearForm :
    IsSymmetricAlgebra (linearForm : Dual k (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k) :=
  SymmetricAlgebra.IsSymmetricAlgebra.mvPolynomial _ _

variable {B : Type*} {M : CoxeterMatrix B} (P : M.Realization k (Fin n → k))

/-- A simple reflection on a linear form. -/
theorem rootReflection_linearForm (s : B) (γ : Dual k (Fin n → k)) :
    rootReflection k P s (linearForm γ) = linearForm (γ - γ (P.coroot s) • P.root s) := by
  have h : γ (P.coroot s) = ∑ j, γ (Pi.single j 1) * P.coroot s j := by
    conv_lhs => rw [pi_eq_sum_univ' (P.coroot s)]
    simp [mul_comm]
  have hr : linearForm (P.root s) = rootPoly k P s := linearForm_apply _
  rw [map_sub, map_smul, hr, linearForm_apply, map_sum, h, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, rootReflection, aeval_X, smul_sub, smul_smul]

/-- **The simple reflection** on `R = S(h*)` is the only algebra endomorphism that sends a linear
form `γ` to `γ - ⟨α_s^∨, γ⟩ α_s`. -/
theorem eq_rootReflection_iff (s : B) (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    σ = rootReflection k P s ↔
      ∀ γ, σ (linearForm γ) = linearForm (γ - γ (P.coroot s) • P.root s) := by
  refine ⟨fun h γ => h ▸ rootReflection_linearForm P s γ, fun h => ?_⟩
  exact isSymmetricAlgebra_linearForm.algHom_ext (LinearMap.ext fun γ =>
    (h γ).trans (rootReflection_linearForm P s γ).symm)

/-- The polynomial functions along a linear map. -/
def pullback (A : End k (Fin n → k)) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  isSymmetricAlgebra_linearForm.lift (linearForm ∘ₗ A.dualMap)

/-- The pull back of a linear form is its composite with the linear map. -/
theorem pullback_linearForm (A : End k (Fin n → k)) (γ : Dual k (Fin n → k)) :
    pullback A (linearForm γ) = linearForm (γ ∘ₗ A) :=
  isSymmetricAlgebra_linearForm.lift_eq _ γ

/-- The pull back reverses products. -/
theorem pullback_mul (A A' : End k (Fin n → k)) :
    pullback (A * A') = (pullback A').comp (pullback A) :=
  isSymmetricAlgebra_linearForm.algHom_ext (LinearMap.ext fun γ => by
    simp [pullback_linearForm, LinearMap.comp_assoc, Module.End.mul_eq_comp])

/-- The pull back along the identity. -/
theorem pullback_one : pullback (1 : End k (Fin n → k)) = AlgHom.id k _ :=
  isSymmetricAlgebra_linearForm.algHom_ext (LinearMap.ext fun γ => by
    simp [pullback_linearForm, Module.End.one_eq_id])

/-- The pull back is the composite of functions. -/
theorem eval_pullback (A : End k (Fin n → k)) (v : Fin n → k) (f : MvPolynomial (Fin n) k) :
    eval v (pullback A f) = eval (A v) f := by
  have h : (aeval v).comp (pullback A) = (aeval (A v) : MvPolynomial (Fin n) k →ₐ[k] k) :=
    isSymmetricAlgebra_linearForm.algHom_ext (LinearMap.ext fun γ => by
      simp [pullback_linearForm, aeval_eq_eval, eval_linearForm])
  simpa [aeval_eq_eval] using AlgHom.congr_fun h f

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- **The Coxeter group acts on `R`** by graded automorphisms: the action extends the contragredient
representation on the linear forms, it is `(w f) v = f (w⁻¹ v)` on polynomial functions, and the
simple reflections act by `Soergel.rootReflection`. -/
theorem exists_contragredient_action :
    ∃ ρ : W →* (MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k),
      (∀ w γ, ρ w (linearForm γ) = linearForm ((P.representation cs).dual w γ)) ∧
      (∀ w v f, eval v (ρ w f) = eval (P.representation cs w⁻¹ v) f) ∧
      (∀ s f, ρ (cs.simple s) f = rootReflection k P s f) ∧
      ∀ w a f, f ∈ polyPiece k n a → ρ w f ∈ polyPiece k n a := by
  have hc (w : W) : (pullback (P.representation cs w)).comp (pullback (P.representation cs w⁻¹)) =
      AlgHom.id k _ := by
    rw [← pullback_mul, ← map_mul, inv_mul_cancel, map_one, pullback_one]
  let ρ : W →* (MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) :=
    { toFun w := AlgEquiv.ofAlgHom (pullback (P.representation cs w⁻¹))
        (pullback (P.representation cs w)) (by simpa using hc w⁻¹) (hc w)
      map_one' := AlgEquiv.ext fun f => by simp [pullback_one]
      map_mul' w w' := AlgEquiv.ext fun f => by simp [pullback_mul] }
  have hs (s : B) (f : MvPolynomial (Fin n) k) : ρ (cs.simple s) f = rootReflection k P s f := by
    refine AlgHom.congr_fun ((eq_rootReflection_iff P s (pullback _)).2 fun γ => ?_) f
    rw [pullback_linearForm, cs.inv_simple, P.representation_simple]
    refine congrArg linearForm (LinearMap.ext fun v => ?_)
    simp [preReflection_apply, mul_comm]
  refine ⟨ρ, fun w γ => pullback_linearForm _ γ, fun w v f => eval_pullback _ v f, hs,
    fun w a f hf => ?_⟩
  induction w using cs.simple_induction_left with
  | one => simpa using hf
  | mul_simple_left w s h =>
    rw [map_mul, AlgEquiv.mul_apply, hs]
    exact isDegreePreserving_rootReflection k P s a _ h

end Checks.RealizationPolynomials

end
