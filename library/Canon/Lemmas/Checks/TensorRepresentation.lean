/-
The tensor product of representations of a bialgebra recovers the coproduct.
-/
import Canon.Lemmas.Hopf.Representation

/-!
# The tensor product of representations and the coproduct

Let `A` be an algebra.  An action of `A` on `V ⊗ W` for all representations `V` and `W`, natural in
both, comes from exactly one homomorphism `D : A → A ⊗ A`, and `D a` is the image of `1 ⊗ 1` under
`a` when `V` and `W` are the regular representation.  When `A` is a bialgebra, the homomorphism of
`Hopf.tensorRep` is the coproduct: the tensor product of representations and the coproduct
determine each other.

## Main statements

* `Checks.TensorRepresentation.tensorRep_lmul_one`
* `Checks.TensorRepresentation.existsUnique_algHom`
* `Checks.TensorRepresentation.eq_tensorRep_iff`
-/

open Hopf
open scoped TensorProduct

namespace Checks.TensorRepresentation

universe u

section Action

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W]

/-- An element `t` of `A ⊗ A` sends `v ⊗ w` to its image under `a ⊗ b ↦ a v ⊗ b w`. -/
theorem extTensorRep_apply_tmul (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (v : V) (w : W) (t : A ⊗[R] A) :
    extTensorRep ρ σ t (v ⊗ₜ w) =
      TensorProduct.map (ρ.toLinearMap.flip v) (σ.toLinearMap.flip w) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

/-- On the tensor square of the regular representation, `A ⊗ A` acts by multiplication. -/
theorem extTensorRep_lmul (t u : A ⊗[R] A) :
    extTensorRep (Algebra.lmul R A) (Algebra.lmul R A) t u = t * u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp
    | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu, add_mul]
  | add u v hu hv => simp only [map_add, hu, hv, mul_add]

/-- The orbit map of a vector is a homomorphism from the regular representation. -/
theorem isRepHom_orbit (ρ : A →ₐ[R] Module.End R V) (v : V) :
    IsRepHom (Algebra.lmul R A) ρ (ρ.toLinearMap.flip v) := fun a => by
  ext b
  simp

end Action

/-- On the tensor square of the regular representation, `a` sends `1 ⊗ 1` to the coproduct of
`a`. -/
theorem tensorRep_lmul_one {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] (a : A) :
    tensorRep (Algebra.lmul R A) (Algebra.lmul R A) a 1 = Coalgebra.comul (R := R) a :=
  (extTensorRep_lmul _ _).trans (mul_one _)

variable {R A : Type u} [CommSemiring R] [Semiring A]

/-- An action of `A` on the tensor product of every two representations, natural in both, comes
from exactly one homomorphism from `A` to `A ⊗ A`. -/
theorem existsUnique_algHom [Algebra R A]
    (τ : ∀ {V W : Type u} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W],
      (A →ₐ[R] Module.End R V) → (A →ₐ[R] Module.End R W) → A →ₐ[R] Module.End R (V ⊗[R] W))
    (hτ : ∀ {V W V' W' : Type u} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
      [AddCommMonoid V'] [Module R V'] [AddCommMonoid W'] [Module R W']
      {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W} {ρ' : A →ₐ[R] Module.End R V'}
      {σ' : A →ₐ[R] Module.End R W'} {f : V →ₗ[R] V'} {g : W →ₗ[R] W'}, IsRepHom ρ ρ' f →
        IsRepHom σ σ' g → IsRepHom (τ ρ σ) (τ ρ' σ') (TensorProduct.map f g)) :
    ∃! D : A →ₐ[R] A ⊗[R] A,
      ∀ {V W : Type u} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
        (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W),
        τ ρ σ = (extTensorRep ρ σ).comp D := by
  have key {V W : Type u} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
      (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
      τ ρ σ a = extTensorRep ρ σ (τ (Algebra.lmul R A) (Algebra.lmul R A) a 1) := by
    ext v w
    have h := LinearMap.congr_fun (hτ (isRepHom_orbit ρ v) (isRepHom_orbit σ w) a) 1
    refine Eq.trans ?_ (extTensorRep_apply_tmul ρ σ v w _).symm
    simpa [Algebra.TensorProduct.one_def] using h.symm
  let D : A →ₐ[R] A ⊗[R] A := AlgHom.ofLinearMap
    ((LinearMap.applyₗ 1) ∘ₗ (τ (Algebra.lmul R A) (Algebra.lmul R A)).toLinearMap)
    (by simp) fun a b => by
      change τ _ _ (a * b) 1 = τ _ _ a 1 * τ _ _ b 1
      rw [map_mul, ← extTensorRep_lmul, ← key]
      rfl
  refine ⟨D, fun ρ σ => AlgHom.ext fun a => key ρ σ a, fun E hE => AlgHom.ext fun a => ?_⟩
  have h := LinearMap.congr_fun (AlgHom.congr_fun (hE (Algebra.lmul R A) (Algebra.lmul R A)) a) 1
  exact ((extTensorRep_lmul _ _).trans (mul_one _)).symm.trans h.symm

/-- The homomorphism that gives the action `Hopf.tensorRep` is the coproduct. -/
theorem eq_tensorRep_iff [Bialgebra R A] {D : A →ₐ[R] A ⊗[R] A} :
    (∀ {V W : Type u} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
        (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W),
        tensorRep ρ σ = (extTensorRep ρ σ).comp D) ↔ D = Bialgebra.comulAlgHom R A := by
  refine ⟨fun h => AlgHom.ext fun a => ?_, fun h => h ▸ fun ρ σ => rfl⟩
  have h1 := LinearMap.congr_fun (AlgHom.congr_fun (h (Algebra.lmul R A) (Algebra.lmul R A)) a) 1
  have h2 := (extTensorRep_lmul (R := R) (A := A) (D a) 1).trans (mul_one _)
  exact h2.symm.trans (h1.symm.trans (tensorRep_lmul_one a))

end Checks.TensorRepresentation
