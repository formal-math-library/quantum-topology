/-
Base change of algebras along an isomorphism of the coefficient rings.
-/
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change along isomorphic coefficient rings

An isomorphism `φ` of algebras over isomorphic coefficient rings `R ≅ R'`, compatible with maps
of both rings to a commutative ring `S`, induces an isomorphism of the base changes to `S`.

## Main definitions

* `Algebra.TensorProduct.semilinearMap`: the homomorphism `S ⊗[R] A →ₐ[S] S ⊗[R'] A'`.
* `Algebra.TensorProduct.semilinearCongr`: the isomorphism.
-/

noncomputable section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R R' S A A' : Type*} [CommRing R] [CommRing R'] [CommRing S] [Ring A] [Ring A']
  [Algebra R S] [Algebra R' S] [Algebra R A] [Algebra R' A']

/-- The homomorphism of base changes induced by a ring homomorphism that is semilinear along
`e : R →+* R'`, compatible with the maps to `S`. -/
def semilinearMap (e : R →+* R') (hS : ∀ r, algebraMap R' S (e r) = algebraMap R S r)
    (φ : A →+* A') (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (e r)) :
    S ⊗[R] A →ₐ[S] S ⊗[R'] A' :=
  lift (Algebra.ofId S (S ⊗[R'] A'))
    { (includeRight : A' →ₐ[R'] S ⊗[R'] A').toRingHom.comp φ with
      commutes' := fun r => by
        change (1 : S) ⊗ₜ[R'] φ (algebraMap R A r) = algebraMap R S r ⊗ₜ[R'] (1 : A')
        rw [hφ, ← hS, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one] }
    fun s x => Algebra.commutes s _

/-- The value on a tensor. -/
@[simp]
theorem semilinearMap_tmul (e : R →+* R') (hS : ∀ r, algebraMap R' S (e r) = algebraMap R S r)
    (φ : A →+* A') (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (e r)) (s : S) (a : A) :
    semilinearMap e hS φ hφ (s ⊗ₜ[R] a) = s ⊗ₜ[R'] φ a := by
  change (s ⊗ₜ[R'] (1 : A')) * ((1 : S) ⊗ₜ[R'] φ a) = _
  rw [tmul_mul_tmul, mul_one, one_mul]

/-- The isomorphism of base changes induced by an isomorphism that is semilinear along
`e : R ≃+* R'`, compatible with the maps to `S`. -/
def semilinearCongr (e : R ≃+* R') (hS : ∀ r, algebraMap R' S (e r) = algebraMap R S r)
    (φ : A ≃+* A') (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (e r)) :
    S ⊗[R] A ≃ₐ[S] S ⊗[R'] A' :=
  have hφ' : ∀ r, φ.symm (algebraMap R' A' r) = algebraMap R A (e.symm r) := fun r => by
    rw [RingEquiv.symm_apply_eq, hφ, RingEquiv.apply_symm_apply]
  have hS' : ∀ r, algebraMap R S (e.symm r) = algebraMap R' S r := fun r => by
    rw [← hS, RingEquiv.apply_symm_apply]
  AlgEquiv.ofAlgHom (semilinearMap e.toRingHom hS φ.toRingHom hφ)
    (semilinearMap e.symm.toRingHom hS' φ.symm.toRingHom hφ')
    (ext (Subsingleton.elim _ _) (AlgHom.ext fun a => by
      change semilinearMap e.toRingHom hS φ.toRingHom hφ
        (semilinearMap e.symm.toRingHom hS' φ.symm.toRingHom hφ' (1 ⊗ₜ[R'] a)) = 1 ⊗ₜ[R'] a
      simp))
    (ext (Subsingleton.elim _ _) (AlgHom.ext fun a => by
      change semilinearMap e.symm.toRingHom hS' φ.symm.toRingHom hφ'
        (semilinearMap e.toRingHom hS φ.toRingHom hφ (1 ⊗ₜ[R] a)) = 1 ⊗ₜ[R] a
      simp))

/-- The value on a tensor. -/
@[simp]
theorem semilinearCongr_tmul (e : R ≃+* R') (hS : ∀ r, algebraMap R' S (e r) = algebraMap R S r)
    (φ : A ≃+* A') (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (e r)) (s : S) (a : A) :
    semilinearCongr e hS φ hφ (s ⊗ₜ[R] a) = s ⊗ₜ[R'] φ a :=
  semilinearMap_tmul e.toRingHom hS φ.toRingHom hφ s a

/-- The value of the inverse on a tensor. -/
@[simp]
theorem semilinearCongr_symm_tmul (e : R ≃+* R')
    (hS : ∀ r, algebraMap R' S (e r) = algebraMap R S r)
    (φ : A ≃+* A') (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (e r)) (s : S) (a : A') :
    (semilinearCongr e hS φ hφ).symm (s ⊗ₜ[R'] a) = s ⊗ₜ[R] φ.symm a := by
  rw [AlgEquiv.symm_apply_eq, semilinearCongr_tmul, RingEquiv.apply_symm_apply]

end Algebra.TensorProduct
