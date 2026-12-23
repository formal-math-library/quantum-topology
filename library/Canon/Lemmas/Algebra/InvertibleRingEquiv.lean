import Mathlib.RingTheory.PicardGroup

/-!
# Invertible modules along an isomorphism of rings

A module that corresponds to an invertible one along an isomorphism of rings is invertible.
-/

open scoped TensorProduct

/-- Invertibility does not change along an isomorphism of the rings of scalars. -/
theorem Module.Invertible.of_ringEquiv {A B M : Type*} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] [Module.Invertible A M] (e : B ≃+* A)
    (h : ∀ (b : B) (m : M), b • m = e b • m) : Module.Invertible B M := by
  let := e.symm.toRingHom.toAlgebra
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun a m ↦ by
    simp [h, RingHom.algebraMap_toAlgebra]
  let f : B ⊗[A] M →ₗ[B] M := LinearMap.liftBaseChange B (LinearMap.id : M →ₗ[A] M)
  have hinv : Function.LeftInverse (fun m ↦ (1 : B) ⊗ₜ[A] m) f := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp [f]
    | add z z' hz hz' => simp only [map_add, TensorProduct.tmul_add, hz, hz']
    | tmul b m =>
      rw [LinearMap.liftBaseChange_tmul, LinearMap.id_apply, h]
      dsimp only
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      simp
  exact .congr (LinearEquiv.ofBijective f
    ⟨hinv.injective, fun m ↦ ⟨1 ⊗ₜ m, by simp [f]⟩⟩)
