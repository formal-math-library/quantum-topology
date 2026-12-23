/-
A finite-dimensional bialgebra recovered from its category of representations.
-/
import Canon.Hopf.FDRep.Tensor

/-!
# Reconstruction of a bialgebra from its representations

Etingof, Gelaki, Nikshych and Ostrik recover a finite-dimensional bialgebra `A` from the category of
its finite-dimensional representations: `A` is the algebra of natural endomorphisms of the forgetful
functor, the tensor product of representations gives back the coproduct and the unit object the
counit.

## Main statements

* `Checks.Reconstruction.existsUnique_eq_ρ`: the natural endomorphisms are the elements of `A`.
* `Checks.Reconstruction.forall_tensor_ρ_eq_iff`: the tensor product determines the coproduct.
* `Checks.Reconstruction.unit_ρ_eq_smul_iff`: the unit object determines the counit.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Hopf

namespace Checks.Reconstruction

variable {k A : Type u} [Field k] [Ring A]

section Algebra

variable [Algebra k A] [Module.Finite k A]

variable (k A) in
/-- The algebra acting on itself by left multiplication. -/
abbrev regular : FDRep k A := ⟨A, Algebra.lmul k A⟩

/-- A family of linear maps on the spaces of all representations that commutes with all morphisms is
the action of exactly one element of the algebra. -/
theorem existsUnique_eq_ρ (T : ∀ M : FDRep k A, M.V →ₗ[k] M.V)
    (hT : ∀ {M N : FDRep k A} (f : M ⟶ N), f.1 ∘ₗ T M = T N ∘ₗ f.1) :
    ∃! a : A, ∀ M, T M = M.ρ a := by
  refine ⟨T (regular k A) (1 : A), fun M => LinearMap.ext fun v => ?_, fun a ha => ?_⟩
  · have h := hT (M := regular k A) (N := M) ⟨M.ρ.toLinearMap.flip v, fun a =>
      LinearMap.ext fun b => by simp⟩
    have h1 := LinearMap.congr_fun h (1 : A)
    simpa using h1.symm
  · rw [ha]
    exact (mul_one a).symm

end Algebra

section Bialgebra

variable [Bialgebra k A]

/-- The coproduct of `a` is the only element of `A ⊗ A` that acts on all tensor products of
representations as `a` does. -/
theorem forall_tensor_ρ_eq_iff [Module.Finite k A] (a : A) (X : A ⊗[k] A) :
    (∀ M N : FDRep k A, (M ⊗ N).ρ a = Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map M.ρ N.ρ X)) ↔ X = Coalgebra.comul a := by
  refine ⟨fun h => ?_, fun h M N => h ▸ rfl⟩
  have key : ∀ Y : A ⊗[k] A, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (regular k A).ρ (regular k A).ρ Y) ((1 : A) ⊗ₜ[k] (1 : A)) = Y :=
    fun Y => by
      induction Y with
      | zero => simp
      | add Y Z hY hZ => rw [map_add, map_add, LinearMap.add_apply, hY, hZ]
      | tmul b c => simp [Module.endTensorEndAlgHom_apply]
  rw [← key X, ← h]
  exact key (Coalgebra.comul a)

/-- The counit of `a` is the scalar by which `a` acts on the unit object. -/
theorem unit_ρ_eq_smul_iff (a : A) (c : k) :
    (𝟙_ (FDRep k A)).ρ a = c • LinearMap.id ↔ c = Coalgebra.counit a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := LinearMap.congr_fun h (1 : k)
    exact (mul_one c).symm.trans (h1.symm.trans (mul_one _))
  · rw [h]
    rfl

end Bialgebra

end Checks.Reconstruction
