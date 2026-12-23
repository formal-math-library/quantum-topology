/-
Maps out of the induced module.
-/
import Canon.DAHA.RankOne.InducedModule

/-!
# Basic properties of the induced module

The values `1 ⊗ m` are fixed by the involution and equivariant for the symmetric elements, and
`A_q ⊗ M` maps to every module with such values.

## Main results

* `FurtherNotions.NonsymmetricModule.exists_hom`
-/

open Skein DAHA.RankOne
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.NonsymmetricModule

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M}
  {N : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}

variable (ρ) in
/-- The class of `b ⊗ m` is `b` applied to that of `1 ⊗ m`. -/
theorem smul_toInducedModule (b : CrossedProduct R q) (m : M) :
    b • toInducedModule ρ m = (inducedRelations ρ).mkQ (b ⊗ₜ[R] m) := by
  show b • (inducedRelations ρ).mkQ ((1 : CrossedProduct R q) ⊗ₜ[R] m) = _
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (ρ) in
/-- The involution fixes the values `1 ⊗ m`. -/
theorem s_smul_toInducedModule (m : M) : s q • toInducedModule ρ m = toInducedModule ρ m :=
  (smul_toInducedModule ρ _ m).trans ((Submodule.Quotient.eq _).2
    (Submodule.subset_span (Or.inr ⟨1, m, by rw [one_mul]; rfl⟩)))

variable (ρ) in
/-- A symmetric element acts on the values `1 ⊗ m` as it does on `M`. -/
theorem toInducedModule_action (w : QuantumTorus.symmetricSubalgebra q detForm) (m : M) :
    toInducedModule ρ (ρ w m) = ofTorus q w • toInducedModule ρ m :=
  ((smul_toInducedModule ρ _ m).trans ((Submodule.Quotient.eq _).2
    (Submodule.subset_span (Or.inl ⟨1, w, m, by rw [one_mul]; rfl⟩)))).symm

/-- A linear map with values fixed by the involution that is equivariant for the symmetric
elements extends to `A_q ⊗ M`. -/
theorem exists_hom (hs : ∀ m, s q • η m = η m) (hw : ∀ w m, η (ρ w m) = ofTorus q w • η m) :
    ∃ f : InducedModule ρ →ₗ[CrossedProduct R q] N, ∀ m, f (toInducedModule ρ m) = η m := by
  let f : CrossedProduct R q ⊗[R] M →ₗ[CrossedProduct R q] N :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (CrossedProduct R q) (M →ₗ[R] N) η)
  have hf : ∀ b m, f (b ⊗ₜ[R] m) = b • η m := fun _ _ => rfl
  refine ⟨(inducedRelations ρ).liftQ f (Submodule.span_le.2 ?_),
    fun m => (hf 1 m).trans (one_smul _ _)⟩
  rintro _ (⟨b, w, m, rfl⟩ | ⟨b, m, rfl⟩) <;>
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf, hf, mul_smul, sub_eq_zero]
  · rw [hw]
  · rw [hs]

end FurtherNotions.NonsymmetricModule

end
