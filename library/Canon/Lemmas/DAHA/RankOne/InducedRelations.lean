/-
The relations of the nonsymmetric module are those of a tensor product over the symmetric part.
-/
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.TensorProduct

/-!
# The relations of the nonsymmetric module

The nonsymmetric module of a module `M` over the symmetric part `A_q^{ℤ/2}` of the quantum torus is
the tensor product of `A_q` and `M` over `A_q^{ℤ/2}`, on which the quantum torus multiplies the
first factor and the involution inverts its variables.  The library presents it by the relations
`DAHA.RankOne.inducedRelations` in the tensor product of the crossed product and `M`; the two agree.

## Main result

* `DAHA.RankOne.exists_torus_tensor_quotient_inducedRelations`
-/

open Skein
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

/-- **The quotient by `inducedRelations` is `A_q ⊗ M` over the symmetric part `A_q^{ℤ/2}`.**  The
map `a ⊗ m ↦ a ⊗ m` from `A_q ⊗ M` is onto, and its kernel is spanned by the relations
`a w ⊗ m = a ⊗ w m` of the tensor product over `A_q^{ℤ/2}`.  The crossed product acts on the first
factor: the quantum torus by multiplication, and `s` by the involution that inverts `X` and `Y`. -/
theorem exists_torus_tensor_quotient_inducedRelations :
    ∃ g : QuantumTorus R q detForm ⊗[R] M →ₗ[R] (CrossedProduct R q ⊗[R] M) ⧸ inducedRelations ρ,
      (∀ a m, g (a ⊗ₜ m) = (inducedRelations ρ).mkQ (ofTorus q a ⊗ₜ m)) ∧ Function.Surjective g ∧
      LinearMap.ker g = Submodule.span R
        {x | ∃ (a : QuantumTorus R q detForm) (w : QuantumTorus.symmetricSubalgebra q detForm)
          (m : M), x = (a * w) ⊗ₜ[R] m - a ⊗ₜ[R] ρ w m} ∧
      (∀ a b m, ofTorus q b • g (a ⊗ₜ m) = g ((b * a) ⊗ₜ m)) ∧
      ∀ a m, s q • g (a ⊗ₜ m) = g (QuantumTorus.sigma q detForm a ⊗ₜ m) := by
  obtain ⟨g, hg, hs, hk⟩ := FurtherNotions.NonsymmetricModule.exists_tensorProduct ρ
  refine ⟨g, fun a m => ?_, hs, hk, fun a b m => ?_, fun a m => ?_⟩
  · rw [hg, FurtherNotions.NonsymmetricModule.smul_toInducedModule]
  · rw [hg, hg, map_mul, mul_smul]
  · rw [hg, hg, ← mul_smul, s_mul_ofTorus, mul_smul,
      FurtherNotions.NonsymmetricModule.s_smul_toInducedModule]

end DAHA.RankOne

end
