/-
Where `q⁴ - 1` is invertible the nonsymmetric modules are the copies of the induced module.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Induced

/-!
# The nonsymmetric module is unique

If `q⁴ - 1` is invertible, for example if `q` is a complex number that is no root of unity, a module
`M` over the symmetric part of the quantum torus is the symmetric part of only one module over the
crossed product, up to a unique isomorphism: of `A_q ⊗ M`, with the tensor product over the
symmetric part.

## Main result

* `DAHA.RankOne.isNonsymmetricModule_iff_existsUnique_linearEquiv`
-/

open Skein FurtherNotions.NonsymmetricModule
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [Algebra ℚ R] {q : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M}
  {N : Type*} [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
  [IsScalarTower R (CrossedProduct R q) N] {η : M →ₗ[R] N}

/-- **The nonsymmetric modules of `M` are the copies of `A_q ⊗ M`**, if `q⁴ - 1` is invertible:
`η` identifies `M` with the symmetric part of `N` exactly when there is an isomorphism of `A_q ⊗ M`
with `N` over `A_q ⋊ ℤ/2` that takes `1 ⊗ m` to `η m`, and this isomorphism is unique. -/
theorem isNonsymmetricModule_iff_existsUnique_linearEquiv (hq : IsUnit ((q : R) ^ 4 - 1)) :
    IsNonsymmetricModule ρ η ↔
      ∃! f : InducedModule ρ ≃ₗ[CrossedProduct R q] N, ∀ m, f (toInducedModule ρ m) = η m := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hker, hrange⟩ := exists_inducedModule_comparison ρ h
    have hinj : Function.Injective φ := fun x y hxy =>
      hq.smul_left_cancel.1 (sub_eq_zero.1 ((smul_sub _ x y).symm.trans
        (hker (x - y) (by rw [map_sub, hxy, sub_self]))))
    have hsurj : Function.Surjective φ := fun y => by
      obtain ⟨z, hz⟩ := hrange (hq.unit⁻¹ • y)
      exact ⟨z, hz.trans (smul_inv_smul hq.unit y)⟩
    refine ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ, fun f hf => LinearEquiv.ext fun x => ?_⟩
    obtain ⟨t, rfl⟩ := (inducedRelations ρ).mkQ_surjective x
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [map_add, map_add, map_add, ht, ht']
    | tmul b m =>
      rw [← smul_toInducedModule, map_smul, map_smul, hf]
      exact congrArg (b • ·) (hφ m).symm
  · rintro ⟨f, hf, -⟩
    have hA := isNonsymmetricModule_inducedModule ρ
    refine ⟨fun m m' h => hA.1 (f.injective ?_), fun x => ?_, fun w m => ?_⟩
    · rw [hf, hf, h]
    · rw [← f.apply_symm_apply x, ← map_smul, f.injective.eq_iff, ← hA.2.1]
      exact exists_congr fun m => by rw [← hf, f.injective.eq_iff]
    · rw [← hf, hA.2.2, map_smul, hf]

end DAHA.RankOne
