import Canon.Lemmas.DerivedGeometry.SingularSupport.SymmetricGenerators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The symmetric algebra of a cyclic module

* `SymmetricAlgebra.exists_equiv_of_span_singleton`: the polynomials in the generator, modulo its
  products with the scalars that kill it.
-/

namespace SymmetricAlgebra

open Polynomial

variable {H M : Type*} [CommRing H] [AddCommGroup M] [Module H M]

/-- The symmetric algebra of a cyclic module is a quotient of the polynomials in its generator `ξ`,
by the products of the generator with the scalars that kill it. -/
theorem exists_equiv_of_span_singleton {ξ : M} (hξ : Submodule.span H {ξ} = ⊤) :
    ∃ e : SymmetricAlgebra H M ≃ₐ[H] H[X] ⧸ Ideal.span {f | ∃ a : H, a • ξ = 0 ∧ C a * X = f},
      e (ι H M ξ) = Ideal.Quotient.mk _ X := by
  let I : Ideal H[X] := Ideal.span {f | ∃ a : H, a • ξ = 0 ∧ C a * X = f}
  have hs : Function.Surjective (LinearMap.toSpanSingleton H M ξ) := fun m =>
    Submodule.mem_span_singleton.1 (hξ ▸ Submodule.mem_top : m ∈ Submodule.span H {ξ})
  let q : H →ₗ[H] H[X] ⧸ I := LinearMap.toSpanSingleton H (H[X] ⧸ I) (Ideal.Quotient.mk I X)
  have hC : ∀ a : H, a • Ideal.Quotient.mk I X = Ideal.Quotient.mk I (C a * X) := fun a => by
    rw [← smul_eq_C_mul]
    rfl
  have hq : LinearMap.ker (LinearMap.toSpanSingleton H M ξ) ≤ LinearMap.ker q := fun a ha =>
    (hC a).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, ha, rfl⟩))
  let l : M →ₗ[H] H[X] ⧸ I := ((LinearMap.ker (LinearMap.toSpanSingleton H M ξ)).liftQ q hq).comp
    (LinearMap.quotKerEquivOfSurjective _ hs).symm.toLinearMap
  have hl : l ξ = Ideal.Quotient.mk I X := by
    refine (congrArg (Submodule.liftQ _ q hq) ((congrArg _ (one_smul H ξ).symm).trans
      (LinearMap.quotKerEquivOfSurjective_symm_apply _ hs (1 : H)))).trans ?_
    exact one_smul H (Ideal.Quotient.mk I X)
  let ψ : SymmetricAlgebra H M →ₐ[H] H[X] ⧸ I := lift l
  let φ : H[X] ⧸ I →ₐ[H] SymmetricAlgebra H M :=
    Ideal.Quotient.liftₐ I (aeval (ι H M ξ)) fun f hf => by
      refine (Ideal.span_le (I := RingHom.ker (aeval (ι H M ξ) : H[X] →ₐ[H] _))).2 ?_ hf
      rintro _ ⟨a, ha, rfl⟩
      simp [RingHom.mem_ker, ← Algebra.smul_def, ← map_smul, ha]
  have hψ : ψ (ι H M ξ) = Ideal.Quotient.mk I X := (lift_ι_apply l ξ).trans hl
  refine ⟨AlgEquiv.ofAlgHom ψ φ (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext ?_))
    (algHom_ext (LinearMap.ext fun m => ?_)), hψ⟩
  · exact (congrArg ψ (aeval_X (ι H M ξ))).trans hψ
  · obtain ⟨a, rfl⟩ := hs m
    change φ (ψ (ι H M (a • ξ))) = ι H M (a • ξ)
    rw [map_smul, map_smul, hψ, map_smul]
    exact congrArg (a • ·) (aeval_X (ι H M ξ))

end SymmetricAlgebra
