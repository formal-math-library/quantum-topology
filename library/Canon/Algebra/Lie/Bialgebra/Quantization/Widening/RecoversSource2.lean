import Mathlib.Algebra.Lie.Cochain
import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity


noncomputable section
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
universe u v
noncomputable section
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


namespace QuantizationSanity

open PrepWitness

theorem isQuantization_lieBialgebra_prepWitness :
    (∀ v, deltaG_prepWitness v ∈
        Submodule.span ℚ {t | ∃ a b : G, t = a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a}) ∧
      deltaG_prepWitness.lTensor G ∘ₗ deltaG_prepWitness =
        (TensorProduct.assoc ℚ G G G).toLinearMap ∘ₗ deltaG_prepWitness.rTensor G ∘ₗ
            deltaG_prepWitness +
          (TensorProduct.assoc ℚ G G G).toLinearMap ∘ₗ
            (TensorProduct.comm ℚ G G).toLinearMap.rTensor G ∘ₗ
              (TensorProduct.assoc ℚ G G G).symm.toLinearMap ∘ₗ
                deltaG_prepWitness.lTensor G ∘ₗ deltaG_prepWitness ∧
      LieModule.Cohomology.d₁₂ ℚ G (G ⊗[ℚ] G) deltaG_prepWitness = 0 ∧
      QUEAlgebra.IsQuantization queAlgebra_prepWitness deltaG_prepWitness := by
  have hlie : ∀ a b : G, ⁅a, b⁆ = 0 := fun a b => by rw [Ring.lie_def, mul_comm, sub_self]
  have hlieT : ∀ (a : G) (t : G ⊗[ℚ] G), ⁅a, t⁆ = 0 := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => exact lie_zero a
    | tmul b c =>
      rw [TensorProduct.LieModule.lie_tmul_right, hlie, hlie, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero]
    | add s t hs ht => rw [lie_add, hs, ht, add_zero]
  refine ⟨fun v => ?_, ?_, ?_, isQuantization_prepWitness.1⟩
  · rw [decomp v]
    simp only [deltaG_prepWitness, map_add, map_smul, lin2_x, lin2_y, smul_zero, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨yG, xG, rfl⟩)
  · refine LinearMap.ext fun v => ?_
    rw [decomp v]
    simp only [deltaG_prepWitness, map_add, map_smul, LinearMap.comp_apply, LinearMap.add_apply,
      lin2_x, lin2_y, map_zero, smul_zero, zero_add, map_sub, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.tmul_zero, TensorProduct.zero_tmul, sub_zero,
      zero_sub, map_neg, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul]
    module
  · refine Subtype.ext (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
    simp [LieModule.Cohomology.d₁₂_apply_apply, hlieT, hlie]

end QuantizationSanity

end
end
