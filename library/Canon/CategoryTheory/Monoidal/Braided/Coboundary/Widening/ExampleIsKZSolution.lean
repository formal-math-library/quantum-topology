import Canon.CategoryTheory.Monoidal.Braided.Coboundary

noncomputable section

open scoped TensorProduct

namespace KZSolutionRows

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_t_eq_id_tmul_id :
    ∃ T : QuasitriangularLieQuasiBialgebra ℂ (Module.End ℂ ℂ),
      T.t = LinearMap.id ⊗ₜ LinearMap.id :=
  ⟨⟨LinearMap.id ⊗ₜ LinearMap.id, by simp only [TensorProduct.comm_tmul], by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    simp only [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, Module.End.mul_eq_comp,
      LinearMap.comp_id, LinearMap.id_comp, sub_self, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]⟩, rfl⟩

theorem tensorLeg_eq_id (T : QuasitriangularLieQuasiBialgebra ℂ (Module.End ℂ ℂ))
    (hT : T.t = LinearMap.id ⊗ₜ LinearMap.id) {i j : Fin 2} (hij : i ≠ j) :
    QuasitriangularLieQuasiBialgebra.tensorLeg ℂ hij T.t = LinearMap.id := by
  have hρ : LieModule.toEnd ℂ (Module.End ℂ ℂ) ℂ LinearMap.id = LinearMap.id := by
    ext; simp
  rw [hT]
  simp only [QuasitriangularLieQuasiBialgebra.tensorLeg, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, hρ, Function.update_eq_self, PiTensorProduct.mapMultilinear_apply,
    PiTensorProduct.map_id]

end KZSolutionRows
