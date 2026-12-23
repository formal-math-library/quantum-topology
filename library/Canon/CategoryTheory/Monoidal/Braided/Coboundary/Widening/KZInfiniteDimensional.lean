import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Mathlib.RingTheory.Polynomial.Basic


noncomputable section

open scoped TensorProduct

namespace KZInfiniteDimensional

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def idTensorPoly : QuasitriangularLieQuasiBialgebra ℂ (Module.End ℂ (Polynomial ℂ)) :=
  ⟨LinearMap.id ⊗ₜ LinearMap.id, by simp only [TensorProduct.comm_tmul], by
    rw [LieModule.mem_maxTrivSubmodule]; intro x
    simp only [TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, Module.End.mul_eq_comp,
      LinearMap.comp_id, LinearMap.id_comp, sub_self, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]⟩

theorem poly_not_finiteDimensional : ¬ FiniteDimensional ℂ (Polynomial ℂ) :=
  Polynomial.not_finite

end KZInfiniteDimensional
