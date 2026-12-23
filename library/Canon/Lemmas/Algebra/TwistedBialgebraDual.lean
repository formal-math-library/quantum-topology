/-
A twisted bialgebra structure on the dual numbers.
-/
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.Algebra.DualNumberGrading

/-!
# The exterior algebra on one generator as a twisted bialgebra

The dual numbers with `Δ ε = ε ⊗ 1 + 1 ⊗ ε` form a twisted bialgebra when `q ^ (-b 1 1) = -1`.
-/

open scoped TensorProduct DualNumber

namespace TwistedBialgebra

attribute [local instance] DualNumber.gradedAlgebra

variable {R : Type*} [CommRing R]

/-- The twisted square of `ε ⊗ 1 + 1 ⊗ ε`. -/
theorem mul_primitive_eps (q : Rˣ) (b : ℕ →+ ℕ →+ ℤ) :
    mul q b (DualNumber.grading R) ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε)
        ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (1 : R[ε]) ⊗ₜ[R] ε) =
      (1 + ((q ^ (-b 1 1) : Rˣ) : R)) • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  simp only [map_add, LinearMap.add_apply]
  rw [mul_tmul_of_mem q b (DualNumber.grading R) (μ := 0) (ν := 1) ε 1
      DualNumber.one_mem_grading DualNumber.eps_mem_grading,
    mul_tmul_of_mem q b (DualNumber.grading R) (μ := 1) (ν := 0) 1 ε
      DualNumber.eps_mem_grading DualNumber.one_mem_grading,
    mul_tmul_of_mem q b (DualNumber.grading R) (μ := 0) (ν := 0) ε ε
      DualNumber.one_mem_grading DualNumber.one_mem_grading,
    mul_tmul_of_mem q b (DualNumber.grading R) (μ := 1) (ν := 1) 1 1
      DualNumber.eps_mem_grading DualNumber.eps_mem_grading]
  simp [add_smul]
  abel

/-- `R[ε]` with `Δ ε = ε ⊗ 1 + 1 ⊗ ε` is a twisted bialgebra when `q ^ (-(1 · 1)) = -1`. -/
theorem isTwistedBialgebra_primitiveComul (q : Rˣ) (b : ℕ →+ ℕ →+ ℤ)
    (h : ((q ^ (-b 1 1) : Rˣ) : R) = -1) :
    IsTwistedBialgebra q b (DualNumber.grading R) (DualNumber.primitiveComul R) where
  coassoc := by
    refine DualNumber.linearMap_ext_one_eps R ?_ ?_
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DualNumber.primitiveComul_one,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DualNumber.primitiveComul_eps,
        DualNumber.primitiveComul_one, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.assoc_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
  comul_mem := by
    intro ν x hx
    rw [DualNumber.primitiveComul_apply]
    rcases ν with _ | _ | ν
    · rw [hx.2 (by omega), zero_smul, add_zero]
      exact Submodule.smul_mem _ _
        (tmul_mem_iSup_range (DualNumber.grading R) (zero_add 0) DualNumber.one_mem_grading
          DualNumber.one_mem_grading)
    · rw [hx.1 (by omega), zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (tmul_mem_iSup_range (DualNumber.grading R) (add_zero 1) DualNumber.eps_mem_grading
          DualNumber.one_mem_grading)
        (tmul_mem_iSup_range (DualNumber.grading R) (zero_add 1) DualNumber.one_mem_grading
          DualNumber.eps_mem_grading))
    · rw [hx.1 (by omega), hx.2 (by omega), zero_smul, zero_smul, add_zero]
      exact Submodule.zero_mem _
  comul_one := DualNumber.primitiveComul_one R
  comul_mul := by
    have key : (LinearMap.mul R R[ε]).compr₂ (DualNumber.primitiveComul R) =
        (mul q b (DualNumber.grading R)).compl₁₂ (DualNumber.primitiveComul R)
          (DualNumber.primitiveComul R) := by
      refine DualNumber.linearMap_ext_one_eps R (DualNumber.linearMap_ext_one_eps R ?_ ?_)
        (DualNumber.linearMap_ext_one_eps R ?_ ?_)
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          _root_.mul_one, DualNumber.primitiveComul_one, one_mul]
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          _root_.one_mul, DualNumber.primitiveComul_one, one_mul]
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          _root_.mul_one, DualNumber.primitiveComul_one, mul_one]
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          DualNumber.eps_mul_eps, map_zero, DualNumber.primitiveComul_eps, mul_primitive_eps, h,
          add_neg_cancel, zero_smul]
    intro x y
    have h2 := LinearMap.congr_fun₂ key x y
    rwa [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply] at h2
  exists_counit := by
    refine ⟨TrivSqZeroExt.fstHom R R R, fun ν x hν hx => hx.1 hν,
      DualNumber.linearMap_ext_one_eps R ?_ ?_, DualNumber.linearMap_ext_one_eps R ?_ ?_⟩
    · simp [DualNumber.primitiveComul_one]
    · simp [DualNumber.primitiveComul_eps]
    · simp [DualNumber.primitiveComul_one]
    · simp [DualNumber.primitiveComul_eps]

end TwistedBialgebra
