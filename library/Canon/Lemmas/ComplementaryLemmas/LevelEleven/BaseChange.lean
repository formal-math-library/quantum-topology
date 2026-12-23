import Canon.Lemmas.ComplementaryLemmas.LevelEleven.PeriodBasis
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The homology of the modular curve of level eleven with coefficients

For a commutative ring `O` the homology `O ⊗ H₁(X₀(11), ℤ)` is free on two cycles, and the
intersection form is perfect.

## Main results

* `ComplementaryLemmas.LevelEleven.coordinates`
* `ComplementaryLemmas.LevelEleven.isPerfPair_baseChange`
-/

open CongruenceSubgroup TensorProduct

noncomputable section

namespace ComplementaryLemmas.LevelEleven

variable {f : CuspForm (Gamma0 11) 2} (hf : f ≠ 0) (O : Type*) [CommRing O]

/-- `O ⊗ H₁(X₀(11), ℤ)` is free over `O` on the two cycles. -/
def coordinates : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice 11 ≃ₗ[O] O × O :=
  (LinearEquiv.baseChange ℤ O _ _ (latticeEquiv hf).symm).trans
    ((TensorProduct.prodRight ℤ O O ℤ ℤ).trans
      ((TensorProduct.AlgebraTensorModule.rid ℤ O O).prodCongr
        (TensorProduct.AlgebraTensorModule.rid ℤ O O)))

/-- The coordinates of a multiple of a cycle. -/
theorem coordinates_tmul (r : O) (φ : ModularCurve.jacobianPeriodLattice 11) :
    coordinates hf O (r ⊗ₜ φ) =
      (((latticeEquiv hf).symm φ).1 • r, ((latticeEquiv hf).symm φ).2 • r) := by
  simp [coordinates]

/-- The form `x₁ y₂ - x₂ y₁` is perfect. -/
instance alternatingForm_isPerfPair : (alternatingForm O).IsPerfPair := by
  refine .of_bijective _ ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun u => ?_⟩
  · have h1 := LinearMap.congr_fun hx (0, 1)
    have h2 := LinearMap.congr_fun hx (1, 0)
    simp only [alternatingForm, LinearMap.mk₂_apply, LinearMap.zero_apply, mul_one, mul_zero,
      sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(u (0, 1), -u (1, 0)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • (1, 0) + y.2 • (0, 1) := by simp
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    simp only [alternatingForm, LinearMap.mk₂_apply, smul_eq_mul]
    ring

/-- In the coordinates the intersection form is `x₁ y₂ - x₂ y₁`. -/
theorem intersectionForm_baseChange : (intersectionForm hf).baseChange O =
    (alternatingForm O).compl₁₂ (coordinates hf O).toLinearMap (coordinates hf O).toLinearMap := by
  ext φ ψ
  simp [coordinates_tmul, intersectionForm, alternatingForm]

/-- The intersection form is perfect. -/
theorem isPerfPair_baseChange : ((intersectionForm hf).baseChange O).IsPerfPair := by
  rw [intersectionForm_baseChange]
  exact .compl₁₂ _ _ _

/-- The intersection form is alternating. -/
theorem intersectionForm_baseChange_self (x : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice 11) :
    (intersectionForm hf).baseChange O x x = 0 := by
  rw [intersectionForm_baseChange]
  simp [alternatingForm, mul_comm]

include hf in
/-- The scalars act faithfully. -/
theorem ofId_injective : Function.Injective
    (Algebra.ofId O (Module.End O (O ⊗[ℤ] ModularCurve.jacobianPeriodLattice 11))) := by
  intro r s h
  have h1 := LinearMap.congr_fun h ((coordinates hf O).symm (1, 0))
  simp only [Algebra.ofId_apply, Module.algebraMap_end_apply, ← map_smul] at h1
  simpa using (coordinates hf O).symm.injective h1

end ComplementaryLemmas.LevelEleven
