import Canon.DefectTQFT.AGS.DehnTwistElement
import Canon.Lemmas.AGS.ModuliEndomorphisms
import Canon.Lemmas.DefectTQFT.AGS.TwistInverse
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The operator of the element of a Dehn twist

When the monodromy of a loop acts by a family of operators, the element `ĥ` of the monodromy acts
by a nonzero multiple of the inverse twist element of the family.

## Main results

* `DefectTQFT.invariantOperator_dehnTwistElement`: the comparison.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory TensorCat _root_.AGS

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {A W : C} {act : A ⊗ W ⟶ W} {M : Monodromy A}
  {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hM : ∀ V : C, matrixOperator act (M V) = φ V)

omit [Preadditive C] [Linear k C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] [IsAlgClosed k] in
include hM in
/-- The quantum character acts by the closed strand. -/
theorem invariantOperator_quantumTrace_strandTrace (b : C) :
    invariantOperator act (quantumTrace θ M b) = strandTrace θ b (φ b) := by
  let m : (bᘁ : C) ⊗ b ⟶ A := M b
  have hm : matrixOperator act m = φ b := hM b
  rw [quantumTrace_eq_twistedCup_comp]
  change (λ_ W).inv ≫ (twistedCup θ b ≫ m) ▷ W ≫ act = _
  rw [comp_whiskerRight_assoc, whiskerRight_comp_eq act m, hm]
  rfl

omit [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coefficient of a character in the element of a Dehn twist. -/
theorem sum_twistScalar_mul_sPairing (hθ : IsModular k θ) (b : TensorCat.SimpleClass C) :
    ∑ a : TensorCat.SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out *
        endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
      gaussSum k θ 1 * (ribbonScalarDim k θ b.out * (twistScalar k θ b.out)⁻¹) := by
  classical
  have := hθ.1.1
  have h := hθ.1.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix (SimpleClass.dual k b)
  have hl : ∀ a : TensorCat.SimpleClass C, endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
      sMatrix k θ (SimpleClass.dual k b) a := fun a => by
    rw [sMatrix_symm, ← hθ.1.2.dualSMatrix_apply_eq_sMatrix_dual_right k a b,
      hθ.1.2.dualSMatrix_symm k, dualSMatrix_apply, sPairing_symm]
  simp only [hl]
  rw [hθ.1.2.ribbonScalarDim_dual_out k b, hθ.1.2.twistScalar_dual_out k b] at h
  calc _ = ∑ a : TensorCat.SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out *
        sMatrix k θ a (SimpleClass.dual k b) :=
      Finset.sum_congr rfl fun a _ => by rw [sMatrix_symm k θ a]
    _ = _ := by rw [h]; ring

omit [IsFusion k C] in
include hM in
/-- **The element of a Dehn twist acts by the inverse twist element.** -/
theorem invariantOperator_dehnTwistElement (hθ : IsModular k θ) :
    invariantOperator act (dehnTwistElement k θ M) =
      ((premodularDim k θ)⁻¹ * gaussSum k θ 1) • twistElementInv k θ φ := by
  let T : (𝟙_ C ⟶ A) →ₗ[k] (W ⟶ W) :=
    IsLinearMap.mk' _ (isLinearMap_invariantOperator act)
  have hT : ∀ b : TensorCat.SimpleClass C,
      T (quantumTrace θ M b.out) = strandTrace θ b.out (φ b.out) :=
    fun b => invariantOperator_quantumTrace_strandTrace hM b.out
  change T (dehnTwistElement k θ M) = _
  simp only [dehnTwistElement, characterProjection, finsum_eq_sum_of_fintype, map_sum, map_smul,
    hT, Finset.smul_sum, smul_smul, twistElementInv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [mul_assoc _ (gaussSum k θ 1), ← sum_twistScalar_mul_sPairing hθ b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The multiple is not zero. -/
theorem inv_premodularDim_mul_gaussSum_ne_zero (hθ : IsModular k θ) :
    (premodularDim k θ)⁻¹ * gaussSum k θ 1 ≠ 0 := by
  classical
  exact mul_ne_zero (inv_ne_zero (hθ.isUnit_premodularDim k).ne_zero)
    (hθ.isUnit_gaussSum_one k).ne_zero

end DefectTQFT
