/-
The coend algebra of a braided category is commutative for the field goal.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# The coend algebra is commutative for the field goal

In the product of two components `W* ⊗ W` and `V* ⊗ V` of the coend algebra `F` the second may pass
to the left of the first: it moves through the field goal, the first component crossing `V*` by the
braiding and `V` by the inverse braiding.  So the identity of `F` is a quantum moment map.

## Main results

* `Checks.CoendCommutative.tensorHom_mul`: the equation on two components.
* `Checks.CoendCommutative.isQuantumMomentMap_id`: the identity is a quantum moment map.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace Checks.CoendCommutative

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The transpose of the braiding of two objects is the braiding of their duals. -/
theorem rightAdjointMate_braiding (V W : C) [HasRightDual V] [HasRightDual W] :
    @rightAdjointMate C _ _ (V ⊗ W) (W ⊗ V) hasRightDualTensor hasRightDualTensor (β_ V W).hom =
      (β_ (Vᘁ : C) (Wᘁ : C)).hom :=
  Pivotal.rightMate_braiding V (Vᘁ : C) W (Wᘁ : C)

/-- The field goal past `V* ⊗ V` followed by the braid of the product is that braid in the other
order, followed by the crossing of `V*` and `a` and the inverse crossing of `V` and `b`. -/
theorem fieldGoal_coendBraid (a b V : C) [HasRightDual V] :
    fieldGoal (a ⊗ b) V ≫ coendBraid (Vᘁ : C) V a b =
      coendBraid a b (Vᘁ : C) V ≫ ((β_ (Vᘁ : C) a).hom ⊗ₘ (β_ V b).inv) := by
  calc _ = 𝟙 _ ⊗≫ (β_ (a ⊗ b) (Vᘁ : C)).hom ▷ V ⊗≫ (Vᘁ : C) ◁ a ◁ (β_ V b).inv ⊗≫
        (Vᘁ : C) ◁ ((β_ V a).inv ≫ (β_ V a).hom) ▷ b ⊗≫ (β_ (Vᘁ : C) a).hom ▷ (V ⊗ b) := by
        simp only [fieldGoal, coendBraid, braiding_tensor_left_hom (Vᘁ : C) V,
          braiding_tensor_right_inv]
        monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [coendBraid, tensorHom_def']
        monoidal

/-- **The coend algebra is commutative for the field goal**: the product of two components is that
in the other order after the field goal. -/
theorem tensorHom_mul (F : CoendAlgebra C) (V W : C) [HasRightDual V] [HasRightDual W] :
    (F.ι W ⊗ₘ F.ι V) ≫ F.mul =
      fieldGoal ((Wᘁ : C) ⊗ W) V ≫ (F.ι V ⊗ₘ F.ι W) ≫ F.mul := by
  let l : ((Wᘁ : C) ⊗ (Vᘁ : C)) ⊗ (V ⊗ W) ⟶ F.X :=
    @CoendAlgebra.ι C _ _ _ F (V ⊗ W) hasRightDualTensor
  let l' : ((Vᘁ : C) ⊗ (Wᘁ : C)) ⊗ (W ⊗ V) ⟶ F.X :=
    @CoendAlgebra.ι C _ _ _ F (W ⊗ V) hasRightDualTensor
  have hd : (β_ (Vᘁ : C) (Wᘁ : C)).hom ▷ (V ⊗ W) ≫ l =
      ((Vᘁ : C) ⊗ (Wᘁ : C)) ◁ (β_ V W).hom ≫ l' := by
    rw [← rightAdjointMate_braiding]
    exact @CoendAlgebra.dinatural C _ _ _ F (V ⊗ W) (W ⊗ V) hasRightDualTensor
      hasRightDualTensor (β_ V W).hom
  have h : ((β_ (Vᘁ : C) (Wᘁ : C)).hom ⊗ₘ (β_ V W).inv) ≫ l = l' := by
    rw [tensorHom_def', Category.assoc, hd, whiskerLeft_inv_hom_assoc]
  calc _ = coendBraid (Wᘁ : C) W (Vᘁ : C) V ≫ l' := F.mul_ι W V
    _ = fieldGoal ((Wᘁ : C) ⊗ W) V ≫ coendBraid (Vᘁ : C) V (Wᘁ : C) W ≫ l := by
        rw [← h, ← Category.assoc, ← fieldGoal_coendBraid, Category.assoc]
    _ = _ := congrArg (fieldGoal ((Wᘁ : C) ⊗ W) V ≫ ·) (F.mul_ι V W).symm

/-- The identity of the coend algebra is a quantum moment map, if the tensor product with every
object has a right adjoint. -/
theorem isQuantumMomentMap_id [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra C) :
    F.IsQuantumMomentMap (A := F.toMon.X) (𝟙 F.X) := by
  refine ⟨Category.comp_id F.one, ?_, fun V _ => F.whiskerRight_hom_ext _ fun W _ => ?_⟩
  · change F.mul ≫ 𝟙 F.X = (𝟙 F.X ⊗ₘ 𝟙 F.X) ≫ F.mul
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]
  · change F.ι W ▷ ((Vᘁ : C) ⊗ V) ≫ F.X ◁ (F.ι V ≫ 𝟙 F.X) ≫ F.mul =
      F.ι W ▷ ((Vᘁ : C) ⊗ V) ≫ fieldGoal F.X V ≫ (F.ι V ≫ 𝟙 F.X) ▷ F.X ≫ F.mul
    have hn : F.ι W ▷ ((Vᘁ : C) ⊗ V) ≫ fieldGoal F.X V =
        fieldGoal ((Wᘁ : C) ⊗ W) V ≫ ((Vᘁ : C) ⊗ V) ◁ F.ι W := by
      simp only [fieldGoal, Category.assoc]
      rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
        ← braiding_inv_naturality_left, whiskerLeft_comp_assoc,
        ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← braiding_naturality_left, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc]
    rw [Category.comp_id, ← tensorHom_def_assoc, tensorHom_mul, reassoc_of% hn,
      ← tensorHom_def'_assoc]

end Checks.CoendCommutative
