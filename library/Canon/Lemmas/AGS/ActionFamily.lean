import Canon.AGS.Monodromy
import Canon.Lemmas.AGS.MatrixAction
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Properties of multiplicative families of operators

* `AGS.isActionFamily_matrixOperator`: the operators of an action of the coend algebra form a
  multiplicative family.
* `AGS.IsActionFamily.isIso`: in a category with right duals the members of a multiplicative
  family are invertible.
* `AGS.matrixOperator_monodromy_mul`: the operator of a product of monodromies is the composite
  of the operators.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The operators of an action of the coend algebra form a multiplicative family. -/
theorem isActionFamily_matrixOperator (F : CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {W : C} (act : F.X ⊗ W ⟶ W)
    (hmul : F.mul ▷ W ≫ act = (α_ F.X F.X W).hom ≫ F.X ◁ act ≫ act)
    (hone : F.one ▷ W ≫ act = (λ_ W).hom) :
    IsActionFamily fun V => matrixOperator act (F.ι V) where
  natural f := natural_matrixOperator F act f
  tensor U V := by
    have hinst : @matrixOperator C _ _ _ _ _ act (U ⊗ V) hasRightDualTensor
        (@CoendAlgebra.ι C _ _ _ F (U ⊗ V) hasRightDualTensor) =
        matrixOperator act (F.ι (U ⊗ V)) := by
      have h := @natural_matrixOperator C _ _ _ F W W act (U ⊗ V) (U ⊗ V) _ hasRightDualTensor
        (𝟙 (U ⊗ V))
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h
      exact h
    have key := congrArg (fun k => (F.ι U ⊗ₘ F.ι V) ▷ W ≫ k) hmul
    rw [leg_comp_leg, ← comp_whiskerRight_assoc, F.mul_ι] at key
    erw [comp_whiskerRight, Category.assoc,
      @whiskerRight_comp_eq C _ _ _ _ _ act (U ⊗ V) hasRightDualTensor
        (@CoendAlgebra.ι C _ _ _ F (U ⊗ V) hasRightDualTensor)] at key
    rw [hinst] at key
    rw [show matrixOperator act (F.ι (U ⊗ V)) =
      (α_ U V W).hom ≫ ((α_ U V W).inv ≫ matrixOperator act (F.ι (U ⊗ V)) ≫ (α_ U V W).hom) ≫
        (α_ U V W).inv by simp] at key ⊢
    erw [← whiskerLeft_dualEval, dualEval_tensor] at key
    have hb := coendBraid_eq_legShuffle (C := C) U V W
    refine congrArg (fun k => (α_ U V W).hom ≫ k ≫ (α_ U V W).inv) ?_
    apply dualEval_injective U
    apply dualEval_injective V
    rw [← cancel_epi (legBracket U V W ≫ (legShuffle U V (V ⊗ W)).hom)]
    conv_lhs => rw [← hb]
    simp only [legBracket, Category.assoc] at key ⊢
    exact key
  unit := by
    have hinst : @matrixOperator C _ _ _ _ _ act (𝟙_ C) hasRightDualUnit
        (@CoendAlgebra.ι C _ _ _ F (𝟙_ C) hasRightDualUnit) =
          @matrixOperator C _ _ _ _ _ act (𝟙_ C) (RightRigidCategory.rightDual _)
            (@CoendAlgebra.ι C _ _ _ F (𝟙_ C) (RightRigidCategory.rightDual _)) := by
      have h := @natural_matrixOperator C _ _ _ F W W act (𝟙_ C) (𝟙_ C)
        (RightRigidCategory.rightDual _) hasRightDualUnit
        (𝟙 (𝟙_ C))
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h
      exact h
    refine hinst.symm.trans (matrixOperator_eq _ _ ?_)
    rw [F.one_eq, comp_whiskerRight_assoc] at hone
    rw [← cancel_epi ((λ_ (𝟙_ C)).inv ▷ W)]
    erw [hone]
    rw [dualEval_eq]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have e : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    erw [e]
    monoidal

/-- The members of a multiplicative family are invertible: the inverse at `V` is read off the
member at the dual of `V`. -/
theorem IsActionFamily.isIso {W : C} {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ)
    (V : C) : IsIso (φ V) := by
  have hε := hφ.natural (ε_ V (Vᘁ : C))
  rw [hφ.unit, Category.comp_id, hφ.tensor] at hε
  have hη := hφ.natural (η_ V (Vᘁ : C))
  rw [hφ.unit, Category.id_comp, hφ.tensor] at hη
  let ψ : V ⊗ W ⟶ V ⊗ W := tensorLeftHomEquiv (V ⊗ W) V (Vᘁ : C) W
    (conjLeft V (φ (Vᘁ : C)) ≫ (α_ (Vᘁ : C) V W).inv ≫ ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom)
  have h₁ : φ V ≫ ψ = 𝟙 _ := by
    apply dualEval_injective V
    rw [← whiskerLeft_dualEval]
    rw [show dualEval V ψ = _ from Equiv.symm_apply_apply _ _, dualEval_eq]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [← cancel_epi (α_ (Vᘁ : C) V W).hom, Iso.hom_inv_id_assoc]
    conv_rhs => rw [hε]
    simp only [Category.assoc]
  let swap : ExactPairing (Vᘁ : C) V :=
    @exactPairing_swap C _ _ (reverseBraiding C) V (Vᘁ : C) _
  have hswap : @ExactPairing.coevaluation C _ _ (Vᘁ : C) V swap =
      η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom := rfl
  let ψ' : V ⊗ W ⟶ V ⊗ W := (tensorLeftHomEquiv W (Vᘁ : C) V (V ⊗ W)).symm
    ((λ_ W).inv ≫ η_ V (Vᘁ : C) ▷ W ≫ (α_ V (Vᘁ : C) W).hom ≫ V ◁ φ (Vᘁ : C) ≫
      (α_ V (Vᘁ : C) W).inv ≫ (β_ V (Vᘁ : C)).hom ▷ W ≫ (α_ (Vᘁ : C) V W).hom)
  have h₂ : ψ' ≫ φ V = 𝟙 _ := by
    apply (tensorLeftHomEquiv W (Vᘁ : C) V (V ⊗ W)).injective
    rw [tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, hswap, comp_whiskerRight, Category.assoc]
    have hc : (α_ V (Vᘁ : C) W).inv ≫ (β_ V (Vᘁ : C)).hom ▷ W ≫ (α_ (Vᘁ : C) V W).hom ≫
        (Vᘁ : C) ◁ φ V = conjLeft (Vᘁ : C) (φ V) ≫ (α_ V (Vᘁ : C) W).inv ≫
          (β_ V (Vᘁ : C)).hom ▷ W ≫ (α_ (Vᘁ : C) V W).hom := by
      simp [conjLeft]
    rw [hc]
    have e := congrArg (fun k => (λ_ W).inv ≫ k ≫ (β_ V (Vᘁ : C)).hom ▷ W ≫
      (α_ (Vᘁ : C) V W).hom) hη
    simp only [Category.assoc] at e
    exact e
  have h : ψ' = ψ := by
    rw [← Category.comp_id ψ', ← h₁, ← Category.assoc, h₂, Category.id_comp]
  exact ⟨ψ, h₁, h ▸ h₂⟩

omit [BraidedCategory C] in
/-- The operator of a product of monodromies is the composite of the operators. -/
theorem matrixOperator_monodromy_mul {A W : C} [MonObj A] (act : A ⊗ W ⟶ W)
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act) (M N : Monodromy A) (V : C) :
    matrixOperator act ((M * N) V) = matrixOperator act (N V) ≫ matrixOperator act (M V) := by
  let _ := matrixComonoid V
  refine matrixOperator_eq _ _ ?_
  let m : (Vᘁ : C) ⊗ V ⟶ A := M V
  let n : (Vᘁ : C) ⊗ V ⟶ A := N V
  change (((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ m ▷ _ ≫ A ◁ n ≫ μ[A]) ▷ W ≫
    act = (α_ (Vᘁ : C) V W).hom ≫
      dualEval V (matrixOperator act n ≫ matrixOperator act m)
  simp only [comp_whiskerRight, monoidalComp, Category.assoc, Category.id_comp]
  rw [hmul, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerRight_comp_eq act n, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    whiskerRight_comp_eq act m]
  generalize matrixOperator act n = g
  generalize matrixOperator act m = h
  calc _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((λ_ (V ⊗ W)).inv ≫ η_ V (Vᘁ : C) ▷ (V ⊗ W) ≫ (α_ _ _ _).hom ≫
        V ◁ dualEval V g) ⊗≫ dualEval V h := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ g ⊗≫ dualEval V h := by
        rw [show (λ_ (V ⊗ W)).inv ≫ η_ V (Vᘁ : C) ▷ (V ⊗ W) ≫ (α_ _ _ _).hom ≫
          V ◁ dualEval V g = g from
            (tensorLeftHomEquiv (V ⊗ W) V (Vᘁ : C) W).apply_symm_apply g]
    _ = _ := by rw [← whiskerLeft_dualEval]; monoidal

omit [BraidedCategory C] in
/-- The operator of the unit monodromy is the identity. -/
theorem matrixOperator_monodromy_one {A W : C} [MonObj A] (act : A ⊗ W ⟶ W)
    (hone : η[A] ▷ W ≫ act = (λ_ W).hom) (V : C) :
    matrixOperator act ((1 : Monodromy A) V) = 𝟙 _ := by
  let _ := matrixComonoid V
  refine matrixOperator_eq _ _ ?_
  change (ε_ V (Vᘁ : C) ≫ η[A]) ▷ W ≫ act = _
  rw [comp_whiskerRight_assoc, hone, dualEval_eq]
  simp

end AGS
