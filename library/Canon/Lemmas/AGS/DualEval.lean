import Canon.Lemmas.AGS.ConjLeft
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Evaluated maps and their composites

For an object `V` with a right dual, a map `g : X ⟶ V ⊗ W` gives the map
`dualEval V g : Vᘁ ⊗ X ⟶ W`, its transpose.  Two such maps, applied one after the other, are the
braiding of the first pair of legs past the dual of the second, followed by the double transpose
of a composite of the two maps.

## Main results

* `CategoryTheory.BraidedCategory.dualEval`: the transpose.
* `dualEval_mate`: the transpose and the mate of a morphism.
* `whiskerLeft_dualEval_comp_dualEval`: the composite of two transposes.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The transpose `Vᘁ ⊗ X ⟶ W` of a map `X ⟶ V ⊗ W`. -/
abbrev dualEval (V : C) [HasRightDual V] {X W : C} (g : X ⟶ V ⊗ W) : (Vᘁ : C) ⊗ X ⟶ W :=
  (tensorLeftHomEquiv X V (Vᘁ) W).symm g

variable (V : C) [HasRightDual V] {X X' W W' : C}

/-- The transpose, written out. -/
theorem dualEval_eq (g : X ⟶ V ⊗ W) :
    dualEval V g = (Vᘁ : C) ◁ g ≫ (α_ (Vᘁ : C) V W).inv ≫ ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom :=
  rfl

/-- A map into the source passes into the transpose. -/
@[reassoc]
theorem whiskerLeft_dualEval (k : X' ⟶ X) (g : X ⟶ V ⊗ W) :
    (Vᘁ : C) ◁ k ≫ dualEval V g = dualEval V (k ≫ g) := by
  simp only [dualEval_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A map out of the target passes into the transpose. -/
@[reassoc]
theorem dualEval_comp (g : X ⟶ V ⊗ W) (f : W ⟶ W') :
    dualEval V g ≫ f = dualEval V (g ≫ V ◁ f) := by
  simp only [dualEval_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The transpose determines the map. -/
theorem dualEval_injective : Function.Injective (dualEval V : (X ⟶ V ⊗ W) → _) :=
  Equiv.injective _

/-- The mate of `f` before the transpose is `f` after the map. -/
theorem dualEval_mate {V' : C} [HasRightDual V'] (f : V ⟶ V') (g : X ⟶ V ⊗ W) :
    rightAdjointMate f ▷ X ≫ dualEval V g = dualEval V' (g ≫ f ▷ W) := by
  simp only [dualEval_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_middle_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

variable [BraidedCategory C]

/-- The pair of legs `Uᘁ ⊗ U` passes over `Vᘁ`. -/
def legShuffle (U V : C) [HasRightDual U] [HasRightDual V] (Y : C) :
    (Uᘁ : C) ⊗ (U ⊗ ((Vᘁ : C) ⊗ Y)) ≅ (Vᘁ : C) ⊗ ((Uᘁ : C) ⊗ (U ⊗ Y)) :=
  (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)) Y ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

omit [HasRightDual V] in
/-- An evaluation passes a strand: the braiding of the dual and the inverse braiding of the
object agree before the evaluation. -/
theorem braiding_inv_comp_evaluation (U : C) [HasRightDual U] :
    (Uᘁ : C) ◁ (β_ U V).inv ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V =
      𝟙 _ ⊗≫ (β_ (Uᘁ : C) V).hom ▷ U ⊗≫ V ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 V := by
  calc (Uᘁ : C) ◁ (β_ U V).inv ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V
      = (Uᘁ : C) ◁ (β_ U V).inv ⊗≫ (ε_ U (Uᘁ : C) ▷ V ≫ (β_ (𝟙_ C) V).hom) ⊗≫ 𝟙 V := by
        rw [braiding_tensorUnit_left]; monoidal
    _ = (Uᘁ : C) ◁ (β_ U V).inv ⊗≫ ((β_ ((Uᘁ : C) ⊗ U) V).hom ≫ V ◁ ε_ U (Uᘁ : C)) ⊗≫
          𝟙 V := by rw [braiding_naturality_left]
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ ((β_ U V).inv ≫ (β_ U V).hom) ⊗≫ (β_ (Uᘁ : C) V).hom ▷ U ⊗≫
          V ◁ ε_ U (Uᘁ : C) ⊗≫ 𝟙 V := by
        rw [braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [BraidedCategory C] in
/-- The transpose at a tensor product, with the dual `Vᘁ ⊗ Uᘁ`, is the double transpose. -/
theorem dualEval_tensor (U : C) [HasRightDual U] (Z : X ⟶ U ⊗ (V ⊗ W)) :
    @dualEval C _ _ (U ⊗ V) hasRightDualTensor X W (Z ≫ (α_ U V W).inv) =
      (α_ (Vᘁ : C) (Uᘁ : C) X).hom ≫ dualEval V (dualEval U Z) := by
  simp only [dualEval_eq]
  erw [ExactPairing.tensor_evaluation]
  monoidal

/-- **Two transposes in succession**: the pair of legs of the outer one passes over the dual of
the inner one, and what remains is the double transpose of one map. -/
theorem whiskerLeft_dualEval_comp_dualEval (U : C) [HasRightDual U] {W₁ W₂ : C}
    (g : V ⊗ W ⟶ V ⊗ W₁) (h : U ⊗ W₁ ⟶ U ⊗ W₂) :
    (Uᘁ : C) ◁ U ◁ dualEval V g ≫ dualEval U h =
      (legShuffle U V (V ⊗ W)).hom ≫ dualEval V (dualEval U (U ◁ g ≫ conjLeft V h)) := by
  have bend := braiding_inv_comp_evaluation V U
  have slide : (α_ ((Uᘁ : C) ⊗ U) (Vᘁ : C) V).inv ≫ (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ V ≫
      (α_ (Vᘁ : C) ((Uᘁ : C) ⊗ U) V).hom ≫ (Vᘁ : C) ◁ (β_ ((Uᘁ : C) ⊗ U) V).hom ≫
        (α_ (Vᘁ : C) V ((Uᘁ : C) ⊗ U)).inv ≫ ε_ V (Vᘁ : C) ▷ ((Uᘁ : C) ⊗ U) =
      ((Uᘁ : C) ⊗ U) ◁ ε_ V (Vᘁ : C) ≫ (β_ ((Uᘁ : C) ⊗ U) (𝟙_ C)).hom := by
    rw [braiding_naturality_right, braiding_tensor_right_hom]
    simp only [Category.assoc]
  symm
  simp only [dualEval_eq, legShuffle, conjLeft, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ (V ⊗ W) ≫
          ((Vᘁ : C) ⊗ ((Uᘁ : C) ⊗ U)) ◁ g) ⊗≫
        (Vᘁ : C) ◁ (Uᘁ : C) ◁ (β_ U V).hom ▷ W₁ ⊗≫ (Vᘁ : C) ◁ (Uᘁ : C) ◁ V ◁ h ⊗≫
        (Vᘁ : C) ◁ ((Uᘁ : C) ◁ (β_ U V).inv ⊗≫ ε_ U (Uᘁ : C) ▷ V ⊗≫ 𝟙 V) ▷ W₂ ⊗≫
        ε_ V (Vᘁ : C) ▷ W₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (((Uᘁ : C) ⊗ U) ⊗ (Vᘁ : C)) ◁ g ⊗≫
        (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ V ▷ W₁ ⊗≫
        (Vᘁ : C) ◁ (Uᘁ : C) ◁ (β_ U V).hom ▷ W₁ ⊗≫
        (Vᘁ : C) ◁ (((Uᘁ : C) ⊗ V) ◁ h ≫ (β_ (Uᘁ : C) V).hom ▷ (U ⊗ W₂)) ⊗≫
        (Vᘁ : C) ◁ V ◁ ε_ U (Uᘁ : C) ▷ W₂ ⊗≫ ε_ V (Vᘁ : C) ▷ W₂ ⊗≫ 𝟙 _ := by
      rw [bend, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (((Uᘁ : C) ⊗ U) ⊗ (Vᘁ : C)) ◁ g ⊗≫
        (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ V ▷ W₁ ⊗≫
        (Vᘁ : C) ◁ ((Uᘁ : C) ◁ (β_ U V).hom ⊗≫ (β_ (Uᘁ : C) V).hom ▷ U) ▷ W₁ ⊗≫
        ((((Vᘁ : C) ⊗ V) ◁ ((Uᘁ : C) ◁ h ⊗≫ ε_ U (Uᘁ : C) ▷ W₂ ⊗≫ 𝟙 _)) ≫
          ε_ V (Vᘁ : C) ▷ W₂) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (((Uᘁ : C) ⊗ U) ⊗ (Vᘁ : C)) ◁ g ⊗≫
        ((α_ ((Uᘁ : C) ⊗ U) (Vᘁ : C) V).inv ≫ (β_ ((Uᘁ : C) ⊗ U) (Vᘁ : C)).hom ▷ V ≫
          (α_ (Vᘁ : C) ((Uᘁ : C) ⊗ U) V).hom ≫ (Vᘁ : C) ◁ (β_ ((Uᘁ : C) ⊗ U) V).hom ≫
          (α_ (Vᘁ : C) V ((Uᘁ : C) ⊗ U)).inv ≫ ε_ V (Vᘁ : C) ▷ ((Uᘁ : C) ⊗ U)) ▷ W₁ ⊗≫
        (Uᘁ : C) ◁ h ⊗≫ ε_ U (Uᘁ : C) ▷ W₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, braiding_tensor_left_hom (Uᘁ : C) U V]; monoidal
    _ = _ := by
      rw [slide, braiding_tensorUnit_right]; monoidal

/-- The transpose of a map carried past `P`: the legs pass over `P` and the map is transposed. -/
theorem dualEval_conjLeft (P : C) {Q Q' : C} (h : V ⊗ Q ⟶ V ⊗ Q') :
    (α_ (Vᘁ : C) V (P ⊗ Q)).hom ≫ dualEval V (conjLeft P h) =
      (α_ ((Vᘁ : C) ⊗ V) P Q).inv ≫ (β_ ((Vᘁ : C) ⊗ V) P).hom ▷ Q ≫
        (α_ P ((Vᘁ : C) ⊗ V) Q).hom ≫
        P ◁ ((α_ (Vᘁ : C) V Q).hom ≫ dualEval V h) := by
  have bend := braiding_inv_comp_evaluation P V
  simp only [dualEval_eq, conjLeft]
  calc _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (β_ V P).hom ▷ Q ⊗≫ (Vᘁ : C) ◁ P ◁ h ⊗≫
        ((Vᘁ : C) ◁ (β_ V P).inv ⊗≫ ε_ V (Vᘁ : C) ▷ P ⊗≫ 𝟙 P) ▷ Q' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (β_ V P).hom ▷ Q ⊗≫
          (((Vᘁ : C) ⊗ P) ◁ h ≫ (β_ (Vᘁ : C) P).hom ▷ (V ⊗ Q')) ⊗≫
          P ◁ ε_ V (Vᘁ : C) ▷ Q' ⊗≫ 𝟙 _ := by
        rw [bend]; monoidal
    _ = _ := by
        rw [whisker_exchange, braiding_tensor_left_hom (Vᘁ : C) V P]
        monoidal

end CategoryTheory.BraidedCategory
