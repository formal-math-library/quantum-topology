/-
The actions on the dual of a bimodule over a pair of commutative algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Actions
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The dual of a bimodule over a pair

The right dual of the object of a bimodule carries the two actions for which the evaluation is
balanced: `A` reaches the bimodule over the dual, and `B` under the bimodule.

* `DefectTQFT.pairDualLeft`, `DefectTQFT.pairDualRight`: these actions.
* `DefectTQFT.pairDual`: the dual bimodule.
* `DefectTQFT.evaluation_balanced`, `DefectTQFT.coevaluation_cobalanced_left`: the evaluation is
  balanced and the coevaluation cobalanced.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

section Curry

variable {W X : E} [HasRightDual X]

/-- The morphism into the dual of a pairing with `X`. -/
def dualCurry (g : W ⊗ X ⟶ 𝟙_ E) : W ⟶ (Xᘁ : E) :=
  (ρ_ W).inv ≫ W ◁ η_ X (Xᘁ : E) ≫ (α_ W X (Xᘁ : E)).inv ≫ g ▷ (Xᘁ : E) ≫ (λ_ (Xᘁ : E)).hom

/-- The morphism of a pairing gives the pairing back. -/
@[reassoc]
theorem dualCurry_evaluation (g : W ⊗ X ⟶ 𝟙_ E) :
    dualCurry g ▷ X ≫ ε_ X (Xᘁ : E) = g := by
  calc _ = 𝟙 _ ⊗≫ W ◁ η_ X (Xᘁ : E) ▷ X ⊗≫ (g ▷ ((Xᘁ : E) ⊗ X) ≫ 𝟙_ E ◁ ε_ X (Xᘁ : E)) ⊗≫
        𝟙 _ := by
        simp only [dualCurry, comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (η_ X (Xᘁ : E) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X (Xᘁ : E)) ⊗≫ g := by
        rw [← whisker_exchange]; monoidal
    _ = g := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Two morphisms into the dual with the same pairing are equal. -/
theorem dual_ext {f g : W ⟶ (Xᘁ : E)} (h : f ▷ X ≫ ε_ X (Xᘁ : E) = g ▷ X ≫ ε_ X (Xᘁ : E)) :
    f = g := by
  have key : ∀ t : W ⟶ (Xᘁ : E), t = dualCurry (t ▷ X ≫ ε_ X (Xᘁ : E)) := fun t => by
    symm
    calc _ = 𝟙 _ ⊗≫ (W ◁ η_ X (Xᘁ : E) ≫ t ▷ (X ⊗ (Xᘁ : E))) ⊗≫
          ε_ X (Xᘁ : E) ▷ (Xᘁ : E) ⊗≫ 𝟙 _ := by
          simp only [dualCurry, comp_whiskerRight, Category.assoc]; monoidal
      _ = t ≫ ((ρ_ (Xᘁ : E)).inv ≫ ((Xᘁ : E) ◁ η_ X (Xᘁ : E) ≫ (α_ _ _ _).inv ≫
            ε_ X (Xᘁ : E) ▷ (Xᘁ : E)) ≫ (λ_ (Xᘁ : E)).hom) := by
          rw [whisker_exchange]; monoidal
      _ = t := by rw [ExactPairing.coevaluation_evaluation]; simp
  rw [key f, key g, h]

/-- Two morphisms into the product of an object and its dual with the same mate are equal. -/
theorem tensor_dual_ext {f g : W ⟶ X ⊗ (Xᘁ : E)}
    (h : f ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X (Xᘁ : E) ≫ (ρ_ X).hom =
      g ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X (Xᘁ : E) ≫ (ρ_ X).hom) :
    f = g := by
  have key : ∀ t : W ⟶ X ⊗ (Xᘁ : E), t = (ρ_ W).inv ≫ W ◁ η_ X (Xᘁ : E) ≫ (α_ _ _ _).inv ≫
      (t ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X (Xᘁ : E) ≫ (ρ_ X).hom) ▷ (Xᘁ : E) := fun t => by
    symm
    calc _ = 𝟙 _ ⊗≫ (W ◁ η_ X (Xᘁ : E) ≫ t ▷ (X ⊗ (Xᘁ : E))) ⊗≫
          X ◁ ε_ X (Xᘁ : E) ▷ (Xᘁ : E) ⊗≫ 𝟙 _ := by
          simp only [comp_whiskerRight]; monoidal
      _ = t ≫ X ◁ ((ρ_ (Xᘁ : E)).inv ≫ ((Xᘁ : E) ◁ η_ X (Xᘁ : E) ≫ (α_ _ _ _).inv ≫
            ε_ X (Xᘁ : E) ▷ (Xᘁ : E)) ≫ (λ_ (Xᘁ : E)).hom) := by
          rw [whisker_exchange]; monoidal
      _ = t := by rw [ExactPairing.coevaluation_evaluation]; simp
  rw [key f, key g, h]

end Curry

variable [BraidedCategory E] {A B : E} [MonObj A] [MonObj B] (X : Bimod (Mon.mk A) (Mon.mk B))
  [HasRightDual X.X]

/-- `A` acts on the dual by passing over it and acting on the bimodule. -/
def pairDualLeft : A ⊗ (X.Xᘁ : E) ⟶ (X.Xᘁ : E) :=
  dualCurry ((β_ A (X.Xᘁ : E)).hom ▷ X.X ≫ (α_ (X.Xᘁ : E) A X.X).hom ≫
    (X.Xᘁ : E) ◁ X.actLeft ≫ ε_ X.X (X.Xᘁ : E))

/-- `B` acts on the dual by passing under the bimodule and acting on it. -/
def pairDualRight : (X.Xᘁ : E) ⊗ B ⟶ (X.Xᘁ : E) :=
  dualCurry ((α_ (X.Xᘁ : E) B X.X).hom ≫ (X.Xᘁ : E) ◁ (β_ X.X B).inv ≫
    (X.Xᘁ : E) ◁ X.actRight ≫ ε_ X.X (X.Xᘁ : E))

/-- The unit of `A` fixes the dual. -/
theorem pairDualLeft_one : η[A] ▷ (X.Xᘁ : E) ≫ pairDualLeft X = (λ_ (X.Xᘁ : E)).hom := by
  refine dual_ext ?_
  rw [comp_whiskerRight_assoc, pairDualLeft, dualCurry_evaluation, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, bimod_one_actLeft, braiding_tensorUnit_left]
  monoidal

/-- The unit of `B` fixes the dual. -/
theorem pairDualRight_one : (X.Xᘁ : E) ◁ η[B] ≫ pairDualRight X = (ρ_ (X.Xᘁ : E)).hom := by
  refine dual_ext ?_
  rw [comp_whiskerRight_assoc, pairDualRight, dualCurry_evaluation,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, braiding_inv_naturality_left,
    whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc (X.Xᘁ : E) (X.X ◁ η[B]),
    bimod_actRight_one, braiding_inv_tensorUnit_right]
  monoidal

/-- The action of `A` on the dual is associative. -/
theorem pairDualLeft_mul [IsCommMonObj A] :
    μ[A] ▷ (X.Xᘁ : E) ≫ pairDualLeft X =
      (α_ A A (X.Xᘁ : E)).hom ≫ A ◁ pairDualLeft X ≫ pairDualLeft X := by
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  simp only [pairDualLeft, dualCurry_evaluation]
  rw [← pairDualLeft]
  rw [← comp_whiskerRight_assoc (A ◁ pairDualLeft X), braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [pairDualLeft, dualCurry_evaluation]
  have hm : A ◁ X.actLeft ≫ X.actLeft = (α_ A A X.X).inv ≫ μ[A] ▷ X.X ≫ X.actLeft := by
    rw [bimod_mul_actLeft, Iso.inv_hom_id_assoc]
  conv_lhs => rw [← IsCommMonObj.mul_comm A]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (X.Xᘁ : E)
      (A ◁ X.actLeft), hm, ← comp_whiskerRight_assoc (μ[A] ▷ (X.Xᘁ : E)),
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The action of `B` on the dual is associative. -/
theorem pairDualRight_mul [IsCommMonObj B] :
    (X.Xᘁ : E) ◁ μ[B] ≫ pairDualRight X =
      (α_ (X.Xᘁ : E) B B).inv ≫ pairDualRight X ▷ B ≫ pairDualRight X := by
  have hr : X.actRight ▷ B ≫ X.actRight = (α_ X.X B B).hom ≫ X.X ◁ μ[B] ≫ X.actRight := by
    rw [bimod_actRight_mul, Iso.hom_inv_id_assoc]
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc, pairDualRight, dualCurry_evaluation]
  rw [← pairDualRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  simp only [pairDualRight, dualCurry_evaluation]
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (X.Xᘁ : E) (B ◁ X.actRight), braiding_inv_naturality_right,
    whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc (X.Xᘁ : E) (X.actRight ▷ B), hr]
  conv_lhs => rw [← IsCommMonObj.mul_comm' B]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (X.Xᘁ : E) (μ[B] ▷ X.X), braiding_inv_naturality_left,
    whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc (X.Xᘁ : E) ((β_ B B).inv ▷ X.X),
    braiding_inv_naturality_left, braiding_tensor_right_inv, braiding_tensor_left_inv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The two actions on the dual commute. -/
theorem pairDual_middle :
    pairDualLeft X ▷ B ≫ pairDualRight X =
      (α_ A (X.Xᘁ : E) B).hom ≫ A ◁ pairDualRight X ≫ pairDualLeft X := by
  refine dual_ext ?_
  simp only [comp_whiskerRight, Category.assoc]
  simp only [pairDualLeft, pairDualRight, dualCurry_evaluation]
  rw [← pairDualLeft, ← pairDualRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc (A ◁ pairDualRight X), braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [pairDualLeft, pairDualRight, dualCurry_evaluation]
  rw [whisker_exchange_assoc (β_ A (X.Xᘁ : E)).hom, associator_naturality_right_assoc,
    associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (X.Xᘁ : E) (B ◁ X.actLeft), braiding_inv_naturality_right,
    whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc (X.Xᘁ : E) (X.actLeft ▷ B), bimod_middle,
    braiding_tensor_left_inv, braiding_tensor_right_hom]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc (β_ A (X.Xᘁ : E)).hom, associator_naturality_right_assoc]
  trans (α_ (A ⊗ (X.Xᘁ : E)) B X.X).hom ≫ (β_ A (X.Xᘁ : E)).hom ▷ (B ⊗ X.X) ≫
    (α_ (X.Xᘁ : E) A (B ⊗ X.X)).hom ≫ (X.Xᘁ : E) ◁ (α_ A B X.X).inv ≫
      (X.Xᘁ : E) ◁ ((β_ A B).hom ≫ (β_ A B).inv) ▷ X.X ≫ (X.Xᘁ : E) ◁ (α_ A B X.X).hom ≫
        (X.Xᘁ : E) ◁ A ◁ (β_ X.X B).inv ≫ (X.Xᘁ : E) ◁ A ◁ X.actRight ≫
          (X.Xᘁ : E) ◁ X.actLeft ≫ ε_ X.X (X.Xᘁ : E)
  · simp only [Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      whiskerLeft_inv_hom_assoc]
  · monoidal

variable [IsCommMonObj A] [IsCommMonObj B]

/-- The dual of a bimodule, acted on so that the evaluation is balanced. -/
abbrev pairDual : Bimod (Mon.mk A) (Mon.mk B) where
  X := (X.Xᘁ : E)
  actLeft := pairDualLeft X
  actRight := pairDualRight X
  one_actLeft := pairDualLeft_one X
  left_assoc := pairDualLeft_mul X
  actRight_one := pairDualRight_one X
  right_assoc := pairDualRight_mul X
  middle_assoc := pairDual_middle X

/-- The evaluation is balanced. -/
theorem evaluation_balanced : IsBalancedOverPair (pairDual X) X (ε_ X.X (X.Xᘁ : E)) := by
  constructor
  · change ((α_ A (X.Xᘁ : E) X.X).inv ≫ pairDualLeft X ▷ X.X) ≫ _ = ((α_ A (X.Xᘁ : E) X.X).inv ≫
      (β_ A (X.Xᘁ : E)).hom ▷ X.X ≫ (α_ (X.Xᘁ : E) A X.X).hom ≫ (X.Xᘁ : E) ◁ X.actLeft) ≫ _
    simp only [pairDualLeft, Category.assoc, dualCurry_evaluation]
  · change ((α_ (X.Xᘁ : E) X.X B).hom ≫ (X.Xᘁ : E) ◁ (β_ X.X B).hom ≫
      (α_ (X.Xᘁ : E) B X.X).inv ≫ pairDualRight X ▷ X.X) ≫ _ =
        ((α_ (X.Xᘁ : E) X.X B).hom ≫ (X.Xᘁ : E) ◁ X.actRight) ≫ _
    simp only [pairDualRight, Category.assoc, dualCurry_evaluation, Iso.inv_hom_id_assoc]
    rw [whiskerLeft_hom_inv_assoc]

/-- After the coevaluation the two actions of `A` agree. -/
theorem coevaluation_cobalanced_left :
    A ◁ η_ X.X (X.Xᘁ : E) ≫ pairLeftFst X (pairDual X) =
      A ◁ η_ X.X (X.Xᘁ : E) ≫ pairLeftSnd X (pairDual X) := by
  change A ◁ η_ X.X (X.Xᘁ : E) ≫ (α_ A X.X (X.Xᘁ : E)).inv ≫ X.actLeft ▷ (X.Xᘁ : E) =
    A ◁ η_ X.X (X.Xᘁ : E) ≫ (α_ A X.X (X.Xᘁ : E)).inv ≫ (β_ A X.X).hom ▷ (X.Xᘁ : E) ≫
      (α_ X.X A (X.Xᘁ : E)).hom ≫ X.X ◁ pairDualLeft X
  refine tensor_dual_ext ?_
  trans (ρ_ A).hom ▷ X.X ≫ X.actLeft
  · calc _ = 𝟙 _ ⊗≫ A ◁ η_ X.X (X.Xᘁ : E) ▷ X.X ⊗≫
          (X.actLeft ▷ ((X.Xᘁ : E) ⊗ X.X) ≫ X.X ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ _ _ _).hom ≫ X.X ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫
          X.actLeft := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  · symm
    calc _ = 𝟙 _ ⊗≫ (A ◁ η_ X.X (X.Xᘁ : E)) ▷ X.X ⊗≫ (β_ A X.X).hom ▷ (X.Xᘁ : E) ▷ X.X ⊗≫
          X.X ◁ (pairDualLeft X ▷ X.X ≫ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ X.X (X.Xᘁ : E) ≫ (β_ A (X.X ⊗ (X.Xᘁ : E))).hom) ▷ X.X ⊗≫
          X.X ◁ ((X.Xᘁ : E) ◁ X.actLeft ≫ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by
        rw [pairDualLeft, dualCurry_evaluation, braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ (A ⊗ X.X) ≫ (X.X ⊗ (X.Xᘁ : E)) ◁ X.actLeft) ⊗≫
          X.X ◁ ε_ X.X (X.Xᘁ : E) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
      _ = 𝟙 _ ⊗≫ X.actLeft ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ _ _ _).hom ≫
          X.X ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- After the coevaluation the two actions of `B` agree. -/
theorem coevaluation_cobalanced_right :
    η_ X.X (X.Xᘁ : E) ▷ B ≫ pairRightFst X (pairDual X) =
      η_ X.X (X.Xᘁ : E) ▷ B ≫ pairRightSnd X (pairDual X) := by
  change η_ X.X (X.Xᘁ : E) ▷ B ≫ (α_ X.X (X.Xᘁ : E) B).hom ≫ X.X ◁ (β_ (X.Xᘁ : E) B).hom ≫
      (α_ X.X B (X.Xᘁ : E)).inv ≫ X.actRight ▷ (X.Xᘁ : E) =
    η_ X.X (X.Xᘁ : E) ▷ B ≫ (α_ X.X (X.Xᘁ : E) B).hom ≫ X.X ◁ pairDualRight X
  refine tensor_dual_ext ?_
  trans (λ_ B).hom ▷ X.X ≫ (β_ X.X B).inv ≫ X.actRight
  · have h : (β_ (X.Xᘁ : E) B).hom ▷ X.X ≫ (α_ B (X.Xᘁ : E) X.X).hom ≫
        B ◁ ε_ X.X (X.Xᘁ : E) =
        (α_ (X.Xᘁ : E) B X.X).hom ≫ (X.Xᘁ : E) ◁ (β_ X.X B).inv ≫
          (α_ (X.Xᘁ : E) X.X B).inv ≫ ε_ X.X (X.Xᘁ : E) ▷ B ≫ (β_ (𝟙_ E) B).hom := by
      rw [braiding_naturality_left, braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
    calc _ = 𝟙 _ ⊗≫ η_ X.X (X.Xᘁ : E) ▷ B ▷ X.X ⊗≫ X.X ◁ (β_ (X.Xᘁ : E) B).hom ▷ X.X ⊗≫
          (X.actRight ▷ ((X.Xᘁ : E) ⊗ X.X) ≫ X.X ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ X.X (X.Xᘁ : E) ▷ B ▷ X.X ⊗≫ X.X ◁ ((β_ (X.Xᘁ : E) B).hom ▷ X.X ≫
          (α_ B (X.Xᘁ : E) X.X).hom ≫ B ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ X.actRight := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ (B ⊗ X.X) ≫ (X.X ⊗ (X.Xᘁ : E)) ◁ (β_ X.X B).inv) ⊗≫
          X.X ◁ ε_ X.X (X.Xᘁ : E) ▷ B ⊗≫ X.actRight := by
        rw [h, braiding_tensorUnit_left]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X.X B).inv ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ _ _ _).hom ≫
          X.X ◁ ε_ X.X (X.Xᘁ : E)) ▷ B ⊗≫ X.actRight := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  · symm
    calc _ = 𝟙 _ ⊗≫ η_ X.X (X.Xᘁ : E) ▷ B ▷ X.X ⊗≫
          X.X ◁ (pairDualRight X ▷ X.X ≫ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ (B ⊗ X.X) ≫
          (X.X ⊗ (X.Xᘁ : E)) ◁ ((β_ X.X B).inv ≫ X.actRight)) ⊗≫
          X.X ◁ ε_ X.X (X.Xᘁ : E) ⊗≫ 𝟙 _ := by
        rw [pairDualRight, dualCurry_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ X.X B).inv ≫ X.actRight) ⊗≫ (η_ X.X (X.Xᘁ : E) ▷ X.X ≫ (α_ _ _ _).hom ≫
          X.X ◁ ε_ X.X (X.Xᘁ : E)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

end DefectTQFT
