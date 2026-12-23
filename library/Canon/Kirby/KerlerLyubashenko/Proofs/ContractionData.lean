/-
The coend, the element and the natural endomorphism that evaluate Kirby diagrams.
-/
import Canon.Lemmas.TensorCat.LyubashenkoEndFourier
import Canon.Lyubashenko.Proofs.Contraction.AbsorbIntegral
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The data of the contraction of Kirby diagrams

A normalised two-sided integral and cointegral `l`, `L` of Lyubashenko's end `E` make `E` the
coend of `X* ⊗ X`: a leg sends `x ⊗ f` to the element that acts on `y` by evaluating `x` against
the first factor of `h(f ⊗ y)`, with `h` the action of `L`.  In this form the element put in at a
minimum is the unit of `E`, the antipode reverses the legs and the counit evaluates at `L`.

## Main definitions

* `Kirby.KL.otherRibbonCategory`: a ribbon category in the sense of `Canon.RibbonCategory`.
* `Kirby.KL.turnedLeg`: the leg `X ⊗ X* ⟶ E`.

## Main results

* `Kirby.KL.exists_contractionData`: the data and the properties that the moves use.
-/

open CategoryTheory MonoidalCategory Limits BraidedCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction
open CategoryTheory.RibbonCategory.LyubashenkoEnd

noncomputable section

attribute [local instance 1100] RightRigidCategory.rightDual

namespace Kirby.KL

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [CategoryTheory.RibbonCategory C]

variable (C) in
/-- A ribbon category, in the sense of `Canon.RibbonCategory`. -/
@[reducible]
def otherRibbonCategory : Canon.RibbonCategory C where
  twist := BalancedCategory.twist
  twist_naturality := BalancedCategory.twist_naturality
  twist_tensor := BalancedCategory.twist_tensor
  twist_rightDual := CategoryTheory.RibbonCategory.twist_rightDual

variable [Canon.RibbonCategory C] (E : CategoryTheory.RibbonCategory.LyubashenkoEnd C)

/-- The leg `x ⊗ f ↦ x(L₁ f) L₂` on a pair whose left strand points up. -/
def turnedLeg (L : 𝟙_ C ⟶ E.obj) (X : C) : X ⊗ (Xᘁ : C) ⟶ E.obj :=
  X ◁ E.elementCoaction (L ≫ E.comul) (Xᘁ : C) ≫ (α_ _ _ _).inv ≫
    leftEvaluation X ▷ E.obj ≫ (λ_ E.obj).hom

/-- The leg acts by evaluating against the action of the element. -/
theorem turnedLeg_action (L : 𝟙_ C ⟶ E.obj) (X Y : C) :
    turnedLeg E L X ▷ Y ≫ E.action Y = (α_ _ _ _).hom ≫
      X ◁ E.elementAction L ((Xᘁ : C) ⊗ Y) ≫ (α_ _ _ _).inv ≫ leftEvaluation X ▷ Y ≫
        (λ_ Y).hom := by
  calc turnedLeg E L X ▷ Y ≫ E.action Y
      = 𝟙 _ ⊗≫ X ◁ E.elementCoaction (L ≫ E.comul) (Xᘁ : C) ▷ Y ⊗≫
          (leftEvaluation X ▷ (E.obj ⊗ Y) ≫ 𝟙_ C ◁ E.action Y) ⊗≫ 𝟙 _ := by
        simp only [turnedLeg]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (E.elementCoaction (L ≫ E.comul) (Xᘁ : C) ▷ Y ≫ (α_ _ _ _).hom ≫
          (Xᘁ : C) ◁ E.action Y) ⊗≫ leftEvaluation X ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [E.elementCoaction_comul_action]; monoidal

omit [CategoryTheory.RibbonCategory C] in
/-- The evaluation of a product, turned, is the nested turned evaluation. -/
theorem leftEvaluation_tensor (A U : C) :
    (A ⊗ U) ◁ (rightDualTensorIso A U).inv ≫ leftEvaluation (A ⊗ U) =
      𝟙 _ ⊗≫ A ◁ leftEvaluation U ▷ (Aᘁ : C) ⊗≫ leftEvaluation A := by
  have hev : (rightDualTensorIso A U).inv ▷ (A ⊗ U) ≫ ε_ (A ⊗ U) ((A ⊗ U)ᘁ : C) =
      𝟙 _ ⊗≫ (Uᘁ : C) ◁ ε_ A (Aᘁ : C) ▷ U ⊗≫ ε_ U (Uᘁ : C) := by
    have := @rightAdjointMate_comp_evaluation C _ _ (A ⊗ U) (A ⊗ U) _
      ⟨(Uᘁ : C) ⊗ (Aᘁ : C)⟩ (𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
    exact this
  rw [leftEvaluation, whisker_exchange_assoc, braiding_naturality_right_assoc, hev,
    tensor_twistedEvaluation (twist_tensor A U)]
  rfl

omit [CategoryTheory.RibbonCategory C] in
/-- The twist of the unit object is trivial. -/
theorem twist_unit : (twist (𝟙_ C)).hom = 𝟙 _ :=
  BalancedCategory.twist_unit_of_tensor twist twist_naturality twist_tensor

omit [CategoryTheory.RibbonCategory C] in
/-- Twists and inverse braidings on two strands are the inverse twist of the pair. -/
theorem twist_inv_pair (X W : C) :
    (β_ W X).inv ≫ (twist W).inv ▷ X ≫ (β_ X W).inv ≫ (twist X).inv ▷ W =
      (twist (X ⊗ W)).inv := by
  rw [← cancel_epi (twist (X ⊗ W)).hom, Iso.hom_inv_id, twist_tensor X W]
  simp only [Category.assoc, MonoidalCategory.tensorHom_def']
  rw [← cancel_epi (β_ X W).inv]
  simp only [Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← cancel_epi (β_ W X).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [braiding_inv_naturality_left_assoc, braiding_inv_naturality_right_assoc,
    whisker_exchange_assoc, hom_inv_whiskerRight_assoc, braiding_inv_naturality_right_assoc]
  simp

variable {E} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- Twisting and turning a leg and applying the antipode gives the leg with the evaluation
itself. -/
theorem turnedLeg_antipode {S : E.obj ⟶ E.obj}
    (hS : ∀ X : C, (Xᘁ : C) ◁ (S ▷ X ≫ E.action X) ≫ ε_ X (Xᘁ : C) =
      (α_ _ _ _).inv ≫ ((β_ E.obj (Xᘁ : C)).inv ≫ E.action (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C))
    (hp : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
      E.elementAction L U ▷ V ≫ p = U ◁ E.elementAction L V ≫ p) (X : C) :
    turnedLeg E L X ≫ S =
      (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ E.fourierLeg L X := by
  refine E.hom_ext_action fun Y => eq_of_whiskerLeft_evaluation_rightDual _ _ ?_
  -- both sides as morphisms `Y* ⊗ X ⊗ X* ⟶ Y*`
  have hl : (β_ (X ⊗ (Xᘁ : C)) (Yᘁ : C)).inv ≫ turnedLeg E L X ▷ (Yᘁ : C) ≫
      E.action (Yᘁ : C) = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ⊗≫
        E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ▷ X ⊗≫ (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (β_ X (Yᘁ : C)).inv ▷ (Xᘁ : C) ⊗≫
          X ◁ ((β_ (Xᘁ : C) (Yᘁ : C)).inv ≫ E.elementAction L ((Xᘁ : C) ⊗ (Yᘁ : C))) ⊗≫
            leftEvaluation X ▷ (Yᘁ : C) ⊗≫ 𝟙 _ := by
          rw [turnedLeg_action, braiding_tensor_left_inv]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (Yᘁ : C)).inv ▷ (Xᘁ : C) ⊗≫
          X ◁ E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            X ◁ (β_ (Xᘁ : C) (Yᘁ : C)).inv ⊗≫
              (leftEvaluation X ▷ (Yᘁ : C) ≫ (β_ (𝟙_ C) (Yᘁ : C)).hom) ⊗≫ 𝟙 _ := by
          rw [E.elementAction_naturality, braiding_tensorUnit_left]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (Yᘁ : C)).inv ▷ (Xᘁ : C) ⊗≫
          X ◁ E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            X ◁ ((β_ (Xᘁ : C) (Yᘁ : C)).inv ≫ (β_ (Xᘁ : C) (Yᘁ : C)).hom) ⊗≫
              (β_ X (Yᘁ : C)).hom ▷ (Xᘁ : C) ⊗≫ (Yᘁ : C) ◁ leftEvaluation X ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (Yᘁ : C)).inv ▷ (Xᘁ : C) ⊗≫
          (X ◁ E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
            (α_ _ _ _).inv ≫ (β_ X (Yᘁ : C)).hom ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫
              (Yᘁ : C) ◁ ((twist X).hom ▷ (Xᘁ : C))) ⊗≫
            (Yᘁ : C) ◁ ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, leftEvaluation]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X (Yᘁ : C)).inv ▷ (Xᘁ : C) ⊗≫
          (X ◁ E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
            (twist X).hom ▷ ((Yᘁ : C) ⊗ (Xᘁ : C))) ⊗≫
            ((α_ _ _ _).inv ≫ (β_ X (Yᘁ : C)).hom ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫
              (Yᘁ : C) ◁ (β_ X (Xᘁ : C)).hom ≫ (α_ _ _ _).inv) ⊗≫
            (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
          rw [← associator_naturality_middle, ← comp_whiskerRight_assoc,
            ← braiding_naturality_left]
          monoidal
      _ = 𝟙 _ ⊗≫ ((β_ X (Yᘁ : C)).inv ≫ (twist X).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C) ⊗≫
          (X ◁ E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
            (β_ X ((Yᘁ : C) ⊗ (Xᘁ : C))).hom) ⊗≫
            (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, ← braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((twist X).hom ▷ (Xᘁ : C)) ⊗≫
          ((β_ X (Yᘁ : C)).inv ≫ (β_ X (Yᘁ : C)).hom) ▷ (Xᘁ : C) ⊗≫
            (Yᘁ : C) ◁ (β_ X (Xᘁ : C)).hom ⊗≫
              E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ▷ X ⊗≫
                (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_right, ← braiding_inv_naturality_right,
            braiding_tensor_right_hom]
          monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  calc _ = (Yᘁ : C) ◁ (turnedLeg E L X ▷ Y) ≫
        (Yᘁ : C) ◁ (S ▷ Y ≫ E.action Y) ≫ ε_ Y (Yᘁ : C) := by simp
    _ = 𝟙 _ ⊗≫ (((Yᘁ : C) ◁ turnedLeg E L X ≫ (β_ E.obj (Yᘁ : C)).inv) ≫
          E.action (Yᘁ : C)) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [hS]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (X ⊗ (Xᘁ : C)) (Yᘁ : C)).inv ≫ turnedLeg E L X ▷ (Yᘁ : C) ≫
          E.action (Yᘁ : C)) ▷ Y ⊗≫ ε_ Y (Yᘁ : C) := by
        rw [braiding_inv_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ ((twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ▷ Y ⊗≫
          (E.elementAction L ((Yᘁ : C) ⊗ (Xᘁ : C)) ▷ (X ⊗ Y) ≫
            (𝟙 _ ⊗≫ (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ Y ⊗≫ ε_ Y (Yᘁ : C))) := by
        rw [hl]; monoidal
    _ = _ := by
        rw [hp]
        simp only [comp_whiskerRight, Category.assoc, E.fourierLeg_action]
        monoidal

variable (hp : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
  E.elementAction L U ▷ V ≫ p = U ◁ E.elementAction L V ≫ p)
  (hL : E.IsTwoSidedCointegral L)

/-- The counit after a leg is the evaluation against the action of the element. -/
theorem turnedLeg_counit (X : C) :
    turnedLeg E L X ≫ E.counit = X ◁ E.elementAction L (Xᘁ : C) ≫ leftEvaluation X := by
  calc turnedLeg E L X ≫ E.counit
      = (ρ_ _).inv ≫ turnedLeg E L X ▷ 𝟙_ C ≫ E.action (𝟙_ C) := by
        rw [E.counit_action, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ (Xᘁ : C)).inv ≫ E.elementAction L ((Xᘁ : C) ⊗ 𝟙_ C)) ⊗≫
          leftEvaluation X ⊗≫ 𝟙 _ := by
        rw [turnedLeg_action]; monoidal
    _ = _ := by rw [E.elementAction_naturality]; monoidal

include hp hL in
/-- An element acted on before a leg leaves the evaluation and the element. -/
theorem elementAction_turnedLeg (X : C) :
    E.elementAction L X ▷ (Xᘁ : C) ≫ turnedLeg E L X =
      (X ◁ E.elementAction L (Xᘁ : C) ≫ leftEvaluation X) ≫ L := by
  refine E.hom_ext_action fun Y => ?_
  rw [comp_whiskerRight, Category.assoc, turnedLeg_action]
  calc _ = 𝟙 _ ⊗≫ (E.elementAction L X ▷ ((Xᘁ : C) ⊗ Y) ≫
        X ◁ E.elementAction L ((Xᘁ : C) ⊗ Y)) ⊗≫ leftEvaluation X ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ E.elementAction L ((Xᘁ : C) ⊗ Y) ⊗≫
          (E.elementAction L X ▷ (Xᘁ : C) ≫ leftEvaluation X) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (E.elementAction L ((Xᘁ : C) ⊗ Y) ≫ E.elementAction L (Xᘁ : C) ▷ Y) ⊗≫
          leftEvaluation X ▷ Y ⊗≫ 𝟙 _ := by
        rw [hp]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ E.elementAction L (Xᘁ : C) ≫ leftEvaluation X) ▷ Y ≫
          𝟙_ C ◁ E.elementAction L Y) ⊗≫ 𝟙 _ := by
        rw [elementAction_tensor hL, MonoidalCategory.tensorHom_def', ← whisker_exchange]
        monoidal
    _ = _ := by simp only [CategoryTheory.RibbonCategory.LyubashenkoEnd.elementAction]; monoidal

omit hp hL in
/-- The leg of the unit object at its coevaluation is the element. -/
theorem coevaluation_turnedLeg :
    η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ turnedLeg E L (𝟙_ C) = L := by
  refine E.hom_ext_action fun Y => ?_
  have hev : leftEvaluation (𝟙_ C) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) := by
    rw [leftEvaluation, twist_unit, id_whiskerRight, Category.id_comp, braiding_tensorUnit_left,
      Category.assoc]
  calc _ = 𝟙 _ ⊗≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ⊗≫
        E.elementAction L (((𝟙_ C)ᘁ : C) ⊗ Y) ⊗≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [comp_whiskerRight, Category.assoc, turnedLeg_action, hev]; monoidal
    _ = (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ⊗≫ 𝟙 (((𝟙_ C)ᘁ : C) ⊗ Y) ≫
          E.elementAction L (((𝟙_ C)ᘁ : C) ⊗ Y)) ⊗≫ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = ((λ_ Y).hom ≫ ((λ_ Y).inv ≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ≫
          (λ_ ((𝟙_ C)ᘁ : C)).hom ▷ Y) ≫ E.elementAction L (((𝟙_ C)ᘁ : C) ⊗ Y)) ⊗≫
            ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ Y).hom ≫ E.elementAction L Y ⊗≫
          (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
            𝟙_ C ◁ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ▷ Y ⊗≫ 𝟙 _ := by
        rw [E.elementAction_naturality]; monoidal
    _ = (λ_ Y).hom ≫ E.elementAction L Y := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal
    _ = _ := by simp [CategoryTheory.RibbonCategory.LyubashenkoEnd.elementAction]

/-- The integral after a leg is the turned evaluation. -/
theorem turnedLeg_integral (hl : E.IsTwoSidedIntegral l) (hLl : L ≫ l = 𝟙 _) (X : C) :
    turnedLeg E L X ≫ l = leftEvaluation X := by
  have h1 : (L ≫ E.comul) ≫ E.obj ◁ l = E.one ≫ (ρ_ E.obj).inv := by
    refine (cancel_mono (ρ_ E.obj).hom).1 ?_
    simp only [Category.assoc, hl.1, reassoc_of% hLl, Iso.inv_hom_id, Category.comp_id]
  have h2 : E.elementCoaction (E.one ≫ (ρ_ E.obj).inv) (Xᘁ : C) = (ρ_ (Xᘁ : C)).inv := by
    calc _ = 𝟙 _ ⊗≫ (E.one ▷ (Xᘁ : C) ≫ E.action (Xᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [CategoryTheory.RibbonCategory.LyubashenkoEnd.elementCoaction,
            braiding_tensorUnit_left]
          monoidal
      _ = _ := by rw [E.one_action]; monoidal
  calc _ = 𝟙 _ ⊗≫ X ◁ E.elementCoaction (L ≫ E.comul) (Xᘁ : C) ⊗≫
        (leftEvaluation X ▷ E.obj ≫ 𝟙_ C ◁ l) ⊗≫ 𝟙 _ := by
        simp only [turnedLeg]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (E.elementCoaction (L ≫ E.comul) (Xᘁ : C) ≫ (Xᘁ : C) ◁ l) ⊗≫
          leftEvaluation X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [E.elementCoaction_comp, h1, h2]; monoidal

/-- The data of the contraction, for a ribbon category in either sense. -/
theorem exists_contractionData_of_finite (k : Type w) [Field k] [Preadditive C] [Linear k C]
    (E : CategoryTheory.RibbonCategory.LyubashenkoEnd C) [FiniteDimensional k (E.obj ⟶ E.obj)]
    {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj} (hl : E.IsTwoSidedIntegral l)
    (hL : E.IsTwoSidedCointegral L) (hLl : L ≫ l = 𝟙 (𝟙_ C)) :
    ∃ (F : C) (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (h : 𝟭 C ⟶ 𝟭 C)
      (φ : F ⟶ 𝟙_ C) (e : E.obj ≅ F),
      IsRightDualCoend F j ∧ IsAbsorbing j α ∧ IsReversalFixed j α ∧ α ≫ φ = 𝟙 (𝟙_ C) ∧
      (∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X = j X ≫ φ ≫
        (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ _ _).hom ≫ j (𝟙_ C))) ∧
      (∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) ∧
      (∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C)) ∧
      (∀ X Y : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X ≫ e.inv ≫ E.π Y =
        ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
          (X ◁ h.app ((Xᘁ : C) ⊗ Y) : X ⊗ ((Xᘁ : C) ⊗ Y) ⟶ X ⊗ ((Xᘁ : C) ⊗ Y)) ▷
            (Yᘁ : C) ⊗≫
            leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫ (λ_ _).hom) ∧
      ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X ≫ e.inv ≫ l =
        leftEvaluation X := by
  obtain ⟨S, hS, hSev, hSg, hgS, h1S, hLS⟩ := exists_antipode_inverse k hl hL hLl
  have hp := elementAction_pairing (elementAction_evaluation hSev hLS)
  set g := antipodeInverse l L with hg
  let j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ E.obj := fun X =>
    (β_ X (Xᘁ : C)).inv ≫ (twist X).inv ▷ (Xᘁ : C) ≫ turnedLeg E L X
  have hj : ∀ X : C,
      (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X = turnedLeg E L X := fun X => by
    simp only [j, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  have hjS : ∀ X, j X ≫ S = E.fourierLeg L X := fun X => by
    simp only [j, Category.assoc, turnedLeg_antipode hSev hp, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  have hjc : IsRightDualCoend E.obj j := by
    have hK := isRightDualCoend_fourierLeg hl hL hLl hS hgS
    refine ⟨fun X Y f => ?_, fun Z φ hφ => ?_⟩
    · have h := congrArg (· ≫ g) (hK.dinatural f)
      simpa [← hjS, hSg] using h
    · obtain ⟨a, ha, hu⟩ := hK.universal φ hφ
      refine ⟨S ≫ a, fun X => by rw [reassoc_of% hjS X, ha], fun b hb => ?_⟩
      rw [← hu (g ≫ b) fun X => by rw [← hjS, Category.assoc, reassoc_of% hSg, hb],
        reassoc_of% hSg]
  have hjX : ∀ X : C, (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ j X ≫ S =
      turnedLeg E L (Xᘁ : C) := fun X => by
    rw [hjS]
    refine E.hom_ext_action fun Y => ?_
    rw [comp_whiskerRight, Category.assoc, E.fourierLeg_action, turnedLeg_action,
      ← doubleDualBackIso_leftEvaluation]
    calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((doubleDualBackIso X).hom ▷ Y ≫
          E.elementAction L (X ⊗ Y)) ⊗≫ ε_ X (Xᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [E.elementAction_naturality]; monoidal
  have ht : (twist (𝟙_ C)).inv = 𝟙 _ := by
    rw [← Category.comp_id (twist (𝟙_ C)).inv, ← twist_unit, Iso.inv_hom_id, twist_unit]
  let nt : E.obj ⟶ E.obj := (twist E.obj).inv
  have hti : ∀ {W W' : C} (f : W ⟶ W'), f ≫ (twist W').inv = (twist W).inv ≫ f := fun f => by
    rw [Iso.eq_inv_comp, ← reassoc_of% twist_naturality f, Iso.hom_inv_id, Category.comp_id]
  have hnt : ∀ {W : C} (f : W ⟶ E.obj), f ≫ nt = (twist W).inv ≫ f := fun f => hti f
  have hu : η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ _ _).hom ≫ j (𝟙_ C) = L := by
    simp only [j, ht, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
    exact coevaluation_turnedLeg
  refine ⟨E.obj, j, E.one, { app := E.elementAction L, naturality := fun X Y f => ?_ }, E.counit,
    Iso.refl _, hjc, ?_, ⟨S, nt ≫ S, h1S, ?_, fun X => ?_, fun X => ?_⟩, E.one_counit,
    fun X => ?_, hp, fun Y => ?_, fun X Y => ?_, fun X => ?_⟩
  · exact E.elementAction_naturality L f
  · -- absorption of a parallel strand
    refine isAbsorbing_of_absorber hjc fun A => ?_
    obtain ⟨Ψ, hΨ⟩ := E.exists_action_eq (M := A ⊗ (E.obj ⊗ (Aᘁ : C)))
      (fun Y => 𝟙 _ ⊗≫ A ◁ E.action ((Aᘁ : C) ⊗ Y) ⊗≫ leftEvaluation A ▷ Y ⊗≫ 𝟙 _)
      fun {Y Y'} f => by
        calc _ = 𝟙 _ ⊗≫ A ◁ (E.obj ◁ ((Aᘁ : C) ◁ f) ≫ E.action ((Aᘁ : C) ⊗ Y')) ⊗≫
              leftEvaluation A ▷ Y' ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ A ◁ E.action ((Aᘁ : C) ⊗ Y) ⊗≫
              ((A ⊗ (Aᘁ : C)) ◁ f ≫ leftEvaluation A ▷ Y') ⊗≫ 𝟙 _ := by
            rw [E.action_naturality]; monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    refine ⟨Ψ, fun U => E.hom_ext_action fun Y => ?_, E.hom_ext_action fun Y => ?_⟩
    · rw [hj U, hj (A ⊗ U)]
      calc _ = 𝟙 _ ⊗≫ A ◁ (turnedLeg E L U ▷ ((Aᘁ : C) ⊗ Y) ≫ E.action ((Aᘁ : C) ⊗ Y)) ⊗≫
            leftEvaluation A ▷ Y ⊗≫ 𝟙 _ := by
            rw [comp_whiskerRight, Category.assoc, hΨ]; monoidal
        _ = 𝟙 _ ⊗≫ (A ⊗ U) ◁ ((α_ (Uᘁ : C) (Aᘁ : C) Y).hom ≫
              E.elementAction L ((Uᘁ : C) ⊗ ((Aᘁ : C) ⊗ Y))) ⊗≫
            (𝟙 ((A ⊗ U) ⊗ ((Uᘁ : C) ⊗ (Aᘁ : C))) ⊗≫ A ◁ leftEvaluation U ▷ (Aᘁ : C) ⊗≫
              leftEvaluation A) ▷ Y ⊗≫ 𝟙 _ := by
            rw [turnedLeg_action]; monoidal
        _ = 𝟙 _ ⊗≫ (A ⊗ U) ◁ (E.elementAction L (((Uᘁ : C) ⊗ (Aᘁ : C)) ⊗ Y) ≫
              (rightDualTensorIso A U).inv ▷ Y) ⊗≫
            leftEvaluation (A ⊗ U) ▷ Y ⊗≫ 𝟙 _ := by
            rw [E.elementAction_naturality, ← leftEvaluation_tensor]; monoidal
        _ = 𝟙 _ ⊗≫ ((A ⊗ U) ◁ (rightDualTensorIso A U).inv) ▷ Y ⊗≫
            (turnedLeg E L (A ⊗ U) ▷ Y ≫ E.action Y) ⊗≫ 𝟙 _ := by
            rw [← E.elementAction_naturality, turnedLeg_action]; monoidal
        _ = _ := by monoidal
    · calc _ = 𝟙 _ ⊗≫ A ◁ (E.one ▷ ((Aᘁ : C) ⊗ Y) ≫ E.action ((Aᘁ : C) ⊗ Y)) ⊗≫
            leftEvaluation A ▷ Y ⊗≫ 𝟙 _ := by
            rw [comp_whiskerRight, Category.assoc, hΨ]; monoidal
        _ = _ := by
            rw [comp_whiskerRight, Category.assoc, E.one_action, E.one_action]; monoidal
  · rw [← Category.assoc, hnt, ht, Category.id_comp]
    exact h1S
  · rw [hjX, hj]
  · simp only [reassoc_of% hj X, reassoc_of% hnt (turnedLeg E L X)]
    simp only [j, Category.assoc, ← hjX X]
    rw [← twist_inv_pair]
    simp only [Category.assoc]
    rw [braiding_inv_naturality_left_assoc, whisker_exchange_assoc,
      braiding_inv_naturality_right_assoc]
  · rw [hu]
    change (Xᘁ : C) ◁ E.elementAction L X ≫ _ = _
    simp only [j, Category.assoc, braiding_inv_naturality_right_assoc]
    rw [← comp_whiskerRight_assoc, hti, comp_whiskerRight_assoc, elementAction_turnedLeg hp hL,
      reassoc_of% turnedLeg_counit X]
    simp
  · change L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ E.elementAction L Y ▷ (Yᘁ : C)
    rw [E.π_eq]
    calc _ = 𝟙 _ ⊗≫ (L ▷ 𝟙_ C ≫ E.obj ◁ η_ Y (Yᘁ : C)) ⊗≫ E.action Y ▷ (Yᘁ : C) := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [CategoryTheory.RibbonCategory.LyubashenkoEnd.elementAction]
          monoidal
  · rw [Iso.refl_inv, Category.id_comp, reassoc_of% hj X, E.π_eq]
    calc _ = 𝟙 _ ⊗≫ (turnedLeg E L X ▷ 𝟙_ C ≫ E.obj ◁ η_ Y (Yᘁ : C)) ⊗≫
          E.action Y ▷ (Yᘁ : C) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C) ⊗≫
          (turnedLeg E L X ▷ Y ≫ E.action Y) ▷ (Yᘁ : C) := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [turnedLeg_action]; monoidal
  · rw [Iso.refl_inv, Category.id_comp, reassoc_of% hj X, turnedLeg_integral hl hLl]

/-- A finite ribbon category with a normalised integral and cointegral of its end has the data of
the contraction of Kirby diagrams. -/
theorem exists_contractionData (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Abelian D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [IsFiniteTensorCategory k D] [BraidedCategory D] [RightRigidCategory D]
    [CategoryTheory.RibbonCategory D] (E : CategoryTheory.RibbonCategory.LyubashenkoEnd D)
    {l : E.obj ⟶ 𝟙_ D} {L : 𝟙_ D ⟶ E.obj} (hl : E.IsTwoSidedIntegral l)
    (hL : E.IsTwoSidedCointegral L) (hLl : L ≫ l = 𝟙 (𝟙_ D)) :
    letI := otherRibbonCategory D
    ∃ (F : D) (j : ∀ X : D, (Xᘁ : D) ⊗ X ⟶ F) (α : 𝟙_ D ⟶ F) (h : 𝟭 D ⟶ 𝟭 D)
      (φ : F ⟶ 𝟙_ D) (e : E.obj ≅ F),
      IsRightDualCoend F j ∧ IsAbsorbing j α ∧ IsReversalFixed j α ∧ α ≫ φ = 𝟙 (𝟙_ D) ∧
      (∀ X : D, (Xᘁ : D) ◁ h.app X ≫ j X = j X ≫ φ ≫
        (η_ (𝟙_ D) ((𝟙_ D)ᘁ : D) ≫ (β_ _ _).hom ≫ j (𝟙_ D))) ∧
      (∀ (U V : D) (p : U ⊗ V ⟶ 𝟙_ D), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) ∧
      (∀ Y : D, L ≫ E.π Y = η_ Y (Yᘁ : D) ≫ h.app Y ▷ (Yᘁ : D)) ∧
      (∀ X Y : D, (twist X).hom ▷ (Xᘁ : D) ≫ (β_ X (Xᘁ : D)).hom ≫ j X ≫ e.inv ≫ E.π Y =
        ((ρ_ (X ⊗ (Xᘁ : D))).inv ≫ (X ⊗ (Xᘁ : D)) ◁ η_ Y (Yᘁ : D)) ⊗≫
          (X ◁ h.app ((Xᘁ : D) ⊗ Y) : X ⊗ ((Xᘁ : D) ⊗ Y) ⟶ X ⊗ ((Xᘁ : D) ⊗ Y)) ▷
            (Yᘁ : D) ⊗≫
            leftEvaluation X ▷ (Y ⊗ (Yᘁ : D)) ≫ (λ_ _).hom) ∧
      ∀ X : D, (twist X).hom ▷ (Xᘁ : D) ≫ (β_ X (Xᘁ : D)).hom ≫ j X ≫ e.inv ≫ l =
        leftEvaluation X := by
  let _ := otherRibbonCategory D
  have := IsFiniteAbelian.finiteDimensional_hom (k := k) E.obj E.obj
  exact exists_contractionData_of_finite k E hl hL hLl

end Kirby.KL
