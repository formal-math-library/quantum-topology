/-
The values of the coproduct and the antipode of the handle.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.ContractionData
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueSmall
import Canon.Lemmas.TensorCat.LyubashenkoEndAntipode

/-!
# Values of the coproduct and the antipode

The diagram of the coproduct has a dotted unknot around a bottom arc and two nested top arcs: the
element of the bottom pair acts on the two top pairs together, hence by its coproduct.  The
diagram of the antipode turns a pair round with a curl: it is the endomorphism of the coend that
reverses the legs, and this is the antipode of the end.

## Main results

* `Kirby.KL.antipode_eq_reversal`: the antipode reverses the legs.
* `Kirby.KL.isValue_comul`, `Kirby.KL.isValue_antipode`: the two values.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing BraidedCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction CategoryTheory.RibbonCategory.EndConstruction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

section Band

variable [Canon.RibbonCategory C] [CategoryTheory.RibbonCategory C] {F : C}
  {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}
  {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C} (e : E.obj ≅ F)
  (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
    ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
      (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
        Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫ (λ_ (Y ⊗ (Yᘁ : C))).hom)

omit [Canon.RibbonCategory C] in
/-- The natural endomorphism of the contraction acts as its element does. -/
theorem elementAction_eq_app (L : 𝟙_ C ⟶ E.obj)
    (hL : ∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C)) (Y : C) :
    E.elementAction L Y = h.app Y := by
  calc E.elementAction L Y = (λ_ Y).inv ≫ (L ≫ E.π Y) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C) ⊗≫ 𝟙 Y := by
        simp only [CategoryTheory.RibbonCategory.LyubashenkoEnd.elementAction,
          CategoryTheory.RibbonCategory.LyubashenkoEnd.action]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ Y (Yᘁ : C) ▷ Y ⊗≫
          ((show Y ⟶ Y from h.app Y) ▷ ((Yᘁ : C) ⊗ Y) ≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [hL]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫
          (show Y ⟶ Y from h.app Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

include h8

/-- A leg acts by the endomorphism of the dual beside the object, evaluated against the leg. -/
theorem legU_action (X Y : C) :
    (legU j X ≫ e.inv) ▷ Y ≫ E.action Y = (α_ _ _ _).hom ≫
      X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _) ≫ (α_ _ _ _).inv ≫
        Canon.RibbonCategory.leftEvaluation X ▷ Y ≫ (λ_ Y).hom := by
  calc (legU j X ≫ e.inv) ▷ Y ≫ E.action Y
      = (legU j X ≫ e.inv ≫ E.π Y) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [CategoryTheory.RibbonCategory.LyubashenkoEnd.action]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ (η_ Y (Yᘁ : C) ▷ Y) ⊗≫
          ((X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _) ⊗≫
            Canon.RibbonCategory.leftEvaluation X ▷ Y ≫ (λ_ Y).hom) ▷ ((Yᘁ : C) ⊗ Y) ≫
              Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [h8]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫
          (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _) ⊗≫
            Canon.RibbonCategory.leftEvaluation X ▷ Y ≫ (λ_ Y).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- A leg is the turned leg of the element. -/
theorem legU_eq_turnedLeg (L : 𝟙_ C ⟶ E.obj)
    (hL : ∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C)) (X : C) :
    legU j X ≫ e.inv = turnedLeg E L X := by
  refine E.hom_ext_action fun Y => ?_
  rw [legU_action e h8, turnedLeg_action, elementAction_eq_app L hL]

/-- The antipode of the end is the endomorphism that turns the legs round. -/
theorem antipode_eq_reversal (hj : IsRightDualCoend F j) (L : 𝟙_ C ⟶ E.obj)
    (hL : ∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C))
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) (γ : F ⟶ F)
    (hγ : ∀ X : C, (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ j X ≫ γ = legU j (Xᘁ : C)) :
    e.inv ≫ E.antipode ≫ e.hom = γ := by
  have hp : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C),
      E.elementAction L U ▷ V ≫ p = U ◁ E.elementAction L V ≫ p := fun U V p => by
    rw [elementAction_eq_app L hL U, elementAction_eq_app L hL V]
    exact hturn U V p
  have hf : ∀ X : C, (Xᘁ : C) ◁ (doubleDualBackIso X).hom ≫ E.fourierLeg L X =
      turnedLeg E L (Xᘁ : C) := fun X => by
    refine E.hom_ext_action fun Y => ?_
    rw [comp_whiskerRight, Category.assoc, E.fourierLeg_action, turnedLeg_action,
      ← doubleDualBackIso_leftEvaluation]
    calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ ((doubleDualBackIso X).hom ▷ Y ≫
          E.elementAction L (X ⊗ Y)) ⊗≫ ε_ X (Xᘁ : C) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [E.elementAction_naturality]; monoidal
  have hXγ : ∀ X : C, j X ≫ γ =
      (Xᘁ : C) ◁ (doubleDualBackIso X).inv ≫ legU j (Xᘁ : C) := fun X => by
    rw [← hγ X, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  refine (legU_hom_ext hj (P := 𝟙_ C) (a := (λ_ F).hom ≫ e.inv ≫ E.antipode ≫ e.hom)
    (b := (λ_ F).hom ≫ γ) fun X => ?_) |> fun h₀ => (cancel_epi (λ_ F).hom).1 h₀
  rw [leftUnitor_naturality_assoc, leftUnitor_naturality_assoc]
  congr 1
  rw [← reassoc_of% legU_eq_turnedLeg e h8 L hL X |>.symm,
    reassoc_of% turnedLeg_antipode E.antipode_evaluation hp X]
  have hE : E.fourierLeg L X ≫ e.hom = j X ≫ γ := by
    rw [hXγ, ← cancel_epi ((Xᘁ : C) ◁ (doubleDualBackIso X).hom), reassoc_of% hf X,
      whiskerLeft_hom_inv_assoc, ← legU_eq_turnedLeg e h8 L hL]
    simp
  rw [hE]
  simp [legIso, legU, Category.assoc]

end Band

section Coproduct

variable [Canon.RibbonCategory C] [CategoryTheory.RibbonCategory C] {F : C}
  {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}
  (hj : IsRightDualCoend F j) (E : CategoryTheory.RibbonCategory.LyubashenkoEnd C) (e : E.obj ≅ F)

include hj

/-- The end acts on a leg through the upward strand. -/
theorem legU_endAct_action (V : C) : E.obj ◁ legU j V ≫ endAct hj E =
    (α_ _ _ _).inv ≫ E.action V ▷ (Vᘁ : C) ≫ legU j V := by
  rw [legU_endAct]
  simp only [innerEval, CategoryTheory.RibbonCategory.LyubashenkoEnd.action]
  monoidal

/-- The coproduct on a strand of the coend: one factor acts, the other goes on. -/
def comulStrand : E.obj ⊗ F ⟶ F ⊗ F :=
  E.comul ▷ F ⊗≫ E.obj ◁ (β_ E.obj F).hom ⊗≫ endAct hj E ▷ E.obj ≫ F ◁ e.hom

/-- The coproduct on a pair with a strand of the coend inside. -/
def comulPair (U : C) : E.obj ⊗ (U ⊗ (F ⊗ (Uᘁ : C))) ⟶ F ⊗ F :=
  E.comul ▷ (U ⊗ (F ⊗ (Uᘁ : C))) ⊗≫ E.obj ◁ ((β_ E.obj U).hom ▷ (F ⊗ (Uᘁ : C))) ⊗≫
    (E.action U ⊗ₘ endAct hj E) ▷ (Uᘁ : C) ⊗≫ U ◁ (β_ F (Uᘁ : C)).hom ⊗≫ legU j U ▷ F

variable {E e}

/-- A dotted circle and a maximum act on two pairs by the coproduct. -/
theorem leg_comulPair
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫ (λ_ (Y ⊗ (Yᘁ : C))).hom)
    (X U V : C) :
    (X ⊗ (Xᘁ : C)) ◁ (U ◁ (legU j V ▷ (Uᘁ : C))) ≫
        (legU j X ≫ e.inv) ▷ (U ⊗ (F ⊗ (Uᘁ : C))) ≫ comulPair hj E U =
      𝟙 _ ⊗≫ (X ◁ (show (Xᘁ : C) ⊗ (U ⊗ V) ⟶ (Xᘁ : C) ⊗ (U ⊗ V) from h.app _)) ▷
            ((Vᘁ : C) ⊗ (Uᘁ : C)) ⊗≫
        Canon.RibbonCategory.leftEvaluation X ▷ (U ⊗ (V ⊗ ((Vᘁ : C) ⊗ (Uᘁ : C)))) ⊗≫
          U ◁ (V ◁ (β_ (Vᘁ : C) (Uᘁ : C)).hom) ⊗≫ U ◁ ((β_ V (Uᘁ : C)).hom ▷ (Vᘁ : C)) ⊗≫
            (U ⊗ (Uᘁ : C)) ◁ legU j V ≫ legU j U ▷ F := by
  calc (X ⊗ (Xᘁ : C)) ◁ (U ◁ (legU j V ▷ (Uᘁ : C))) ≫
        (legU j X ≫ e.inv) ▷ (U ⊗ (F ⊗ (Uᘁ : C))) ≫ comulPair hj E U
      = (legU j X ≫ e.inv) ▷ (U ⊗ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ≫
          (E.obj ◁ (U ◁ (legU j V ▷ (Uᘁ : C))) ≫ E.comul ▷ (U ⊗ (F ⊗ (Uᘁ : C)))) ⊗≫
            E.obj ◁ ((β_ E.obj U).hom ▷ (F ⊗ (Uᘁ : C))) ⊗≫
            (E.action U ⊗ₘ endAct hj E) ▷ (Uᘁ : C) ⊗≫ U ◁ (β_ F (Uᘁ : C)).hom ⊗≫
              legU j U ▷ F := by
        rw [whisker_exchange_assoc, comulPair]; monoidal
    _ = (legU j X ≫ e.inv) ▷ (U ⊗ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ≫
          E.comul ▷ (U ⊗ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ⊗≫
            E.obj ◁ ((E.obj ⊗ U) ◁ (legU j V ▷ (Uᘁ : C)) ≫
              (β_ E.obj U).hom ▷ (F ⊗ (Uᘁ : C))) ⊗≫
            (E.action U ⊗ₘ endAct hj E) ▷ (Uᘁ : C) ⊗≫ U ◁ (β_ F (Uᘁ : C)).hom ⊗≫
              legU j U ▷ F := by
        rw [whisker_exchange]; monoidal
    _ = (legU j X ≫ e.inv) ▷ (U ⊗ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ≫
          E.comul ▷ (U ⊗ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ⊗≫
            E.obj ◁ ((β_ E.obj U).hom ▷ ((V ⊗ (Vᘁ : C)) ⊗ (Uᘁ : C))) ⊗≫
            ((E.obj ⊗ U) ◁ (E.obj ◁ legU j V) ≫ (E.action U ⊗ₘ endAct hj E)) ▷ (Uᘁ : C) ⊗≫
              U ◁ (β_ F (Uᘁ : C)).hom ⊗≫ legU j U ▷ F := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((legU j X ≫ e.inv) ▷ (U ⊗ V) ≫
          E.action (U ⊗ V)) ▷ ((Vᘁ : C) ⊗ (Uᘁ : C)) ⊗≫
            U ◁ (legU j V ▷ (Uᘁ : C) ≫ (β_ F (Uᘁ : C)).hom) ⊗≫ legU j U ▷ F := by
        rw [whiskerLeft_comp_tensorHom, legU_endAct_action, E.comul_action,
          MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        simp only [tensorμ]
        monoidal
    _ = _ := by
        rw [legU_action e h8, BraidedCategory.braiding_naturality_left, braiding_tensor_left_hom]
        monoidal

/-- With the point in, the inner strand carries the second factor on the point. -/
theorem point_comulPair (hψ : actOn hj E α = e.hom) (U : C) :
    E.obj ◁ (U ◁ ((λ_ (Uᘁ : C)).inv ≫ α ▷ (Uᘁ : C))) ≫ comulPair hj E U =
      E.obj ◁ legU j U ≫ comulStrand hj E e := by
  have ha : E.obj ◁ α ≫ endAct hj E = (ρ_ E.obj).hom ≫ e.hom := by
    rw [← hψ, actOn, Iso.hom_inv_id_assoc]
  calc E.obj ◁ (U ◁ ((λ_ (Uᘁ : C)).inv ≫ α ▷ (Uᘁ : C))) ≫ comulPair hj E U
      = 𝟙 _ ⊗≫ (E.obj ◁ (U ◁ (α ▷ (Uᘁ : C))) ≫ E.comul ▷ (U ⊗ (F ⊗ (Uᘁ : C)))) ⊗≫
          E.obj ◁ ((β_ E.obj U).hom ▷ (F ⊗ (Uᘁ : C))) ⊗≫
            (E.action U ⊗ₘ endAct hj E) ▷ (Uᘁ : C) ⊗≫ U ◁ (β_ F (Uᘁ : C)).hom ⊗≫
              legU j U ▷ F := by
        rw [comulPair]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (𝟙_ C ⊗ (Uᘁ : C))) ⊗≫
          E.obj ◁ ((E.obj ⊗ U) ◁ (α ▷ (Uᘁ : C)) ≫ (β_ E.obj U).hom ▷ (F ⊗ (Uᘁ : C))) ⊗≫
            (E.action U ⊗ₘ endAct hj E) ▷ (Uᘁ : C) ⊗≫ U ◁ (β_ F (Uᘁ : C)).hom ⊗≫
              legU j U ▷ F := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (𝟙_ C ⊗ (Uᘁ : C))) ⊗≫
          E.obj ◁ ((β_ E.obj U).hom ▷ (𝟙_ C ⊗ (Uᘁ : C))) ⊗≫
            ((E.obj ⊗ U) ◁ (E.obj ◁ α) ≫ (E.action U ⊗ₘ endAct hj E)) ▷ (Uᘁ : C) ⊗≫
              U ◁ (β_ F (Uᘁ : C)).hom ⊗≫ legU j U ▷ F := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (Uᘁ : C)) ⊗≫ E.obj ◁ ((β_ E.obj U).hom ▷ (Uᘁ : C)) ⊗≫
          (E.action U ▷ E.obj) ▷ (Uᘁ : C) ⊗≫
            U ◁ (e.hom ▷ (Uᘁ : C) ≫ (β_ F (Uᘁ : C)).hom) ⊗≫ legU j U ▷ F := by
        rw [whiskerLeft_comp_tensorHom, ha, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (Uᘁ : C)) ⊗≫ E.obj ◁ ((β_ E.obj U).hom ▷ (Uᘁ : C)) ⊗≫
          ((E.action U) ▷ (E.obj ⊗ (Uᘁ : C)) ≫ U ◁ (β_ E.obj (Uᘁ : C)).hom) ⊗≫
            ((U ⊗ (Uᘁ : C)) ◁ e.hom ≫ legU j U ▷ F) := by
        rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (Uᘁ : C)) ⊗≫
          E.obj ◁ (β_ E.obj (U ⊗ (Uᘁ : C))).hom ⊗≫
            ((α_ _ _ _).inv ≫ E.action U ▷ (Uᘁ : C) ≫ legU j U) ▷ E.obj ≫ F ◁ e.hom := by
        rw [← whisker_exchange, whisker_exchange (legU j U) e.hom, braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ (U ⊗ (Uᘁ : C)) ⊗≫
          E.obj ◁ ((β_ E.obj (U ⊗ (Uᘁ : C))).hom ≫ legU j U ▷ E.obj) ⊗≫
            endAct hj E ▷ E.obj ≫ F ◁ e.hom := by
        rw [← legU_endAct_action hj]; monoidal
    _ = _ := by
        rw [← BraidedCategory.braiding_naturality_right, comulStrand]
        calc _ = 𝟙 _ ⊗≫ (E.comul ▷ (U ⊗ (Uᘁ : C)) ≫ (E.obj ⊗ E.obj) ◁ legU j U) ⊗≫
              E.obj ◁ (β_ E.obj F).hom ⊗≫ endAct hj E ▷ E.obj ≫ F ◁ e.hom := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal

/-- With the point in, the coproduct is that of the end. -/
theorem point_comulStrand (hψ : actOn hj E α = e.hom) :
    (ρ_ E.obj).inv ≫ E.obj ◁ α ≫ comulStrand hj E e = E.comul ≫ (e.hom ⊗ₘ e.hom) := by
  have ha : E.obj ◁ α ≫ endAct hj E = (ρ_ E.obj).hom ≫ e.hom := by
    rw [← hψ, actOn, Iso.hom_inv_id_assoc]
  calc (ρ_ E.obj).inv ≫ E.obj ◁ α ≫ comulStrand hj E e
      = 𝟙 _ ⊗≫ (E.obj ◁ α ≫ E.comul ▷ F) ⊗≫ E.obj ◁ (β_ E.obj F).hom ⊗≫
          endAct hj E ▷ E.obj ≫ F ◁ e.hom := by rw [comulStrand]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ▷ 𝟙_ C ⊗≫ E.obj ◁ (E.obj ◁ α ≫ (β_ E.obj F).hom) ⊗≫
          endAct hj E ▷ E.obj ≫ F ◁ e.hom := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.comul ⊗≫ (E.obj ◁ α ≫ endAct hj E) ▷ E.obj ≫ F ◁ e.hom := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by rw [ha, MonoidalCategory.tensorHom_def]; monoidal

end Coproduct

section Values

variable [Canon.RibbonCategory C] [HasZeroMorphisms C] {F : C}
  {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

omit [HasZeroMorphisms C] in
/-- The leg of the coend on an upward pair. -/
theorem legBox_up_eq (X : C) :
    legBox j true X = X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv :=
  (pairLeg_up X).symm.trans (pairLeg_up_eq X)

variable [CategoryTheory.RibbonCategory C] {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C}
  (hj : IsRightDualCoend F j) (e : E.obj ≅ F)

include hj

/-- The coproduct: a dotted unknot around a bottom arc and two nested top arcs. -/
theorem isValue_comul (hψ : actOn hj E α = e.hom)
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫ (λ_ (Y ⊗ (Yᘁ : C))).hom) :
    IsValue j α h 1 2 (ops
      ((((KirbyDiagram.id 2).tensor (KirbyDiagram.nestedCup 2)).comp
          ((((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 3)).comp
            (KirbyDiagram.cap.tensor (KirbyDiagram.id 2))).tensor (KirbyDiagram.id 2))).comp
        ((KirbyDiagram.id 1).tensor (KirbyDiagram.crossing 2 1))) 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 2) from
        (oneIso e).inv ≫ E.comul ≫ (twoIso e).hom) := by
  have hops : ops ((((KirbyDiagram.id 2).tensor (KirbyDiagram.nestedCup 2)).comp
          ((((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 3)).comp
            (KirbyDiagram.cap.tensor (KirbyDiagram.id 2))).tensor (KirbyDiagram.id 2))).comp
        ((KirbyDiagram.id 1).tensor (KirbyDiagram.crossing 2 1))) 0 =
      [.cup 2, .cup 3, .ring 1 3, .cap 0, .cross 2 true, .cross 1 true] := rfl
  rw [hops]
  refine isValue_of_pair hj ?_ rfl (fun K => rfl) fun K X r => ?_
  · exact ⟨show 2 + 1 < 4 by omega, show 3 + 1 < 6 by omega, show 1 + 3 ≤ 6 by omega,
      show 0 ≤ 4 by omega, show 2 + 1 < 4 by omega, show 1 + 1 < 4 by omega, trivial⟩
  -- the coupon before the outer minimum
  let Ψo : Box C [(X, true), (X, false), (F, true)] (coendLine F 2) :=
    (show X ⊗ ((Xᘁ : C) ⊗ (F ⊗ 𝟙_ C)) ⟶ F ⊗ (F ⊗ 𝟙_ C) from
      𝟙 _ ⊗≫ (legU j X ≫ e.inv) ▷ F ≫ comulStrand hj E e ⊗≫ 𝟙 _)
  -- the coupons before the inner minimum
  let Ψi : ∀ U : C, Box C [(X, true), (X, false), (U, true), (F, true), (U, false)]
      (coendLine F 2) := fun U =>
    (show X ⊗ ((Xᘁ : C) ⊗ (U ⊗ (F ⊗ ((Uᘁ : C) ⊗ 𝟙_ C)))) ⟶ F ⊗ (F ⊗ 𝟙_ C) from
      𝟙 _ ⊗≫ (legU j X ≫ e.inv) ▷ (U ⊗ (F ⊗ (Uᘁ : C))) ≫ comulPair hj E U ⊗≫ 𝟙 _)
  show closeV j α [(X, true), (X, false)].length true (fun L => closeV j α 3 true _ L)
    ([(X, true), (X, false)] ++ r) = _
  refine (closeV_eq hj (H := pullW [⟨[], .coupon Ψo, r⟩] K) fun U => ?_).trans ?_
  · -- the outer pair
    refine (pullW_run _ _ _ _).trans ?_
    show _ = closeV j α [(X, true), (X, false), (U, true)].length true _
      ([(X, true), (X, false), (U, true)] ++ (U, false) :: r)
    refine Eq.trans ?_ (closeV_eq hj (H := pullW [⟨[], .coupon (Ψi U), r⟩] K) fun V => ?_).symm
    · -- the point in the inner minimum
      refine Eq.trans ?_ (pullW_run _ _ _ _).symm
      have p₁ : IsPath [(X, true), (X, false), (U, true), (U, false)]
          [⟨[(X, true), (X, false)], .coupon (legBox j true U), []⟩, ⟨[], .coupon Ψo, []⟩]
          (coendLine F 2) := ⟨rfl, rfl, rfl⟩
      have p₂ : IsPath [(X, true), (X, false), (U, true), (U, false)]
          [pointS [(X, true), (X, false), (U, true)] [(U, false)] α, ⟨[], .coupon (Ψi U), []⟩]
          (coendLine F 2) := ⟨rfl, rfl, rfl⟩
      refine (pullW_word_head p₁ r K).trans (Eq.trans ?_ (pullW_word_head p₂ r K).symm)
      refine congrFun (congrArg (fun f : lineObj [(X, true), (X, false), (U, true), (U, false)] ⟶
        lineObj (coendLine F 2) => pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
      change 𝟙 (endsObject _root_.id [(X, true), (X, false), (U, true), (U, false)]) ≫
          Slice.eval _root_.id boxMap ⟨[(X, true), (X, false)], .coupon (legBox j true U), []⟩ ≫
          𝟙 (endsObject _root_.id [(X, true), (X, false), (F, true)]) ≫
          Slice.eval _root_.id boxMap ⟨[], .coupon Ψo, []⟩ ≫
          𝟙 (endsObject _root_.id [(F, true), (F, true)]) =
        𝟙 (endsObject _root_.id [(X, true), (X, false), (U, true), (U, false)]) ≫
          Slice.eval _root_.id boxMap ⟨[(X, true), (X, false), (U, true)],
            .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), [(U, false)]⟩ ≫
          𝟙 (endsObject _root_.id [(X, true), (X, false), (U, true), (F, true), (U, false)]) ≫
          Slice.eval _root_.id boxMap ⟨[], .coupon (Ψi U), []⟩ ≫
          𝟙 (endsObject _root_.id [(F, true), (F, true)])
      have key := congrArg (fun f => (legU j X ≫ e.inv) ▷ (U ⊗ (Uᘁ : C)) ≫ f)
        (point_comulPair hj hψ U)
      simp only [boxMap, Slice.eval, padEnds, Generator.eval, Generator.src, Generator.tgt,
        Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons, Canon.tensorList_nil,
        tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, legBox_up_eq, Ψo, Ψi,
        List.replicate_succ, List.replicate_zero]
      dsimp [endObject, TangleEnd.flip]
      calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ legU j U ≫ (legU j X ≫ e.inv) ▷ F) ≫
            comulStrand hj E e ⊗≫ 𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by monoidal
        _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv) ▷ (U ⊗ (Uᘁ : C)) ≫
            (E.obj ◁ legU j U ≫ comulStrand hj E e) ⊗≫ 𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ ((legU j X ≫ e.inv) ▷ (U ⊗ (Uᘁ : C)) ≫
            E.obj ◁ (U ◁ ((λ_ (Uᘁ : C)).inv ≫ α ▷ (Uᘁ : C)))) ≫ comulPair hj E U ⊗≫
              𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by
          rw [← point_comulPair hj hψ]; monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    · -- the inner pair
      refine (pullW_run _ _ _ _).trans ?_
      have p₁ : IsPath [(X, true), (X, false), (U, true), (V, true), (V, false), (U, false)]
          [⟨[(X, true), (X, false), (U, true)], .coupon (legBox j true V), [(U, false)]⟩,
            ⟨[], .coupon (Ψi U), []⟩]
          (coendLine F 2) := ⟨rfl, rfl, rfl⟩
      have p₂ : IsPath [(X, true), (X, false), (U, true), (V, true), (V, false), (U, false)]
          [(natS h [(X, false), (U, true), (V, true)]).whisker [(X, true)] [(V, false), (U, false)],
            ⟨[], .cap (X, true), [(U, true), (V, true), (V, false), (U, false)]⟩,
            ⟨[(U, true), (V, true)], .crossing (V, false) (U, false) true, []⟩,
            ⟨[(U, true)], .crossing (V, true) (U, false) true, [(V, false)]⟩,
            ⟨[(U, true), (U, false)], .coupon (legBox j true V), []⟩,
            ⟨[], .coupon (legBox j true U), [(F, true)]⟩]
          (coendLine F 2) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine (pullW_word_head p₁ r K).trans (Eq.trans ?_ ((pullW_word_head p₂ r K).symm.trans ?_))
      · refine congrFun (congrArg (fun f : lineObj [(X, true), (X, false), (U, true), (V, true),
          (V, false), (U, false)] ⟶ lineObj (coendLine F 2) =>
            pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
        have key := leg_comulPair hj h8 X U V
        change 𝟙 (endsObject _root_.id
              [(X, true), (X, false), (U, true), (V, true), (V, false), (U, false)]) ≫
            Slice.eval _root_.id boxMap
              ⟨[(X, true), (X, false), (U, true)], .coupon (legBox j true V), [(U, false)]⟩ ≫
            𝟙 (endsObject _root_.id [(X, true), (X, false), (U, true), (F, true), (U, false)]) ≫
            Slice.eval _root_.id boxMap ⟨[], .coupon (Ψi U), []⟩ ≫
            𝟙 (endsObject _root_.id [(F, true), (F, true)]) =
          𝟙 (endsObject _root_.id
              [(X, true), (X, false), (U, true), (V, true), (V, false), (U, false)]) ≫
            Slice.eval _root_.id boxMap
              ((natS h [(X, false), (U, true), (V, true)]).whisker [(X, true)]
                [(V, false), (U, false)]) ≫
            𝟙 (endsObject _root_.id
              [(X, true), (X, false), (U, true), (V, true), (V, false), (U, false)]) ≫
            Slice.eval _root_.id boxMap
              ⟨[], .cap (X, true), [(U, true), (V, true), (V, false), (U, false)]⟩ ≫
            𝟙 (endsObject _root_.id [(U, true), (V, true), (V, false), (U, false)]) ≫
            Slice.eval _root_.id boxMap
              ⟨[(U, true), (V, true)], .crossing (V, false) (U, false) true, []⟩ ≫
            𝟙 (endsObject _root_.id [(U, true), (V, true), (U, false), (V, false)]) ≫
            Slice.eval _root_.id boxMap
              ⟨[(U, true)], .crossing (V, true) (U, false) true, [(V, false)]⟩ ≫
            𝟙 (endsObject _root_.id [(U, true), (U, false), (V, true), (V, false)]) ≫
            Slice.eval _root_.id boxMap
              ⟨[(U, true), (U, false)], .coupon (legBox j true V), []⟩ ≫
            𝟙 (endsObject _root_.id [(U, true), (U, false), (F, true)]) ≫
            Slice.eval _root_.id boxMap ⟨[], .coupon (legBox j true U), [(F, true)]⟩ ≫
            𝟙 (endsObject _root_.id [(F, true), (F, true)])
        simp only [boxMap, Slice.eval, padEnds, Generator.eval, Generator.src, Generator.tgt,
          Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons, Canon.tensorList_nil,
          tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, legBox_up_eq, natS,
          Slice.whisker, crossingMap, capMap, Ψi, List.replicate_succ, List.replicate_zero]
        dsimp [endObject, TangleEnd.flip]
        let n : (Xᘁ : C) ⊗ (U ⊗ V) ⟶ (Xᘁ : C) ⊗ (U ⊗ V) := h.app _
        have hn : (show (Xᘁ : C) ⊗ (U ⊗ (V ⊗ 𝟙_ C)) ⟶ (Xᘁ : C) ⊗ (U ⊗ (V ⊗ 𝟙_ C)) from h.app _) =
            (Xᘁ : C) ◁ (U ◁ (ρ_ V).hom) ≫ n ≫ (Xᘁ : C) ◁ (U ◁ (ρ_ V).inv) := by
          rw [← Category.assoc, show (Xᘁ : C) ◁ (U ◁ (ρ_ V).hom) ≫ n =
            h.app _ ≫ (Xᘁ : C) ◁ (U ◁ (ρ_ V).hom) from h.naturality _, Category.assoc,
            ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id]
          exact (Category.comp_id _).symm
        rw [show h.app _ = _ from hn]
        calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ (U ◁ (legU j V ▷ (Uᘁ : C))) ≫
              (legU j X ≫ e.inv) ▷ (U ⊗ (F ⊗ (Uᘁ : C))) ≫ comulPair hj E U) ⊗≫
                𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by monoidal
          _ = _ := by rw [key]; monoidal
      · refine pre_congr _ (pre_congr _ (pre_congr _ (pre_congr _ ?_)))
        have e₂ := val_top_succ (j := j) 1 K (p := [(U, true), (U, false)]) rfl (V, true) r
        have e₁ := val_top_succ (j := j) 0 K (p := []) rfl (U, true) ((F, true) :: r)
        rw [pairLeg_up] at e₁ e₂
        exact (e₂.trans (pre_congr _ e₁)).symm
  · -- the point in the outer minimum
    refine (pullW_run _ _ _ _).trans ?_
    have p : IsPath (pairLine true X X) [pointS [(X, true), (X, false)] [] α, ⟨[], .coupon Ψo, []⟩]
        (coendLine F 2) := ⟨rfl, rfl, rfl⟩
    refine (pullW_word_head p r K).trans ?_
    refine congrFun (congrArg (fun f : lineObj (pairLine true X X) ⟶ lineObj (coendLine F 2) =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _
    change 𝟙 (endsObject _root_.id [(X, true), (X, false)]) ≫
        Slice.eval _root_.id boxMap ⟨[(X, true), (X, false)],
          .coupon (show Box C [] [(F, true)] from α ≫ (ρ_ F).inv), []⟩ ≫
        𝟙 (endsObject _root_.id [(X, true), (X, false), (F, true)]) ≫
        Slice.eval _root_.id boxMap ⟨[], .coupon Ψo, []⟩ ≫
        𝟙 (endsObject _root_.id [(F, true), (F, true)]) =
      legBox j true X ≫ ((ρ_ F).hom ≫ e.inv) ≫ E.comul ≫ e.hom ▷ E.obj ≫
        F ◁ (e.hom ≫ (ρ_ F).inv)
    have key := congrArg (fun f => (legU j X ≫ e.inv) ≫ f) (point_comulStrand hj hψ)
    simp only [boxMap, Slice.eval, padEnds, Generator.eval, Generator.src, Generator.tgt, Slice.tgt,
      List.nil_append, List.cons_append, Canon.tensorList_cons, Canon.tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, legBox_up_eq, Ψo,
      List.replicate_succ, List.replicate_zero]
    dsimp [endObject, TangleEnd.flip]
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ (Xᘁ : C)) ◁ α ≫ (legU j X ≫ e.inv) ▷ F) ≫ comulStrand hj E e ⊗≫
          𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by monoidal
      _ = 𝟙 _ ⊗≫ (legU j X ≫ e.inv) ⊗≫ ((ρ_ E.obj).inv ≫ E.obj ◁ α ≫ comulStrand hj E e) ⊗≫
          𝟙 (F ⊗ (F ⊗ 𝟙_ C)) := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [point_comulStrand hj hψ, MonoidalCategory.tensorHom_def]; monoidal

/-- The antipode: a crossing and a curl. -/
theorem isValue_antipode (hrev : IsReversalFixed j α)
    (h8 : ∀ X Y : C, legU j X ≫ e.inv ≫ E.π Y =
      ((ρ_ (X ⊗ (Xᘁ : C))).inv ≫ (X ⊗ (Xᘁ : C)) ◁ η_ Y (Yᘁ : C)) ⊗≫
        (X ◁ (show (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y from h.app _)) ▷ (Yᘁ : C) ⊗≫
          Canon.RibbonCategory.leftEvaluation X ▷ (Y ⊗ (Yᘁ : C)) ≫ (λ_ (Y ⊗ (Yᘁ : C))).hom)
    (L : 𝟙_ C ⟶ E.obj) (hL : ∀ Y : C, L ≫ E.π Y = η_ Y (Yᘁ : C) ≫ h.app Y ▷ (Yᘁ : C))
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p) :
    IsValue j α h 1 1 (ops ((KirbyDiagram.crossing 1 1).comp
      ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1))) 0)
      (show lineObj (coendLine F 1) ⟶ lineObj (coendLine F 1) from
        (oneIso e).inv ≫ E.antipode ≫ (oneIso e).hom) := by
  obtain ⟨γ, -, -, -, hγ, -⟩ := hrev
  have hγe := antipode_eq_reversal e h8 hj L hL hturn γ fun X => (hγ X).trans
    (by simp [legU, legIso])
  have hops : ops ((KirbyDiagram.crossing 1 1).comp
      ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1))) 0 =
      Op.cross 0 true :: kinkOps true 0 1 := by
    simp only [ops, ops_bundleKink_eq true 0 1 (show 1 ≤ 2 by omega), List.append_nil]
    rfl
  rw [hops]
  have hok : OkW (kinkOps true 0 1) 2 ∧ widthW (kinkOps true 0 1) 2 = 2 := by
    rw [← ops_bundleKink_eq true 0 1 (by omega)]
    exact ops_ok (KirbyDiagram.bundleKink true 1) 0 1
  refine isValue_of_pair hj ⟨by rw [hok.2]; exact show 0 + 1 < 2 by omega, hok.1⟩ hok.2
    (fun K => ?_) fun K X r => ?_
  · show crossM 0 (run j α h (kinkOps true 0 1) (top j 1 K)).m 0 = 1
    rw [crossM, Equiv.swap_apply_left, kink_mate (j := j) (α := α) (h := h) true (by omega)
      (good_top hj 1 K).pairing (by rw [n_top]; omega) _ (by rw [n_top]; omega)]
    rfl
  show pre (crossS (pairLine true X X ++ r) 0 true) _ _ = _
  have hfit : Fit (top j 1 K).n (top j 1 K).m
      ([] ++ ([(X, false)] ++ (X, true) :: r)) := by
    rw [n_top, m_top_succ]
    exact fit_capM (pairing_top hj 0 K) (p := []) rfl
      ⟨le_rfl, fun x hx => absurd hx (Nat.not_lt_zero _)⟩ (X, false) r
  have p : IsPath (pairLine true X X) (⟨[], .crossing (X, true) (X, false) true, []⟩ ::
      ((kinkW true [(X, false)]).map (Slice.whisker · [] [(X, true)]) ++
        [⟨[], .coupon (pairLeg j (X, false)), []⟩])) [(F, true)] :=
    ⟨rfl, ((isPath_kinkW true [(X, false)]).whisker [] [(X, true)]).append ⟨rfl, rfl⟩⟩
  refine Eq.trans ?_ ((pullW_word_head p r K).trans (congrFun (congrArg
    (fun f : lineObj (pairLine true X X) ⟶ lineObj [(F, true)] =>
      pullW [(⟨[], .coupon f, r⟩ : Sl C)] K) ?_) _))
  · rw [List.map_cons, List.map_append, List.map_map, pullW_cons, pullW_append]
    rw [show ((Slice.whisker · [] r) ∘ (Slice.whisker · [] [(X, true)])) =
        fun x : Sl C => x.whisker [] ((X, true) :: r) from funext fun x => by simp [Slice.whisker]]
    refine pre_congr _ ((kink_read (j := j) (α := α) (h := h) true (s := [(X, false)]) (l := [])
      (r := (X, true) :: r) (by simp) (good_top hj 1 K).pairing (by rw [n_top]; simp) hfit).trans
        ?_)
    exact pullW_congr ((isPath_kinkW true [(X, false)]).whisker [] ((X, true) :: r))
      (val_top_succ (j := j) 0 K (p := []) rfl (X, false) r)
  have ek : evalPath _root_.id boxMap ((kinkW true [(X, false)]).map
      (Slice.whisker · [] [(X, true)])) ((isPath_kinkW true [(X, false)]).whisker [] [(X, true)]) =
      padEnds _root_.id [] [(X, true)] (s := [(X, false)]) (t := [(X, false)])
        ((Canon.RibbonCategory.twist (Xᘁ : C)).hom ▷ 𝟙_ C) :=
    (evalPath_whisker _root_.id boxMap [] [(X, true)] (isPath_kinkW true [(X, false)]) _).trans
      (congrArg (padEnds _root_.id [] [(X, true)])
        (eval_curlDiagram (F := (_root_.id : C → C)) (G := boxMap) (X, false)))
  have hleg : pairLeg j (X, false) = (Xᘁ : C) ◁ (ρ_ X).hom ≫ j X ≫ γ ≫ (ρ_ F).inv := by
    rw [pairLeg_eq]
    change (Xᘁ : C) ◁ ((ρ_ X).hom ≫ (doubleDualBackIso X).inv) ≫
      (Canon.RibbonCategory.twist (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫
        (β_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫ j (Xᘁ : C) ≫ (ρ_ F).inv = _
    rw [← reassoc_of% (hγ X), ← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hX : (β_ X (Xᘁ : C)).hom ≫ (Canon.RibbonCategory.twist (Xᘁ : C)).hom ▷ X ≫ j X =
      legU j X := by
    rw [Canon.RibbonCategory.twist_rightDual, hj.dinatural, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_left]
    simp [legU, legIso]
  rw [legBox_up_eq]
  change 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap ⟨[], .crossing (X, true) (X, false) true, []⟩ ≫
      evalPath _root_.id boxMap ((kinkW true [(X, false)]).map (Slice.whisker · [] [(X, true)]) ++
        [⟨[], .coupon (pairLeg j (X, false)), []⟩])
        (((isPath_kinkW true [(X, false)]).whisker [] [(X, true)]).append ⟨rfl, rfl⟩) =
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫
      ((ρ_ F).hom ≫ e.inv) ≫ E.antipode ≫ e.hom ≫ (ρ_ F).inv
  refine Eq.trans (congrArg (fun z => 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap ⟨[], .crossing (X, true) (X, false) true, []⟩ ≫ z)
    ((evalPath_append _root_.id boxMap ((isPath_kinkW true [(X, false)]).whisker [] [(X, true)])
      (show IsPath [(X, false), (X, true)] [(⟨[], .coupon (pairLeg j (X, false)), []⟩ : Sl C)]
        [(F, true)] from ⟨rfl, rfl⟩) _).trans (congrArg (· ≫ _) ek))) ?_
  rw [hleg]
  change 𝟙 (endsObject _root_.id (pairLine true X X)) ≫
      Slice.eval _root_.id boxMap ⟨[], .crossing (X, true) (X, false) true, []⟩ ≫
      padEnds _root_.id [] [(X, true)] (s := [(X, false)]) (t := [(X, false)])
        ((Canon.RibbonCategory.twist (Xᘁ : C)).hom ▷ 𝟙_ C) ≫
      𝟙 (endsObject _root_.id [(X, false), (X, true)]) ≫
      Slice.eval _root_.id boxMap ⟨[], .coupon (show Box C [(X, false), (X, true)] [(F, true)] from
        (Xᘁ : C) ◁ (ρ_ X).hom ≫ j X ≫ γ ≫ (ρ_ F).inv), []⟩ ≫
      𝟙 (endsObject _root_.id [(F, true)]) =
    (X ◁ (ρ_ (Xᘁ : C)).hom ≫ legU j X ≫ (ρ_ F).inv) ≫
      ((ρ_ F).hom ≫ e.inv) ≫ E.antipode ≫ e.hom ≫ (ρ_ F).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hγe, ← hX]
  simp only [boxMap, Slice.eval, padEnds, Generator.eval, crossingMap, Generator.src, Generator.tgt,
    Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons, Canon.tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip]
  monoidal

end Values

end Kirby.KL
