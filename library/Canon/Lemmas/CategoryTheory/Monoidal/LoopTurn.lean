import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Loops through a coupon on a self-dual object

A loop of a self-dual object `X` through a coupon `g` on `X ⊗ E` may be rewritten as a closed loop
beside a strand of `E`, once the coupon slides around the evaluation.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.LoopTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [ExactPairing X X]

/-- A pair of strands acts through a coupon on the second of them and a bundle. -/
def act {A : C} (g : X ⊗ A ⟶ X ⊗ A) : (X ⊗ X) ⊗ A ⟶ A :=
  (α_ X X A).hom ≫ X ◁ g ≫ (α_ X X A).inv ≫ ε_ X X ▷ A ≫ (λ_ A).hom

/-- A morphism with a marked last strand, the input of which is bent upwards. -/
def bendAt {L M : C} (F : L ⊗ X ⟶ M ⊗ X) : L ⟶ M ⊗ (X ⊗ X) :=
  (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ F ▷ X ≫ (α_ M X X).hom

/-- The bent morphism acting on a bundle. -/
def loopAct {L M A : C} (F : L ⊗ X ⟶ M ⊗ X) (g : X ⊗ A ⟶ X ⊗ A) : L ⊗ A ⟶ M ⊗ A :=
  bendAt F ▷ A ≫ (α_ M (X ⊗ X) A).hom ≫ M ◁ act g

/-- The closure of the marked last strand. -/
def closing {L M : C} (F : L ⊗ X ⟶ M ⊗ X) : L ⟶ M :=
  bendAt F ≫ M ◁ ε_ X X ≫ (ρ_ M).hom

variable {E' : C}

/-- A coupon on the dual bundle and the marked strand, after a new minimum of the bundle. -/
def extend (E : C) [ExactPairing E E'] (M : C) (f : E' ⊗ X ⟶ E' ⊗ X) : M ⊗ X ⟶ (M ⊗ (E ⊗ E')) ⊗ X :=
  𝟙 _ ⊗≫ M ◁ (η_ E E' ▷ X) ⊗≫ (M ⊗ E) ◁ f ⊗≫ 𝟙 _

/-- Turning the coupon around the maxima. -/
theorem loopAct_eq_closing {L M E : C} [ExactPairing E E'] (F : L ⊗ X ⟶ M ⊗ X) (f : E' ⊗ X ⟶ E' ⊗ X)
    (g : X ⊗ E ⟶ X ⊗ E)
    (h : f ▷ (X ⊗ E) ≫ ε_ (X ⊗ E) (E' ⊗ X) = (E' ⊗ X) ◁ g ≫ ε_ (X ⊗ E) (E' ⊗ X)) :
    loopAct F g = closing (F ≫ extend E M f) ▷ E ⊗≫ M ◁ E ◁ ε_ E E' ⊗≫ 𝟙 _ := by
  simp only [loopAct, closing, bendAt, extend, act]
  symm
  calc _ = 𝟙 _ ⊗≫ (L ◁ η_ X X) ▷ E ⊗≫ F ▷ X ▷ E ⊗≫ M ◁ η_ E E' ▷ (X ⊗ X ⊗ E) ⊗≫
        (M ⊗ E) ◁ (f ▷ (X ⊗ E) ≫ (𝟙 _ ⊗≫ E' ◁ (ε_ X X ▷ E) ⊗≫ ε_ E E')) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (L ◁ η_ X X) ▷ E ⊗≫ F ▷ X ▷ E ⊗≫ M ◁ η_ E E' ▷ (X ⊗ X ⊗ E) ⊗≫
        (M ⊗ E) ◁ ((E' ⊗ X) ◁ g ≫ (𝟙 _ ⊗≫ E' ◁ (ε_ X X ▷ E) ⊗≫ ε_ E E')) ⊗≫ 𝟙 _ := by
        rw [← ExactPairing.tensor_evaluation, h]
    _ = 𝟙 _ ⊗≫ (L ◁ η_ X X) ▷ E ⊗≫ F ▷ X ▷ E ⊗≫
        M ◁ (η_ E E' ▷ (X ⊗ X ⊗ E) ≫ (E ⊗ E') ◁ (X ◁ g ⊗≫ ε_ X X ▷ E ⊗≫ 𝟙 E)) ⊗≫
        M ◁ E ◁ ε_ E E' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (L ◁ η_ X X) ▷ E ⊗≫ F ▷ X ▷ E ⊗≫
        M ◁ (X ◁ g ⊗≫ ε_ X X ▷ E ⊗≫ 𝟙 E) ⊗≫
        M ◁ (η_ E E' ▷ E ⊗≫ E ◁ ε_ E E') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The slid diagram: the neighbouring strand becomes the left of the two parallels. -/
theorem slid_eq {L M : C} (F : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X)) :
    𝟙 (L ⊗ X) ⊗≫ (L ◁ η_ X X) ▷ X ⊗≫ (L ◁ X ◁ η_ X X ▷ X) ▷ X ⊗≫
        (F ▷ X) ▷ (X ⊗ X) ⊗≫ (M ⊗ X ⊗ X ⊗ X) ◁ (ε_ X X ≫ η_ X X) ⊗≫
        (M ◁ X ◁ ε_ X X ▷ X) ▷ X ⊗≫ (M ◁ ε_ X X) ▷ X ⊗≫ 𝟙 (M ⊗ X) =
      𝟙 (L ⊗ X) ⊗≫ L ◁ (X ◁ η_ X X) ⊗≫ F ▷ X ⊗≫ M ◁ (X ◁ ε_ X X) ⊗≫ 𝟙 (M ⊗ X) :=
  calc _ = 𝟙 (L ⊗ X) ⊗≫ (L ◁ η_ X X) ▷ X ⊗≫ L ◁ X ◁ (η_ X X ▷ (X ⊗ X)) ⊗≫
        (((L ⊗ X ⊗ X) ⊗ X) ◁ ε_ X X ≫ (F ▷ X) ▷ 𝟙_ C) ⊗≫
        (M ⊗ X ⊗ X ⊗ X) ◁ η_ X X ⊗≫
        (M ◁ X ◁ ε_ X X ▷ X) ▷ X ⊗≫ (M ◁ ε_ X X) ▷ X ⊗≫ 𝟙 (M ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 (L ⊗ X) ⊗≫ (L ◁ η_ X X) ▷ X ⊗≫
        L ◁ X ◁ (η_ X X ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ ε_ X X) ⊗≫
        F ▷ X ⊗≫ M ◁ X ◁ ((X ⊗ X) ◁ η_ X X ≫ ε_ X X ▷ (X ⊗ X)) ⊗≫
        (M ◁ ε_ X X) ▷ X ⊗≫ 𝟙 (M ⊗ X) := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ L ◁ X ◁ η_ X X ⊗≫
        F ▷ X ⊗≫ M ◁ X ◁ ε_ X X ⊗≫ M ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (η_ X X) (ε_ X X), whisker_exchange (ε_ X X) (η_ X X)]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
        monoidal

/-- After the slide the coupon is pushed off the maximum of the parallel and the dual strand. -/
theorem slid_comp_evaluation {L M A A' : C} [ExactPairing A A']
    (F : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X)) (k : (A' ⊗ X) ⊗ (X ⊗ X) ⟶ (A' ⊗ X) ⊗ (X ⊗ X))
    (f : A' ⊗ X ⟶ A' ⊗ X)
    (hk : k ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ 𝟙 _ = 𝟙 _ ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ f) :
    (𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ⊗≫
        ((F ⊗≫ M ◁ (η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X)) ⊗≫ (M ⊗ (X ⊗ A)) ◁ k) ▷ X) ⊗≫
        (M ⊗ (X ⊗ A) ⊗ (A' ⊗ X) ⊗ X) ◁ ε_ X X ⊗≫ 𝟙 _ :
          L ⊗ X ⟶ (M ⊗ ((X ⊗ A) ⊗ (A' ⊗ X))) ⊗ X) ▷ A ⊗≫
      M ◁ (X ⊗ A) ◁ ε_ (X ⊗ A) (A' ⊗ X) ⊗≫ 𝟙 (M ⊗ (X ⊗ A)) =
    (α_ L X A).hom ≫ 𝟙 _ ⊗≫
      closing ((α_ L X X).hom ≫ F ≫ (α_ M X X).inv ≫ extend A (M ⊗ X) f) ▷ A ⊗≫
      (M ⊗ X) ◁ A ◁ ε_ A A' ⊗≫ 𝟙 (M ⊗ (X ⊗ A)) := by
  simp only [closing, bendAt, extend]
  calc _ = 𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ▷ A ⊗≫ F ▷ X ▷ A ⊗≫
        M ◁ η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X ⊗ X ⊗ A) ⊗≫
        (M ⊗ X ⊗ A) ◁ (k ▷ (X ⊗ A)) ⊗≫
        (M ⊗ X ⊗ A) ◁ (((A' ⊗ X) ⊗ X) ◁ ε_ X X ▷ A ⊗≫
          A' ◁ ε_ X X ▷ A ⊗≫ ε_ A A') ⊗≫ 𝟙 _ := by
        rw [ExactPairing.tensor_evaluation (X₁ := X) (X₂ := A)]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ▷ A ⊗≫ F ▷ X ▷ A ⊗≫
        M ◁ η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X ⊗ X ⊗ A) ⊗≫
        (M ⊗ X ⊗ A) ◁ (k ▷ (X ⊗ A)) ⊗≫
        (M ⊗ X ⊗ A) ◁ A' ◁ ((X ⊗ X) ◁ ε_ X X ≫ ε_ X X ▷ 𝟙_ C) ▷ A ⊗≫
        (M ⊗ X ⊗ A) ◁ ε_ A A' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ▷ A ⊗≫ F ▷ X ▷ A ⊗≫
        M ◁ η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X ⊗ X ⊗ A) ⊗≫
        (M ⊗ X ⊗ A) ◁ ((k ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ 𝟙 (A' ⊗ X)) ▷ (X ⊗ A)) ⊗≫
        (M ⊗ X ⊗ A) ◁ A' ◁ (ε_ X X) ▷ A ⊗≫
        (M ⊗ X ⊗ A) ◁ ε_ A A' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ▷ A ⊗≫ F ▷ X ▷ A ⊗≫
        M ◁ η_ X X ▷ (X ⊗ X ⊗ X ⊗ A) ⊗≫
        M ◁ X ◁ (η_ A A' ▷ (X ⊗ X) ≫ (A ⊗ A') ◁ ε_ X X) ▷ (X ⊗ X ⊗ A) ⊗≫
        (M ⊗ X ⊗ A) ◁ (f ▷ (X ⊗ A)) ⊗≫
        (M ⊗ X ⊗ A) ◁ A' ◁ (ε_ X X) ▷ A ⊗≫
        (M ⊗ X ⊗ A) ◁ ε_ A A' ⊗≫ 𝟙 _ := by
        rw [hk, ExactPairing.tensor_coevaluation (X₁ := X) (X₂ := A)]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (X ◁ η_ X X) ▷ A ⊗≫ F ▷ X ▷ A ⊗≫
        M ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ▷ (X ⊗ X ⊗ A) ⊗≫
        M ◁ X ◁ η_ A A' ▷ (X ⊗ X ⊗ A) ⊗≫
        (M ⊗ X ⊗ A) ◁ (f ▷ (X ⊗ A)) ⊗≫
        (M ⊗ X ⊗ A) ◁ A' ◁ (ε_ X X) ▷ A ⊗≫
        (M ⊗ X ⊗ A) ◁ ε_ A A' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (η_ A A') (ε_ X X)]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- A coupon on the bottom of a loop moves to its returning strand. -/
theorem closing_comp_whiskerLeft {L M : C} (F : L ⊗ X ⟶ M ⊗ X) (r : X ⟶ X)
    (hr : η_ X X ≫ r ▷ X = η_ X X ≫ X ◁ r) :
    closing (L ◁ r ≫ F) = (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ (F ⊗ₘ r) ≫
      (α_ M X X).hom ≫ M ◁ ε_ X X ≫ (ρ_ M).hom := by
  simp only [closing, bendAt, tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ L ◁ (η_ X X ≫ r ▷ X) ⊗≫ F ▷ X ⊗≫ M ◁ ε_ X X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (η_ X X ≫ X ◁ r) ⊗≫ F ▷ X ⊗≫ M ◁ ε_ X X ⊗≫ 𝟙 _ := by rw [hr]
    _ = _ := by monoidal

/-- A coupon on a dual bundle between a minimum and a maximum is the coupon on the bundle. -/
theorem coevaluation_coupon_evaluation {E : C} [ExactPairing E E'] (f : E' ⟶ E') (g : E ⟶ E)
    (h : f ▷ E ≫ ε_ E E' = E' ◁ g ≫ ε_ E E') :
    η_ E E' ▷ E ⊗≫ E ◁ (f ▷ E ≫ ε_ E E') = (λ_ E).hom ≫ g ≫ (ρ_ E).inv :=
  calc _ = 𝟙 _ ⊗≫ (η_ E E' ▷ E ≫ (E ⊗ E') ◁ g) ⊗≫ E ◁ ε_ E E' := by
        rw [h]
        monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ E E' ▷ E ⊗≫ E ◁ ε_ E E') := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- A loop acting on the empty bundle. -/
theorem loopAct_unit {L M : C} (F : L ⊗ X ⟶ M ⊗ X) (r : X ⟶ X) (g : X ⊗ 𝟙_ C ⟶ X ⊗ 𝟙_ C)
    (hg : g = (ρ_ X).hom ≫ r ≫ (ρ_ X).inv) :
    loopAct F g = (ρ_ L).hom ≫ ((ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ (F ⊗ₘ r) ≫
      (α_ M X X).hom ≫ M ◁ ε_ X X ≫ (ρ_ M).hom) ≫ (ρ_ M).inv := by
  subst hg
  simp only [loopAct, bendAt, act, tensorHom_def]
  monoidal

/-- One strand more: slide it over the loop and turn the rest back. -/
theorem loopAct_step {L M A A' : C} [ExactPairing A A'] (F₁ : L ⊗ X ⟶ M ⊗ X)
    (F₂ : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X))
    (fE : (A' ⊗ X) ⊗ X ⟶ (A' ⊗ X) ⊗ X) (gE : X ⊗ (X ⊗ A) ⟶ X ⊗ (X ⊗ A))
    (fA : A' ⊗ X ⟶ A' ⊗ X) (gA : X ⊗ A ⟶ X ⊗ A)
    (k : (A' ⊗ X) ⊗ (X ⊗ X) ⟶ (A' ⊗ X) ⊗ (X ⊗ X))
    (hE : fE ▷ (X ⊗ (X ⊗ A)) ≫ ε_ (X ⊗ (X ⊗ A)) ((A' ⊗ X) ⊗ X) =
      ((A' ⊗ X) ⊗ X) ◁ gE ≫ ε_ (X ⊗ (X ⊗ A)) ((A' ⊗ X) ⊗ X))
    (hA : fA ▷ (X ⊗ A) ≫ ε_ (X ⊗ A) (A' ⊗ X) = (A' ⊗ X) ◁ gA ≫ ε_ (X ⊗ A) (A' ⊗ X))
    (hk : k ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ 𝟙 _ = 𝟙 _ ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ fA)
    (hslide : closing (F₁ ≫ extend (X ⊗ A) M fE) ▷ X = 𝟙 (L ⊗ X) ⊗≫ L ◁ (X ◁ η_ X X) ⊗≫
      ((F₂ ⊗≫ M ◁ (η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X)) ⊗≫ (M ⊗ (X ⊗ A)) ◁ k) ▷ X) ⊗≫
        (M ⊗ (X ⊗ A) ⊗ (A' ⊗ X) ⊗ X) ◁ ε_ X X ⊗≫
          𝟙 ((M ⊗ ((X ⊗ A) ⊗ (A' ⊗ X))) ⊗ X)) :
    loopAct F₁ gE = (α_ L X A).inv ≫
      loopAct ((α_ L X X).hom ≫ F₂ ≫ (α_ M X X).inv) gA ≫ (α_ M X A).hom := by
  rw [loopAct_eq_closing F₁ fE gE hE, loopAct_eq_closing _ fA gA hA]
  calc _ = 𝟙 _ ⊗≫ (closing (F₁ ≫ extend (X ⊗ A) M fE) ▷ X) ▷ A ⊗≫
        M ◁ (X ⊗ A) ◁ ε_ (X ⊗ A) (A' ⊗ X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙 (L ⊗ X) ⊗≫ L ◁ (X ◁ η_ X X) ⊗≫
      ((F₂ ⊗≫ M ◁ (η_ (X ⊗ A) (A' ⊗ X) ▷ (X ⊗ X)) ⊗≫ (M ⊗ (X ⊗ A)) ◁ k) ▷ X) ⊗≫
        (M ⊗ (X ⊗ A) ⊗ (A' ⊗ X) ⊗ X) ◁ ε_ X X ⊗≫
          𝟙 ((M ⊗ ((X ⊗ A) ⊗ (A' ⊗ X))) ⊗ X)) ▷ A ⊗≫
        M ◁ (X ⊗ A) ◁ ε_ (X ⊗ A) (A' ⊗ X) ⊗≫ 𝟙 (M ⊗ (X ⊗ A))) := by
        rw [hslide]
    _ = _ := by
        rw [slid_comp_evaluation F₂ k fA hk]
        simp only [Category.assoc]
        monoidal

/-- The band sum of the neighbouring strand with a parallel of the loop, drawn with nested
minima and maxima. -/
def slidForm {L M : C} (F : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X)) : L ⊗ X ⟶ M ⊗ X :=
  (ρ_ L).inv ▷ X ≫ (L ◁ η_ (X ⊗ X) (X ⊗ X)) ▷ X ≫ (α_ L (X ⊗ X) (X ⊗ X)).inv ▷ X ≫
    (α_ (L ⊗ (X ⊗ X)) (X ⊗ X) X).hom ≫ (L ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫
    (F ⊗ₘ (X ◁ (ε_ X X ≫ η_ X X))) ≫
    (M ⊗ (X ⊗ X)) ◁ (α_ X X X).inv ≫ (α_ (M ⊗ (X ⊗ X)) (X ⊗ X) X).inv ≫
    (α_ M (X ⊗ X) (X ⊗ X)).hom ▷ X ≫ (M ◁ ε_ (X ⊗ X) (X ⊗ X)) ▷ X ≫ (ρ_ M).hom ▷ X

theorem slidForm_eq {L M : C} (F : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X)) :
    slidForm F = 𝟙 (L ⊗ X) ⊗≫ L ◁ (X ◁ η_ X X) ⊗≫ F ▷ X ⊗≫ M ◁ (X ◁ ε_ X X) ⊗≫ 𝟙 (M ⊗ X) := by
  rw [← slid_eq F, slidForm, tensorHom_def, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation]
  monoidal

omit [ExactPairing X X] in
/-- A coupon on the dual bundle beside the marked strand, written with associators. -/
theorem extend_eq {E : C} [ExactPairing E E'] (M : C) (f : E' ⊗ X ⟶ E' ⊗ X) :
    extend E M f = ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ▷ X ≫
      ((α_ (M ⊗ E) E' X).hom ≫ (M ⊗ E) ◁ f ≫ (α_ (M ⊗ E) E' X).inv) ≫ (α_ M E E').hom ▷ X := by
  simp only [extend]
  monoidal

/-- Closing commutes with a morphism beside the marked strand. -/
theorem closing_comp_whiskerRight {L M N : C} (F : L ⊗ X ⟶ M ⊗ X) (h : M ⟶ N) :
    closing (F ≫ h ▷ X) = closing F ≫ h := by
  simp only [closing, bendAt]
  calc _ = 𝟙 _ ⊗≫ L ◁ η_ X X ⊗≫ F ▷ X ⊗≫ (h ▷ (X ⊗ X) ≫ N ◁ ε_ X X) ⊗≫ 𝟙 N := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- One strand more, from the slide of the extended family. -/
theorem loopAct_step' {L M A A' : C} [ExactPairing A A'] (F₁ : L ⊗ X ⟶ M ⊗ X)
    (F₂ : L ⊗ (X ⊗ X) ⟶ M ⊗ (X ⊗ X))
    (fE : (A' ⊗ X) ⊗ X ⟶ (A' ⊗ X) ⊗ X) (gE : X ⊗ (X ⊗ A) ⟶ X ⊗ (X ⊗ A))
    (fA : A' ⊗ X ⟶ A' ⊗ X) (gA : X ⊗ A ⟶ X ⊗ A)
    (k : (A' ⊗ X) ⊗ (X ⊗ X) ⟶ (A' ⊗ X) ⊗ (X ⊗ X))
    (hE : fE ▷ (X ⊗ (X ⊗ A)) ≫ ε_ (X ⊗ (X ⊗ A)) ((A' ⊗ X) ⊗ X) =
      ((A' ⊗ X) ⊗ X) ◁ gE ≫ ε_ (X ⊗ (X ⊗ A)) ((A' ⊗ X) ⊗ X))
    (hA : fA ▷ (X ⊗ A) ≫ ε_ (X ⊗ A) (A' ⊗ X) = (A' ⊗ X) ◁ gA ≫ ε_ (X ⊗ A) (A' ⊗ X))
    (hk : k ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ 𝟙 _ = 𝟙 _ ⊗≫ A' ◁ (ε_ X X ▷ X) ⊗≫ fA)
    (hslide : closing (F₁ ≫ ((ρ_ M).inv ≫ M ◁ η_ (X ⊗ A) (A' ⊗ X) ≫
        (α_ M (X ⊗ A) (A' ⊗ X)).inv) ▷ X ≫ (α_ (M ⊗ (X ⊗ A)) (A' ⊗ X) X).hom ≫
          (M ⊗ (X ⊗ A)) ◁ fE ≫ (α_ (M ⊗ (X ⊗ A)) (A' ⊗ X) X).inv) ▷ X =
      slidForm (F₂ ≫ ((ρ_ M).inv ≫ M ◁ η_ (X ⊗ A) (A' ⊗ X) ≫
        (α_ M (X ⊗ A) (A' ⊗ X)).inv) ▷ (X ⊗ X) ≫
          (α_ (M ⊗ (X ⊗ A)) (A' ⊗ X) (X ⊗ X)).hom ≫ (M ⊗ (X ⊗ A)) ◁ k ≫
            (α_ (M ⊗ (X ⊗ A)) (A' ⊗ X) (X ⊗ X)).inv)) :
    loopAct F₁ gE = (α_ L X A).inv ≫
      loopAct ((α_ L X X).hom ≫ F₂ ≫ (α_ M X X).inv) gA ≫ (α_ M X A).hom := by
  refine loopAct_step F₁ F₂ fE gE fA gA k hE hA hk ?_
  rw [extend_eq, ← Category.assoc F₁, ← Category.assoc, closing_comp_whiskerRight,
    comp_whiskerRight]
  simp only [Category.assoc]
  rw [hslide, slidForm_eq]
  monoidal

/-- A morphism to the marked strand, bent upwards. -/
def bend {L : C} (F : L ⊗ X ⟶ X) : L ⟶ X ⊗ X :=
  (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ F ▷ X

theorem loopAct_unitor {L A : C} (F : L ⊗ X ⟶ X) (g : X ⊗ A ⟶ X ⊗ A) :
    loopAct (F ≫ (λ_ X).inv) g = bend F ▷ A ≫ act g ≫ (λ_ A).inv := by
  simp only [loopAct, bendAt, bend]
  monoidal

theorem bend_leftUnitor : bend (λ_ X).hom = η_ X X := by
  simp only [bend]
  monoidal

theorem bend_comp_bend {L : C} (F : L ⊗ X ⟶ X) (G : (X ⊗ X) ⊗ X ⟶ X) :
    bend F ≫ bend G = bend (bend F ▷ X ≫ G) := by
  simp only [bend]
  calc _ = 𝟙 _ ⊗≫ ((L ◁ η_ X X ⊗≫ F ▷ X) ▷ 𝟙_ C ≫ (X ⊗ X) ◁ η_ X X) ⊗≫ G ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- A bent morphism joined by a maximum to the first end of a pair. -/
theorem bend_whiskerRight_merge {L : C} (F : L ⊗ X ⟶ X) :
    bend F ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
        X ◁ ((α_ X X X).inv ≫ ε_ X X ▷ X ≫ (λ_ X).hom) =
      (α_ L X X).inv ≫ F ▷ X :=
  calc _ = 𝟙 _ ⊗≫ L ◁ η_ X X ▷ (X ⊗ X) ⊗≫
        (F ▷ (X ⊗ X) ≫ X ◁ ε_ X X) ▷ X ⊗≫ 𝟙 _ := by
        simp only [bend]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ▷ X ⊗≫ F ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

theorem whiskerLeft_act_eq {A : C} (P : C) (g : X ⊗ A ⟶ X ⊗ A) :
    (α_ P (X ⊗ X) A).hom ≫ P ◁ act g = ((α_ P X X).inv ▷ A) ≫
      ((α_ (P ⊗ X) X A).hom ≫ (P ⊗ X) ◁ g ≫ (α_ (P ⊗ X) X A).inv) ≫
        ((α_ P X X).hom ≫ P ◁ ε_ X X ≫ (ρ_ P).hom) ▷ A := by
  simp only [act]
  monoidal

/-- A loop carrying a coupon of its own cancels, leaving the coupon of the bundle. -/
theorem loopAct_cut {L M E : C} [ExactPairing E E'] (F : L ⊗ X ⟶ M ⊗ X) (r : X ⟶ X)
    (f : E' ⊗ X ⟶ E' ⊗ X) (g : X ⊗ E ⟶ X ⊗ E) (f₀ : E' ⟶ E') (g₀ : E ⟶ E) (F₀ : L ⟶ M)
    (hr : η_ X X ≫ r ▷ X = η_ X X ≫ X ◁ r)
    (h : f ▷ (X ⊗ E) ≫ ε_ (X ⊗ E) (E' ⊗ X) = (E' ⊗ X) ◁ g ≫ ε_ (X ⊗ E) (E' ⊗ X))
    (h₀ : f₀ ▷ E ≫ ε_ E E' = E' ◁ g₀ ≫ ε_ E E')
    (hcancel : (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫
      ((F ≫ ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ▷ X ≫
        (α_ (M ⊗ E) E' X).hom ≫ (M ⊗ E) ◁ f ≫ (α_ (M ⊗ E) E' X).inv) ⊗ₘ r) ≫
      (α_ ((M ⊗ E) ⊗ E') X X).hom ≫ ((M ⊗ E) ⊗ E') ◁ ε_ X X ≫ (ρ_ _).hom =
        F₀ ≫ ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ≫ (M ⊗ E) ◁ f₀) :
    loopAct (L ◁ r ≫ F) g = F₀ ▷ E ≫ M ◁ g₀ := by
  have e : (L ◁ r ≫ F) ≫ ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ▷ X ≫
      ((α_ (M ⊗ E) E' X).hom ≫ (M ⊗ E) ◁ f ≫ (α_ (M ⊗ E) E' X).inv) ≫ (α_ M E E').hom ▷ X =
      (L ◁ r ≫ (F ≫ ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ▷ X ≫
        (α_ (M ⊗ E) E' X).hom ≫ (M ⊗ E) ◁ f ≫ (α_ (M ⊗ E) E' X).inv)) ≫
          (α_ M E E').hom ▷ X := by
    simp only [Category.assoc]
  rw [loopAct_eq_closing _ f g h, extend_eq, e, closing_comp_whiskerRight,
    closing_comp_whiskerLeft _ r hr]
  simp only [Category.assoc] at hcancel ⊢
  calc _ = 𝟙 _ ⊗≫ ((ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫
      ((F ≫ ((ρ_ M).inv ≫ M ◁ η_ E E' ≫ (α_ M E E').inv) ▷ X ≫
        (α_ (M ⊗ E) E' X).hom ≫ (M ⊗ E) ◁ f ≫ (α_ (M ⊗ E) E' X).inv) ⊗ₘ r) ≫
      (α_ ((M ⊗ E) ⊗ E') X X).hom ≫ ((M ⊗ E) ⊗ E') ◁ ε_ X X ≫ (ρ_ _).hom) ▷ E ⊗≫
        M ◁ E ◁ ε_ E E' ⊗≫ 𝟙 (M ⊗ E) := by
        monoidal
    _ = 𝟙 _ ⊗≫ F₀ ▷ E ⊗≫ M ◁ (η_ E E' ▷ E ⊗≫ E ◁ (f₀ ▷ E ≫ ε_ E E')) ⊗≫ 𝟙 (M ⊗ E) := by
        rw [hcancel]
        monoidal
    _ = _ := by
        rw [coevaluation_coupon_evaluation f₀ g₀ h₀]
        monoidal

end CategoryTheory.LoopTurn
