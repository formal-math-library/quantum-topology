/-
Duals in `C_A` make a lax monoidal forgetful functor the tensor product over `A`.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals force the tensor product over `A`

Let a lax monoidal structure on the forgetful functor from `C_A` carry the evaluation and the
coevaluation of every dual to the cap and the cup.  The two zigzags then show that the structure
maps with the unit are the actions, so that every structure map is balanced, and the cup followed
by a structure map splits it: each is a coequaliser of the inner actions.

## Main result

* `DefectTQFT.SpecialOrbifoldDatum.isTensorOver_of_duality`
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The zigzag beside a third object. -/
theorem coevaluation_whisker_evaluation (X W Y : C) [ExactPairing X W] :
    η_ X W ▷ (X ⊗ Y) ≫ (α_ X W (X ⊗ Y)).hom ≫
        X ◁ ((α_ W X Y).inv ≫ ε_ X W ▷ Y ≫ (λ_ Y).hom) = (λ_ (X ⊗ Y)).hom := by
  calc
    _ = 𝟙 (𝟙_ C ⊗ (X ⊗ Y)) ⊗≫ (η_ X W ▷ X ⊗≫ X ◁ ε_ X W) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

section Snake

variable {A B X W : C} [ExactPairing X W]

/-- A zigzag moves a map after a cap to the other factor of a cup. -/
theorem cup_whisker_cap (a : A ⊗ X ⟶ X) (H : X ⟶ X ⊗ B) :
    ((ρ_ A).inv ≫ A ◁ η_ X W ≫ (α_ A X W).inv ≫ a ▷ W) ▷ X ≫ (α_ X W X).hom ≫
        X ◁ (W ◁ H ≫ (α_ W X B).inv ≫ ε_ X W ▷ B ≫ (λ_ B).hom) =
      A ◁ H ≫ (α_ A X B).inv ≫ a ▷ B := by
  calc
    _ = 𝟙 (A ⊗ X) ⊗≫ A ◁ η_ X W ▷ X ⊗≫ (a ▷ (W ⊗ X) ≫ X ◁ (W ◁ H)) ⊗≫
        X ◁ ε_ X W ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (A ⊗ X) ⊗≫ A ◁ (η_ X W ▷ X ≫ (X ⊗ W) ◁ H) ⊗≫
        (a ▷ (W ⊗ (X ⊗ B)) ≫ X ◁ (((α_ W X B).inv ≫ ε_ X W ▷ B) : W ⊗ (X ⊗ B) ⟶ 𝟙_ C ⊗ B)) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 (A ⊗ X) ⊗≫ A ◁ (𝟙_ C ◁ H ≫ η_ X W ▷ (X ⊗ B)) ⊗≫
        ((A ⊗ X) ◁ ((α_ W X B).inv ≫ ε_ X W ▷ B) ≫ a ▷ (𝟙_ C ⊗ B)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]
    _ = 𝟙 (A ⊗ X) ⊗≫ A ◁ H ⊗≫
        A ◁ ((η_ X W ▷ X ⊗≫ X ◁ ε_ X W) ▷ B) ⊗≫ a ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Snake

section Dual

variable [RightRigidCategory C] {A X : C}

/-- The evaluation pairs the dual action with the action. -/
theorem dualActLeft_evaluation (l : A ⊗ X ⟶ X) :
    dualActLeft l ▷ X ≫ ε_ X (Xᘁ : C) =
      (α_ (Xᘁ : C) A X).hom ≫ (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C) := by
  unfold dualActLeft
  calc
    _ = 𝟙 (((Xᘁ : C) ⊗ A) ⊗ X) ⊗≫ (Xᘁ : C) ◁ A ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        (Xᘁ : C) ◁ l ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        (ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (((Xᘁ : C) ⊗ A) ⊗ X) ⊗≫ (Xᘁ : C) ◁ A ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        (Xᘁ : C) ◁ (l ▷ ((Xᘁ : C) ⊗ X) ≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ ε_ X (Xᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 (((Xᘁ : C) ⊗ A) ⊗ X) ⊗≫ (Xᘁ : C) ◁ A ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        (Xᘁ : C) ◁ ((A ⊗ X) ◁ ε_ X (Xᘁ : C) ≫ l ▷ 𝟙_ C) ⊗≫ ε_ X (Xᘁ : C) := by
      rw [whisker_exchange]
    _ = 𝟙 (((Xᘁ : C) ⊗ A) ⊗ X) ⊗≫
        (Xᘁ : C) ◁ A ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫
        (Xᘁ : C) ◁ l ⊗≫ ε_ X (Xᘁ : C) := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A map out of `Xᘁ ⊗ A` that pairs with the action on `X` factors through the dual action. -/
theorem dualActLeft_factor (l : A ⊗ X ⟶ X) {Z V : C} (Q : 𝟙_ C ⟶ X ⊗ Z)
    (g : ((Xᘁ : C) ⊗ X) ⊗ Z ⟶ V) (h : 𝟙_ C ⊗ Z ⟶ V) (hg : g = ε_ X (Xᘁ : C) ▷ Z ≫ h) :
    (ρ_ _).inv ≫ ((Xᘁ : C) ⊗ A) ◁ Q ≫ (α_ (Xᘁ : C) A (X ⊗ Z)).hom ≫
        (Xᘁ : C) ◁ ((α_ A X Z).inv ≫ l ▷ Z) ≫ (α_ (Xᘁ : C) X Z).inv ≫ g =
      dualActLeft l ≫ (ρ_ _).inv ≫ (Xᘁ : C) ◁ Q ≫ (α_ (Xᘁ : C) X Z).inv ≫ g := by
  subst hg
  calc
    _ = 𝟙 ((Xᘁ : C) ⊗ A) ⊗≫ ((Xᘁ : C) ⊗ A) ◁ Q ⊗≫
        ((α_ (Xᘁ : C) A X).hom ≫ (Xᘁ : C) ◁ l ≫ ε_ X (Xᘁ : C)) ▷ Z ⊗≫ h := by monoidal
    _ = 𝟙 ((Xᘁ : C) ⊗ A) ⊗≫ (((Xᘁ : C) ⊗ A) ◁ Q ≫ dualActLeft l ▷ (X ⊗ Z)) ⊗≫
        ε_ X (Xᘁ : C) ▷ Z ≫ h := by
      rw [← dualActLeft_evaluation]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Dual

section Bimodule

variable {A M : C}

/-- The unit acts through `f` as a left module map when `f` is central. -/
theorem actLeft_actLeftBy [MonObj A] (P : BimoduleStructure A A M) {f : A ⟶ A}
    (hl : μ[A] ≫ f = A ◁ f ≫ μ[A]) (hr : μ[A] ≫ f = f ▷ A ≫ μ[A]) :
    A ◁ actLeftBy P.actLeft f ≫ P.actLeft = P.actLeft ≫ actLeftBy P.actLeft f := by
  have h1 : A ◁ actLeftBy P.actLeft f ≫ P.actLeft = f ▷ M ≫ P.actLeft := by
    calc
      _ = 𝟙 (A ⊗ M) ⊗≫ (A ◁ η[A] ≫ A ◁ f) ▷ M ⊗≫
          ((α_ A A M).hom ≫ A ◁ P.actLeft ≫ P.actLeft) := by
        unfold actLeftBy; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ ((A ◁ η[A] ≫ A ◁ f ≫ μ[A]) ▷ M ≫ P.actLeft) := by
        rw [← P.mul_actLeft]; monoidal
      _ = _ := by rw [← hl, MonObj.mul_one_assoc]; monoidal
  have h2 : P.actLeft ≫ actLeftBy P.actLeft f = f ▷ M ≫ P.actLeft := by
    calc
      _ = 𝟙 (A ⊗ M) ⊗≫ (𝟙_ C ◁ P.actLeft ≫ (η[A] ≫ f) ▷ M) ≫ P.actLeft := by
        unfold actLeftBy; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ (η[A] ▷ A ≫ f ▷ A) ▷ M ⊗≫
          ((α_ A A M).hom ≫ A ◁ P.actLeft ≫ P.actLeft) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ ((η[A] ▷ A ≫ f ▷ A ≫ μ[A]) ▷ M ≫ P.actLeft) := by
        rw [← P.mul_actLeft]; monoidal
      _ = _ := by rw [← hr, MonObj.one_mul_assoc]; monoidal
  rw [h1, h2]

/-- A map from the unit, moved across `A` and acted on, after the unit of `A`. -/
theorem one_whisker_actLeft [MonObj A] (P : BimoduleStructure A A M) (e : 𝟙_ C ⟶ M) :
    η[A] ≫ (ρ_ A).inv ≫ A ◁ e ≫ P.actLeft = e := by
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ (η[A] ▷ 𝟙_ C ≫ A ◁ e) ≫ P.actLeft := by monoidal
    _ = _ := by rw [← whisker_exchange, Category.assoc, P.one_actLeft]; monoidal

/-- The unit acts through any `f` on the right as a left module map. -/
theorem actLeft_actRightBy [MonObj A] (P : BimoduleStructure A A M) (f : A ⟶ A) :
    A ◁ actRightBy P.actRight f ≫ P.actLeft = P.actLeft ≫ actRightBy P.actRight f := by
  calc
    _ = 𝟙 (A ⊗ M) ⊗≫ (A ⊗ M) ◁ (η[A] ≫ f) ⊗≫
        ((α_ A M A).hom ≫ A ◁ P.actRight ≫ P.actLeft) := by
      unfold actRightBy; monoidal
    _ = 𝟙 (A ⊗ M) ⊗≫ ((A ⊗ M) ◁ (η[A] ≫ f) ≫ P.actLeft ▷ A) ≫ P.actRight := by
      rw [← P.actLeft_actRight]; monoidal
    _ = _ := by rw [whisker_exchange]; unfold actRightBy; monoidal

end Bimodule

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable {D : SpecialOrbifoldDatum k θ}

theorem psi_inv_mul_left : μ[D.A] ≫ D.psi.inv = D.A ◁ D.psi.inv ≫ μ[D.A] := by
  rw [← cancel_mono D.psi.hom]
  simp [D.psi_mul_left]

theorem psi_inv_mul_right : μ[D.A] ≫ D.psi.inv = D.psi.inv ▷ D.A ≫ μ[D.A] := by
  rw [← cancel_mono D.psi.hom]
  simp [D.psi_mul_right]

namespace CrossingObject

variable (X : D.CrossingObject)

/-- The map inside a cap. -/
private def capCore : X.X ⟶ X.X ⊗ D.A :=
  (ρ_ X.X).inv ≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ X.X D.A D.A).inv ≫
    (actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight) ▷ D.A ≫
      X.X ◁ D.psi.inv

/-- The map on `X` inside a cup. -/
private def cupCore : X.X ⟶ X.X :=
  actLeftBy X.bimodule.actLeft D.psi.inv ≫ actRightBy X.bimodule.actRight D.psi.hom

private theorem capLeft_eq :
    X.capLeft = (X.Xᘁ : C) ◁ X.capCore ≫ (α_ (X.Xᘁ : C) X.X D.A).inv ≫
      ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ (λ_ D.A).hom := by
  unfold capLeft capCore
  calc
    _ = 𝟙 ((X.Xᘁ : C) ⊗ X.X) ⊗≫ ((X.Xᘁ : C) ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (X.Xᘁ : C) ◁ (actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight) ▷ D.A ⊗≫
        (ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ 𝟙_ C ◁ D.psi.inv) ⊗≫ 𝟙 D.A := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem cupLeft_eq :
    X.cupLeft = (ρ_ D.A).inv ≫ D.A ◁ η_ X.X (X.Xᘁ : C) ≫ (α_ D.A X.X (X.Xᘁ : C)).inv ≫
      (X.bimodule.actLeft ≫ X.cupCore) ▷ (X.Xᘁ : C) := by
  have h : X.bimodule.actLeft ≫ actLeftBy X.bimodule.actLeft D.psi.inv =
      D.psi.inv ▷ X.X ≫ X.bimodule.actLeft := by
    rw [← actLeft_actLeftBy X.bimodule psi_inv_mul_left psi_inv_mul_right]
    calc
      _ = 𝟙 (D.A ⊗ X.X) ⊗≫ (D.A ◁ η[D.A] ≫ D.A ◁ D.psi.inv) ▷ X.X ⊗≫
          ((α_ D.A D.A X.X).hom ≫ D.A ◁ X.bimodule.actLeft ≫ X.bimodule.actLeft) := by
        unfold actLeftBy; monoidal
      _ = 𝟙 (D.A ⊗ X.X) ⊗≫ ((D.A ◁ η[D.A] ≫ D.A ◁ D.psi.inv ≫ μ[D.A]) ▷ X.X ≫
          X.bimodule.actLeft) := by rw [← X.bimodule.mul_actLeft]; monoidal
      _ = _ := by rw [← psi_inv_mul_left, MonObj.mul_one_assoc]; monoidal
  rw [cupCore, reassoc_of% h]
  unfold cupLeft
  calc
    _ = 𝟙 D.A ⊗≫ (D.psi.inv ▷ 𝟙_ C ≫ D.A ◁ η_ X.X (X.Xᘁ : C)) ⊗≫
        (X.bimodule.actLeft ≫ actRightBy X.bimodule.actRight D.psi.hom) ▷ (X.Xᘁ : C) := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem actLeft_cupCore :
    D.A ◁ X.cupCore ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ X.cupCore := by
  unfold cupCore
  rw [whiskerLeft_comp, Category.assoc, actLeft_actRightBy,
    reassoc_of% (actLeft_actLeftBy X.bimodule psi_inv_mul_left psi_inv_mul_right)]

private theorem actLeft_capCore :
    D.A ◁ X.capCore ≫ (α_ D.A X.X D.A).inv ≫ X.bimodule.actLeft ▷ D.A =
      X.bimodule.actLeft ≫ X.capCore := by
  have h : D.A ◁ (actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight) ≫
      X.bimodule.actLeft = (α_ D.A X.X D.A).inv ≫ X.bimodule.actLeft ▷ D.A ≫
        actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight := by
    rw [← comp_whiskerRight_assoc,
      ← actLeft_actLeftBy X.bimodule D.psi_mul_left D.psi_mul_right]
    simp [X.bimodule.actLeft_actRight]
  generalize hq : actLeftBy X.bimodule.actLeft D.psi.hom ▷ D.A ≫ X.bimodule.actRight = q at h
  unfold capCore
  rw [hq]
  calc
    _ = 𝟙 (D.A ⊗ X.X) ⊗≫ (D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        D.A ◁ q ▷ D.A ⊗≫ ((D.A ⊗ X.X) ◁ D.psi.inv ≫ X.bimodule.actLeft ▷ D.A) := by monoidal
    _ = 𝟙 (D.A ⊗ X.X) ⊗≫ (D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (D.A ◁ q ≫ X.bimodule.actLeft) ▷ D.A ⊗≫ X.X ◁ D.psi.inv := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (D.A ⊗ X.X) ⊗≫ ((D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ≫
          X.bimodule.actLeft ▷ (D.A ⊗ D.A)) ⊗≫ q ▷ D.A ⊗≫ X.X ◁ D.psi.inv := by
      rw [h, ← hq]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

private theorem exists_snake :
    ∃ S : X.X ⟶ X.X ⊗ D.A, X.cupLeft ▷ X.X ≫ (α_ _ _ _).hom ≫ X.X ◁ X.capLeft =
      X.bimodule.actLeft ≫ S := by
  refine ⟨X.capCore ≫ X.cupCore ▷ D.A, ?_⟩
  rw [cupLeft_eq, capLeft_eq, cup_whisker_cap, comp_whiskerRight,
    ← reassoc_of% X.actLeft_capCore]

private theorem exists_snake_dual :
    ∃ S : (X.Xᘁ : C) ⟶ D.A ⊗ (X.Xᘁ : C),
      (X.Xᘁ : C) ◁ X.cupLeft ≫ (α_ _ _ _).inv ≫ X.capLeft ▷ (X.Xᘁ : C) =
        dualActLeft X.bimodule.actLeft ≫ S := by
  refine ⟨(ρ_ _).inv ≫ (X.Xᘁ : C) ◁ (η_ X.X (X.Xᘁ : C) ≫
    (X.cupCore ≫ X.capCore) ▷ (X.Xᘁ : C) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ (X.Xᘁ : C)) ≫ (λ_ _).hom), ?_⟩
  have h : X.bimodule.actLeft ≫ X.cupCore ≫ X.capCore =
      D.A ◁ (X.cupCore ≫ X.capCore) ≫ (α_ D.A X.X D.A).inv ≫ X.bimodule.actLeft ▷ D.A := by
    rw [← reassoc_of% X.actLeft_cupCore, ← X.actLeft_capCore, whiskerLeft_comp, Category.assoc]
  rw [← dualActLeft_factor X.bimodule.actLeft _ _ (λ_ _).hom rfl, cupLeft_eq, capLeft_eq]
  generalize X.capCore = H at h ⊢
  generalize X.cupCore = K at h ⊢
  calc
    _ = 𝟙 ((X.Xᘁ : C) ⊗ D.A) ⊗≫ (X.Xᘁ : C) ◁ D.A ◁ η_ X.X (X.Xᘁ : C) ⊗≫
        (X.Xᘁ : C) ◁ (X.bimodule.actLeft ≫ K ≫ H) ▷ (X.Xᘁ : C) ⊗≫
          ε_ X.X (X.Xᘁ : C) ▷ D.A ▷ (X.Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

end CrossingObject

private theorem comp_val {X Y Z : D.CrossingObject} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

private theorem id_val (X : D.CrossingObject) : (𝟙 X : X ⟶ X).1 = 𝟙 X.X := rfl

variable [MonoidalCategory D.CrossingObject] (L : (CrossingObject.forget D).LaxMonoidal)

/-- The lax structure map, between the objects of `C`. -/
abbrev tensorMap (X Y : D.CrossingObject) : X.X ⊗ Y.X ⟶ (X ⊗ Y).X :=
  L.μ X Y

/-- The lax unit map, between the objects of `C`. -/
private abbrev unitMap : 𝟙_ C ⟶ (𝟙_ D.CrossingObject).X :=
  L.ε

private theorem natural_left {X Y : D.CrossingObject} (f : X ⟶ Y) (Z : D.CrossingObject) :
    f.1 ▷ Z.X ≫ tensorMap L Y Z = tensorMap L X Z ≫ (f ▷ Z).1 :=
  L.μ_natural_left f Z

private theorem natural_right {X Y : D.CrossingObject} (Z : D.CrossingObject) (f : X ⟶ Y) :
    Z.X ◁ f.1 ≫ tensorMap L Z Y = tensorMap L Z X ≫ (Z ◁ f).1 :=
  L.μ_natural_right Z f

private theorem assoc_val (X Y Z : D.CrossingObject) :
    tensorMap L X Y ▷ Z.X ≫ tensorMap L (X ⊗ Y) Z ≫ (α_ X Y Z).hom.1 =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ tensorMap L Y Z ≫ tensorMap L X (Y ⊗ Z) :=
  L.associativity X Y Z

private theorem assoc_inv_val (X Y Z : D.CrossingObject) :
    X.X ◁ tensorMap L Y Z ≫ tensorMap L X (Y ⊗ Z) ≫ (α_ X Y Z).inv.1 =
      (α_ X.X Y.X Z.X).inv ≫ tensorMap L X Y ▷ Z.X ≫ tensorMap L (X ⊗ Y) Z := by
  rw [Iso.eq_inv_comp, ← reassoc_of% (assoc_val L X Y Z), ← comp_val, Iso.hom_inv_id, id_val,
    Category.comp_id]

/-- The comparison from `A` and the structure map, on the left. -/
private def unitLeft (X : D.CrossingObject) : D.A ⊗ X.X ⟶ X.X :=
  D.unitComparison L ▷ X.X ≫ tensorMap L (𝟙_ D.CrossingObject) X ≫ (λ_ X).hom.1

/-- The comparison from `A` and the structure map, on the right. -/
private def unitRight (X : D.CrossingObject) : X.X ⊗ D.A ⟶ X.X :=
  X.X ◁ D.unitComparison L ≫ tensorMap L X (𝟙_ D.CrossingObject) ≫ (ρ_ X).hom.1

private theorem one_unitComparison :
    η[D.A] ≫ D.unitComparison L = unitMap L :=
  one_whisker_actLeft (𝟙_ D.CrossingObject).bimodule (unitMap L)

private theorem one_unitLeft (X : D.CrossingObject) :
    η[D.A] ▷ X.X ≫ unitLeft L X = (λ_ X.X).hom := by
  rw [unitLeft, ← comp_whiskerRight_assoc, one_unitComparison]
  exact (L.left_unitality X).symm

private theorem one_unitRight (X : D.CrossingObject) :
    X.X ◁ η[D.A] ≫ unitRight L X = (ρ_ X.X).hom := by
  rw [unitRight, ← MonoidalCategory.whiskerLeft_comp_assoc, one_unitComparison]
  exact (L.right_unitality X).symm

variable [RightRigidCategory D.CrossingObject] {L}
variable (hd : ∀ X : D.CrossingObject, ∃ d : (Xᘁ : D.CrossingObject).X ≅ (X.Xᘁ : C),
      d.hom ▷ D.A ≫ dualActLeft X.bimodule.actLeft =
        (Xᘁ : D.CrossingObject).bimodule.actRight ≫ d.hom ∧
      (tensorMap L (Xᘁ : D.CrossingObject) X ≫ (ε_ X (Xᘁ : D.CrossingObject)).1) =
        d.hom ▷ X.X ≫ X.capLeft ≫ D.unitComparison L ∧
      (D.unitComparison L ≫ (η_ X (Xᘁ : D.CrossingObject)).1) =
        X.cupLeft ≫ X.X ◁ d.inv ≫ tensorMap L X (Xᘁ : D.CrossingObject))

include hd

private theorem exists_split (X : D.CrossingObject) :
    ∃ S : X.X ⟶ X.X ⊗ D.A, X.cupLeft ▷ X.X ≫ (α_ _ _ _).hom ≫ X.X ◁ X.capLeft =
        X.bimodule.actLeft ≫ S ∧
      S ≫ unitRight L X = 𝟙 X.X ∧ unitLeft L X = X.bimodule.actLeft := by
  obtain ⟨d, -, he, hn⟩ := hd X
  obtain ⟨S, hS⟩ := X.exists_snake
  have hz : (η_ X (Xᘁ : D.CrossingObject) ▷ X).1 ≫ (α_ X (Xᘁ : D.CrossingObject) X).hom.1 ≫
      (X ◁ ε_ X (Xᘁ : D.CrossingObject)).1 ≫ (ρ_ X).hom.1 = (λ_ X).hom.1 := by
    simp only [← comp_val]
    rw [ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  have key : unitLeft L X = X.bimodule.actLeft ≫ S ≫ unitRight L X := by
    rw [unitLeft, unitRight, ← hz, ← reassoc_of% (natural_left L (η_ X (Xᘁ : D.CrossingObject)) X),
      ← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      reassoc_of% (assoc_val L X (Xᘁ : D.CrossingObject) X),
      ← reassoc_of% (natural_right L X (ε_ X (Xᘁ : D.CrossingObject))),
      ← MonoidalCategory.whiskerLeft_comp_assoc, he, ← reassoc_of% hS]
    simp
  have hone : S ≫ unitRight L X = 𝟙 X.X := by
    have := one_unitLeft L X
    rw [key, reassoc_of% X.bimodule.one_actLeft] at this
    rwa [← cancel_epi (λ_ X.X).hom, Category.comp_id]
  exact ⟨S, hS, hone, by rw [key, hone, Category.comp_id]⟩

private theorem unitLeft_eq (X : D.CrossingObject) : unitLeft L X = X.bimodule.actLeft :=
  let ⟨_, _, _, h⟩ := exists_split hd X
  h

private theorem unitRight_eq_dual (X : D.CrossingObject) :
    unitRight L (Xᘁ : D.CrossingObject) = (Xᘁ : D.CrossingObject).bimodule.actRight := by
  obtain ⟨d, hr, he, hn⟩ := hd X
  obtain ⟨S, hS⟩ := X.exists_snake_dual
  let W : D.CrossingObject := Xᘁ
  have hz : (W ◁ η_ X W).1 ≫ (α_ W X W).inv.1 ≫ (ε_ X W ▷ W).1 ≫ (λ_ W).hom.1 =
      (ρ_ W).hom.1 := by
    simp only [← comp_val]
    rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  have key : unitRight L W =
      d.hom ▷ D.A ≫ dualActLeft X.bimodule.actLeft ≫ S ≫ D.A ◁ d.inv ≫ unitLeft L W := by
    rw [unitLeft, unitRight, ← hz, ← reassoc_of% (natural_right L W (η_ X W)),
      ← MonoidalCategory.whiskerLeft_comp_assoc, hn]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% (assoc_inv_val L W X W), ← reassoc_of% (natural_left L (ε_ X W) W),
      ← comp_whiskerRight_assoc, he, ← reassoc_of% hS]
    generalize tensorMap L (𝟙_ D.CrossingObject) W ≫ (λ_ W).hom.1 = t
    generalize D.unitComparison L = u
    calc
      _ = 𝟙 (W.X ⊗ D.A) ⊗≫ W.X ◁ X.cupLeft ⊗≫
          ((W.X ⊗ X.X) ◁ d.inv ≫ ((d.hom ▷ X.X ≫ X.capLeft) ≫ u) ▷ W.X) ≫ t := by monoidal
      _ = 𝟙 (W.X ⊗ D.A) ⊗≫ (W.X ◁ X.cupLeft ≫ d.hom ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
          X.capLeft ▷ (X.Xᘁ : C) ⊗≫ (u ▷ (X.Xᘁ : C) ≫ (𝟙_ D.CrossingObject).X ◁ d.inv) ≫ t := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange, ← whisker_exchange (f := u)]; monoidal
  rw [reassoc_of% hr] at key
  have hone : d.hom ≫ S ≫ D.A ◁ d.inv ≫ unitLeft L W = 𝟙 W.X := by
    have := one_unitRight L W
    rw [key, reassoc_of% W.bimodule.actRight_one] at this
    rwa [← cancel_epi (ρ_ W.X).hom, Category.comp_id]
  rw [key, hone, Category.comp_id]

variable [BraidedCategory D.CrossingObject]

private theorem unitRight_eq (X : D.CrossingObject) : unitRight L X = X.bimodule.actRight := by
  let W : D.CrossingObject := Xᘁ
  let e : X ≅ (Wᘁ : D.CrossingObject) :=
    rightDualIso (BraidedCategory.exactPairing_swap X W) inferInstance
  have h : unitRight L X ≫ e.hom.1 = X.bimodule.actRight ≫ e.hom.1 := by
    refine Eq.trans ?_ ((congrArg (e.hom.1 ▷ D.A ≫ ·) (unitRight_eq_dual hd W)).trans e.hom.2.2.1)
    rw [unitRight, unitRight]
    simp only [Category.assoc, ← comp_val]
    rw [← rightUnitor_naturality, comp_val, ← reassoc_of% (natural_left L e.hom (𝟙_ _))]
    rw [reassoc_of% (whisker_exchange e.hom.1 (D.unitComparison L))]
  have h' := congrArg (· ≫ e.inv.1) h
  simpa only [Category.assoc, ← comp_val, Iso.hom_inv_id, id_val, Category.comp_id] using h'

/-- If a lax monoidal structure on the forgetful functor carries evaluations and coevaluations to
caps and cups, it makes the product the tensor product over `A`. -/
theorem isTensorOver_of_duality (X Y : D.CrossingObject) :
    X.bimodule.IsTensorOver Y.bimodule (X ⊗ Y).bimodule (L.μ X Y) := by
  have hl (Z : D.CrossingObject) :
      D.unitComparison L ▷ Z.X ≫ tensorMap L (𝟙_ D.CrossingObject) Z ≫ (λ_ Z).hom.1 =
        Z.bimodule.actLeft := unitLeft_eq hd Z
  have hr (Z : D.CrossingObject) :
      Z.X ◁ D.unitComparison L ≫ tensorMap L Z (𝟙_ D.CrossingObject) ≫ (ρ_ Z).hom.1 =
        Z.bimodule.actRight := unitRight_eq hd Z
  have cond : X.bimodule.actRight ▷ Y.X ≫ tensorMap L X Y =
      ((α_ X.X D.A Y.X).hom ≫ X.X ◁ Y.bimodule.actLeft) ≫ tensorMap L X Y := by
    rw [← hr X, ← hl Y]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [natural_left, natural_right, ← triangle, comp_val, reassoc_of% (assoc_val L X _ Y)]
    generalize tensorMap L (𝟙_ D.CrossingObject) Y = t
    monoidal
  show X.bimodule.IsTensorOver Y.bimodule (X ⊗ Y).bimodule (tensorMap L X Y)
  refine ⟨cond, ?_, ?_, ?_⟩
  · obtain ⟨d, -, he, hn⟩ := hd X
    obtain ⟨S, hS, hS1, -⟩ := exists_split hd X
    let W : D.CrossingObject := Xᘁ
    let c : W ⊗ (X ⊗ Y) ⟶ Y := (α_ W X Y).inv ≫ ε_ X W ▷ Y ≫ (λ_ Y).hom
    let j : (X ⊗ Y).X ⟶ X.X ⊗ Y.X :=
      (λ_ _).inv ≫ (η[D.A] ≫ X.cupLeft ≫ X.X ◁ d.inv) ▷ (X ⊗ Y).X ≫ (α_ _ _ _).hom ≫
        X.X ◁ (tensorMap L W (X ⊗ Y) ≫ c.1)
    have hc : η_ X W ▷ (X ⊗ Y) ≫ (α_ X W (X ⊗ Y)).hom ≫ X ◁ c = (λ_ (X ⊗ Y)).hom :=
      coevaluation_whisker_evaluation X W Y
    have jm : j ≫ tensorMap L X Y = 𝟙 (X ⊗ Y).X := by
      simp only [j, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [natural_right, ← reassoc_of% (assoc_val L X W (X ⊗ Y)), ← comp_whiskerRight_assoc,
        Category.assoc, Category.assoc, ← hn, reassoc_of% (one_unitComparison L),
        comp_whiskerRight_assoc, reassoc_of% (natural_left L (η_ X W) (X ⊗ Y)), ← comp_val,
        ← comp_val, hc]
      rw [Iso.inv_comp_eq, Category.comp_id]
      exact (L.left_unitality (X ⊗ Y)).symm
    have hcap : W.X ◁ tensorMap L X Y ≫ tensorMap L W (X ⊗ Y) ≫ c.1 =
        (α_ W.X X.X Y.X).inv ≫ (d.hom ▷ X.X ≫ X.capLeft) ▷ Y.X ≫ Y.bimodule.actLeft := by
      simp only [c, comp_val]
      rw [reassoc_of% (assoc_inv_val L W X Y), ← reassoc_of% (natural_left L (ε_ X W) Y),
        ← comp_whiskerRight_assoc, he]
      conv_rhs => rw [← hl Y]
      simp
    have mj : tensorMap L X Y ≫ j =
        S ▷ Y.X ≫ (α_ X.X D.A Y.X).hom ≫ X.X ◁ Y.bimodule.actLeft := by
      calc
        _ = 𝟙 (X.X ⊗ Y.X) ⊗≫ (𝟙_ C ◁ tensorMap L X Y ≫
              (η[D.A] ≫ X.cupLeft ≫ X.X ◁ d.inv) ▷ (X ⊗ Y).X) ⊗≫
            X.X ◁ (tensorMap L W (X ⊗ Y) ≫ c.1) := by
          simp only [j]; monoidal
        _ = 𝟙 (X.X ⊗ Y.X) ⊗≫ (η[D.A] ≫ X.cupLeft ≫ X.X ◁ d.inv) ▷ (X.X ⊗ Y.X) ⊗≫
            X.X ◁ (W.X ◁ tensorMap L X Y ≫ tensorMap L W (X ⊗ Y) ≫ c.1) := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 (X.X ⊗ Y.X) ⊗≫ (η[D.A] ▷ X.X ≫ X.cupLeft ▷ X.X ≫ (α_ _ _ _).hom ≫
              X.X ◁ ((d.inv ≫ d.hom) ▷ X.X ≫ X.capLeft)) ▷ Y.X ⊗≫
            X.X ◁ Y.bimodule.actLeft := by
          rw [hcap]; monoidal
        _ = _ := by
          rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, hS,
            reassoc_of% X.bimodule.one_actLeft]
          monoidal
    rw [unitRight_eq hd X] at hS1
    refine ⟨Limits.Cofork.IsColimit.mk' _ fun s => ⟨j ≫ s.π, ?_, ?_⟩⟩
    · show tensorMap L X Y ≫ j ≫ s.π = s.π
      rw [reassoc_of% mj]
      have hs := s.condition
      simp only [Category.assoc] at hs
      rw [← hs, ← comp_whiskerRight_assoc, hS1, id_whiskerRight, Category.id_comp]
    · intro m hm
      show m = j ≫ s.π
      have hm' : tensorMap L X Y ≫ m = s.π := hm
      rw [← hm', reassoc_of% jm]
  · rw [← hl (X ⊗ Y), reassoc_of% (whisker_exchange (D.unitComparison L) (tensorMap L X Y)),
      ← hl X]
    simp only [comp_whiskerRight, Category.assoc]
    rw [natural_left, leftUnitor_whiskerRight, comp_val, reassoc_of% (assoc_val L _ X Y)]
    generalize tensorMap L X Y = t
    monoidal
  · rw [← hr (X ⊗ Y), ← reassoc_of% (whisker_exchange (tensorMap L X Y) (D.unitComparison L)),
      ← hr Y]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [natural_right, whiskerLeft_rightUnitor, comp_val, reassoc_of% (assoc_inv_val L X Y _)]
    monoidal

end SpecialOrbifoldDatum

end DefectTQFT
