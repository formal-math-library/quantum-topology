import Canon.Lemmas.CobordismLow.SlidAtoms

/-!
# States of powers which slide off a 1-morphism

Let powers slide off `ev` and let its left adjoint be a 1-morphism `c` followed by the power of
index minus one. A 1-morphism `c ≫ x` with a coordinate of `x` is then the left adjoint followed
by the next power, and its loop `c ≫ x ≫ ev` a circle. Such a state before a coordinate of a
further endomorphism gives the loop of the product.

## Main definitions

* `CobordismLow.SlidPowers.stateChart`, `stateOf`, `loopChartOf`: the coordinates.

## Main results

* `CobordismLow.SlidPowers.loopChartOf_eq`: a loop in coordinates through a factorisation.
* `CobordismLow.SlidPowers.join_stateOf`: the circle of a state and a further endomorphism.
* `CobordismLow.SlidPowers.join_adjoint`: the left adjoint closes the second factor.
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow.SlidPowers

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o} (S : SlidPowers ev)
  {L : o ⟶ P} (adj : L ⊣ ev) {c : o ⟶ P} (κ : L ≅ c ≫ S.pow (-1, 0))

/-- A power after `c` is the next power after the left adjoint. -/
abbrev stateChart {q q' : ℤ} (h : -1 + q' = q) : c ≫ S.pow (q, 0) ≅ L ≫ S.pow (q', 0) :=
  whiskerLeftIso c (S.add (show ((-1, 0) : ℤ × ℤ) + (q', 0) = (q, 0) by simp [h])).symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso κ.symm _

/-- A state in coordinates. -/
abbrev stateOf {X : o ⟶ P} {x : P ⟶ P} (κ₀ : X ≅ c ≫ x) {q q' : ℤ} (f : x ≅ S.pow (q, 0))
    (h : -1 + q' = q) : X ≅ L ≫ S.pow (q', 0) :=
  κ₀ ≪≫ whiskerLeftIso c f ≪≫ S.stateChart κ h

/-- A loop in coordinates. -/
abbrev loopChartOf {x : P ⟶ P} {q q' : ℤ} (f : x ≅ S.pow (q, 0)) (h : -1 + q' = q) :
    c ≫ x ≫ ev ≅ S.circle adj q' :=
  whiskerLeftIso c (whiskerRightIso f ev) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S.stateChart κ h) ev

/-- Multiplication passes the change to the left adjoint. -/
theorem stateChart_add {q q' d s s' : ℤ} (h : -1 + q' = q) (hs : -1 + s' = s)
    (ha : ((q, 0) : ℤ × ℤ) + (d, 0) = (s, 0)) (ha' : ((q', 0) : ℤ × ℤ) + (d, 0) = (s', 0)) :
    (S.stateChart κ h).hom ▷ S.pow (d, 0) ⊗≫ L ◁ (S.add ha').hom =
      𝟙 _ ⊗≫ c ◁ (S.add ha).hom ≫ (S.stateChart κ hs).hom := by
  have e₁ : ((-1, 0) : ℤ × ℤ) + (q', 0) = (q, 0) := by simp [h]
  have e₂ : ((-1, 0) : ℤ × ℤ) + (s', 0) = (s, 0) := by simp [hs]
  have key : (S.add e₁).inv ▷ S.pow (d, 0) ≫ (α_ _ _ _).hom ≫
      S.pow (-1, 0) ◁ (S.add ha').hom = (S.add ha).hom ≫ (S.add e₂).inv := by
    rw [← cancel_mono (S.add e₂).hom]
    simp only [Category.assoc]
    rw [← S.add_assoc e₁ ha ha' e₂, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ c ◁ (S.add e₁).inv ▷ S.pow (d, 0) ⊗≫
        (κ.inv ▷ (S.pow (q', 0) ≫ S.pow (d, 0)) ≫ L ◁ (S.add ha').hom) := by
          dsimp [stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ c ◁ ((S.add e₁).inv ▷ S.pow (d, 0) ≫ (α_ _ _ _).hom ≫
          S.pow (-1, 0) ◁ (S.add ha').hom) ⊗≫ κ.inv ▷ S.pow (s', 0) := by
          rw [← whisker_exchange]
          bicategory
    _ = _ := by
          rw [key]
          dsimp [stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory

/-- The circle of a state and a further endomorphism is the loop of the product. -/
theorem join_stateOf {X : o ⟶ P} {x y z : P ⟶ P} (κ₀ : X ≅ c ≫ x) (m : x ≫ y ≅ z)
    {q q' d s s' : ℤ} (f : x ≅ S.pow (q, 0)) (g : y ≅ S.pow (d, 0)) (k : z ≅ S.pow (s, 0))
    (h : -1 + q' = q) (hs : -1 + s' = s) (ha : ((q, 0) : ℤ × ℤ) + (d, 0) = (s, 0))
    (hd : q' + d = s')
    (hm : m.hom ≫ k.hom = f.hom ▷ y ≫ S.pow (q, 0) ◁ g.hom ≫ (S.add ha).hom) :
    (S.join adj (S.stateOf κ κ₀ f h) (whiskerRightIso g ev) hd).hom =
      (whiskerRightIso κ₀ (y ≫ ev) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso c ((α_ _ _ _).symm ≪≫ whiskerRightIso m ev) ≪≫
          S.loopChartOf adj κ k hs).hom := by
  have ha' : ((q', 0) : ℤ × ℤ) + (d, 0) = (s', 0) := by simp [hd]
  calc _ = 𝟙 _ ⊗≫ κ₀.hom ▷ (y ≫ ev) ⊗≫ c ◁ f.hom ▷ y ▷ ev ⊗≫
        ((S.stateChart κ h).hom ▷ y ≫ (L ≫ S.pow (q', 0)) ◁ g.hom) ▷ ev ⊗≫
        L ◁ (S.add ha').hom ▷ ev ⊗≫ 𝟙 _ := by
          dsimp [join, stateOf, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ κ₀.hom ▷ (y ≫ ev) ⊗≫ c ◁ (f.hom ▷ y ⊗≫ S.pow (q, 0) ◁ g.hom) ▷ ev ⊗≫
        ((S.stateChart κ h).hom ▷ S.pow (d, 0) ⊗≫ L ◁ (S.add ha').hom) ▷ ev ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          dsimp [stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ κ₀.hom ▷ (y ≫ ev) ⊗≫
        c ◁ (f.hom ▷ y ≫ S.pow (q, 0) ◁ g.hom ≫ (S.add ha).hom) ▷ ev ⊗≫
          (S.stateChart κ hs).hom ▷ ev ⊗≫ 𝟙 _ := by
          rw [S.stateChart_add κ h hs ha ha']
          dsimp [stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = _ := by
          rw [← hm]
          dsimp [loopChartOf, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory

/-- A loop in coordinates through a factorisation of the change to the left adjoint. -/
theorem loopChartOf_eq {T H x y : P ⟶ P} (κ₁ : L ≅ c ≫ T) (t : T ≅ S.pow (-1, 0)) {q q' : ℤ}
    (f : x ≅ S.pow (q, 0)) (h : -1 + q' = q) (A : x ⟶ y) (C : y ⟶ T ≫ H)
    (Z : H ⟶ S.pow (q', 0))
    (key : A ≫ C ≫ T ◁ Z = f.hom ≫ (S.add (show ((-1, 0) : ℤ × ℤ) + (q', 0) = (q, 0) by
      simp [h])).inv ≫ t.inv ▷ S.pow (q', 0)) :
    (S.loopChartOf adj (κ₁ ≪≫ whiskerLeftIso c t) f h).hom =
      c ◁ (A ▷ ev) ≫ (α_ _ _ _).inv ≫ (c ◁ C ≫ (α_ _ _ _).inv ≫ κ₁.inv ▷ H) ▷ ev ≫
        (L ◁ Z) ▷ ev := by
  calc _ = 𝟙 _ ⊗≫ (c ◁ (f.hom ≫ (S.add (show ((-1, 0) : ℤ × ℤ) + (q', 0) = (q, 0) by
        simp [h])).inv ≫ t.inv ▷ S.pow (q', 0)) ⊗≫ κ₁.inv ▷ S.pow (q', 0)) ▷ ev ⊗≫ 𝟙 _ := by
          dsimp [loopChartOf, stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom,
            Iso.trans_inv]
          bicategory
    _ = 𝟙 _ ⊗≫ (c ◁ A ⊗≫ c ◁ C ⊗≫
        ((c ≫ T) ◁ Z ≫ κ₁.inv ▷ S.pow (q', 0))) ▷ ev ⊗≫ 𝟙 _ := by
          rw [← key]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A state closed is the loop of its endomorphism. -/
theorem closeLeft_stateOf {X : o ⟶ P} {x : P ⟶ P} (κ₀ : X ≅ c ≫ x) {q q' : ℤ}
    (f : x ≅ S.pow (q, 0)) (h : -1 + q' = q) :
    (S.closeLeft adj (S.stateOf κ κ₀ f h)).hom =
      (whiskerRightIso κ₀ ev ≪≫ α_ _ _ _ ≪≫ S.loopChartOf adj κ f h).hom := by
  dsimp [closeLeft, stateOf, loopChartOf, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
  bicategory

/-- The left adjoint as the state of minus one closes a further coordinate. -/
theorem join_adjoint {X : o ⟶ P} {x y : P ⟶ P} {d : ℤ} (κ₀ : X ≅ c ≫ x)
    (f : x ≅ S.pow (-1, 0)) (g : y ≅ S.pow (d, 0)) (i : X ≅ L)
    (hi : i.hom ≫ κ.hom = κ₀.hom ≫ c ◁ f.hom) :
    (S.join adj (S.stateOf κ κ₀ f (show (-1 : ℤ) + 0 = -1 from rfl)) (whiskerRightIso g ev)
        (_root_.zero_add d)).hom =
      i.hom ▷ (y ≫ ev) ≫ (S.closeRight adj (whiskerRightIso g ev)).hom := by
  have e₀ : ((-1, 0) : ℤ × ℤ) + (0, 0) = (-1, 0) := by simp
  have hd : (0 : ℤ × ℤ) + (d, 0) = (d, 0) := _root_.zero_add _
  have h₀ : (S.add e₀).inv = (ρ_ _).inv ≫ S.pow (-1, 0) ◁ S.zero.inv := by
    rw [← cancel_mono (S.add e₀).hom, Iso.inv_hom_id,
      show (S.add e₀).hom = _ from S.add_zero ((-1, 0) : ℤ × ℤ)]
    simp
  have hstate : (S.stateOf κ κ₀ f (show (-1 : ℤ) + 0 = -1 from rfl)).hom =
      i.hom ≫ (ρ_ L).inv ≫ L ◁ S.zero.inv := by
    calc _ = (κ₀.hom ≫ c ◁ f.hom) ⊗≫ (c ◁ ((ρ_ _).inv ≫ S.pow (-1, 0) ◁ S.zero.inv)) ⊗≫
          κ.inv ▷ S.pow 0 := by
            rw [← h₀]
            dsimp [stateOf, stateChart, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
            bicategory
      _ = i.hom ⊗≫ κ.hom ⊗≫ ((c ≫ S.pow (-1, 0)) ◁ S.zero.inv ≫ κ.inv ▷ S.pow 0) := by
            rw [← hi]; bicategory
      _ = i.hom ⊗≫ (κ.hom ≫ κ.inv) ⊗≫ L ◁ S.zero.inv := by rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc _ = 𝟙 _ ⊗≫ (S.stateOf κ κ₀ f (show (-1 : ℤ) + 0 = -1 from rfl)).hom ▷ y ▷ ev ⊗≫
        L ◁ (S.pow 0 ◁ g.hom ≫ (S.add hd).hom) ▷ ev ⊗≫ 𝟙 _ := by
          dsimp [join, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory
    _ = 𝟙 _ ⊗≫ i.hom ▷ y ▷ ev ⊗≫ L ◁ (S.zero.inv ▷ y ≫ S.pow 0 ◁ g.hom) ▷ ev ⊗≫
        L ◁ (S.add hd).hom ▷ ev ⊗≫ 𝟙 _ := by rw [hstate]; bicategory
    _ = 𝟙 _ ⊗≫ i.hom ▷ y ▷ ev ⊗≫ L ◁ g.hom ▷ ev ⊗≫
        L ◁ (S.zero.inv ▷ S.pow (d, 0) ≫ (S.add hd).hom) ▷ ev ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
    _ = _ := by
          rw [show (S.add hd).hom = _ from S.zero_add _, inv_hom_whiskerRight_assoc]
          dsimp [closeRight, whiskerRightIso, whiskerLeftIso, Iso.trans_hom]
          bicategory

end CobordismLow.SlidPowers
