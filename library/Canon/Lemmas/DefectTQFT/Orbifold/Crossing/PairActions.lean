/-
Balance and linearity of the crossing of a pair.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Actions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# Crossings of pairs as maps of multimodules

When two crossings are balanced and linear, so is the crossing of the pair, and it absorbs the
contraction between the two objects on either side.

## Main results

* `DefectTQFT.crossPair_left`, `crossPair_right`, `crossPair_right_other`.
* `DefectTQFT.contraction_crossPair`, `crossPair_contraction`, `contraction_whiskerRight_crossPair`,
  `crossPair_whiskerLeft_contraction`.
* The same for `DefectTQFT.crossPairBar`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X Y S S' S'' : C}

section Linearity

variable {a : X ⊗ S' ⟶ S'' ⊗ X} {b : Y ⊗ S ⟶ S' ⊗ Y}

/-- The crossing of a pair is left linear. -/
theorem crossPair_left {lX : A ⊗ X ⟶ X} {lS : A ⊗ S'' ⟶ S''}
    (ha : actFirstLeft lX S' ≫ a = A ◁ a ≫ actFirstLeft lS X) :
    actFirstLeft (actFirstLeft lX Y) S ≫ crossPair a b =
      A ◁ crossPair a b ≫ actFirstLeft lS (X ⊗ Y) := by
  simp only [actFirstLeft, Category.assoc] at ha
  simp only [actFirstLeft, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ (lX ▷ (Y ⊗ S) ≫ X ◁ b) ⊗≫ a ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ b ⊗≫ ((α_ A X S').inv ≫ lX ▷ S' ≫ a) ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ha]; monoidal

/-- The crossing of a pair is right linear for its sheet. -/
theorem crossPair_right {rS : S ⊗ A ⟶ S} {rY : Y ⊗ A ⟶ Y}
    (hb : actSecondRight rS Y ≫ b = b ▷ A ≫ actSecondRight rY S') :
    actSecondRight rS (X ⊗ Y) ≫ crossPair a b =
      crossPair a b ▷ A ≫ actSecondRight (actSecondRight rY X) S'' := by
  simp only [actSecondRight, Category.assoc] at hb
  simp only [actSecondRight, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((α_ Y S A).hom ≫ Y ◁ rS ≫ b) ⊗≫ a ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ b ▷ A ⊗≫ ((X ⊗ S') ◁ rY ≫ a ▷ Y) ⊗≫ 𝟙 _ := by rw [hb]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The crossing of a pair lets the other sheet pass. -/
theorem crossPair_right_other [BraidedCategory C] {ov : Bool} {rS : S ⊗ A ⟶ S}
    {rS' : S' ⊗ A ⟶ S'} {rS'' : S'' ⊗ A ⟶ S''}
    (ha : actSecondRight rS' X ≫ a = a ▷ A ≫ actFirstRight ov rS'' X)
    (hb : actSecondRight rS Y ≫ b = b ▷ A ≫ actFirstRight ov rS' Y) :
    actSecondRight rS (X ⊗ Y) ≫ crossPair a b =
      crossPair a b ▷ A ≫ actFirstRight ov rS'' (X ⊗ Y) := by
  have hex : (crossLeftwards ov A (X ⊗ Y)).hom = (α_ X Y A).hom ≫
      X ◁ (crossLeftwards ov A Y).hom ≫ (α_ X A Y).inv ≫ (crossLeftwards ov A X).hom ▷ Y ≫
        (α_ A X Y).hom := by
    cases ov <;> simp [crossLeftwards, braiding_tensor_left_hom, braiding_tensor_right_inv]
  simp only [actSecondRight, actFirstRight, Category.assoc] at ha hb
  simp only [actSecondRight, actFirstRight, crossPair]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((α_ Y S A).hom ≫ Y ◁ rS ≫ b) ⊗≫ a ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ b ▷ A ⊗≫ (X ⊗ S') ◁ (crossLeftwards ov A Y).hom ⊗≫
          ((α_ X S' A).hom ≫ X ◁ rS' ≫ a) ▷ Y ⊗≫ 𝟙 _ := by rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ b ▷ A ⊗≫ ((X ⊗ S') ◁ (crossLeftwards ov A Y).hom ≫ a ▷ (A ⊗ Y)) ⊗≫
          S'' ◁ (crossLeftwards ov A X).hom ▷ Y ⊗≫ rS'' ▷ (X ⊗ Y) := by rw [ha]; monoidal
    _ = _ := by rw [whisker_exchange, hex]; monoidal

end Linearity

section Balance

variable [FrobeniusObj A] {a : X ⊗ S' ⟶ S'' ⊗ X} {b : Y ⊗ S ⟶ S' ⊗ Y}

/-- The contraction towards the second lower factor. -/
theorem contraction_crossPair {rY : Y ⊗ A ⟶ Y} {lS : A ⊗ S ⟶ S}
    (hb : contraction rY lS ≫ b = b) :
    contraction (actSecondRight rY X) lS ≫ crossPair a b = crossPair a b := by
  have e : contraction (actSecondRight rY X) lS =
      (α_ X Y S).hom ≫ X ◁ contraction rY lS ≫ (α_ X Y S).inv := by
    simp only [contraction_eq, actSecondRight]; monoidal
  rw [e, crossPair]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc X, hb]

/-- The contraction towards the upper strand. -/
theorem crossPair_contraction {rS : S'' ⊗ A ⟶ S''} {lX : A ⊗ X ⟶ X}
    (ha : a ≫ contraction rS lX = a) :
    crossPair a b ≫ contraction rS (actFirstLeft lX Y) = crossPair a b := by
  have e : contraction rS (actFirstLeft lX Y) =
      (α_ S'' X Y).inv ≫ contraction rS lX ▷ Y ≫ (α_ S'' X Y).hom := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  rw [e, crossPair]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc a, ha]

/-- The contraction between the two objects below a crossing. -/
theorem contraction_whiskerRight_crossPair {rX : X ⊗ A ⟶ X} {lY : A ⊗ Y ⟶ Y}
    {lS' : A ⊗ S' ⟶ S'} (ha : contraction rX lS' ≫ a = a)
    (hb : actFirstLeft lY S ≫ b = A ◁ b ≫ actFirstLeft lS' Y) :
    contraction rX lY ▷ S ≫ crossPair a b = crossPair a b := by
  have e₁ : contraction rX lY ▷ S ≫ (α_ X Y S).hom =
      (α_ X Y S).hom ≫ contraction rX (actFirstLeft lY S) := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  have e₂ : contraction rX (actFirstLeft lY S) ≫ X ◁ b =
      X ◁ b ≫ contraction rX (actFirstLeft lS' Y) := by
    simpa using (contraction_natural (f := 𝟙 X) (r := rX) (r' := rX) (by simp) hb.symm).symm
  have e₃ : contraction rX (actFirstLeft lS' Y) ≫ (α_ X S' Y).inv =
      (α_ X S' Y).inv ≫ contraction rX lS' ▷ Y := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  rw [crossPair, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ← comp_whiskerRight_assoc, ha]

/-- The contraction between the two objects above a crossing. -/
theorem crossPair_whiskerLeft_contraction {rX : X ⊗ A ⟶ X} {lY : A ⊗ Y ⟶ Y}
    {rS' : S' ⊗ A ⟶ S'} (ha : actSecondRight rS' X ≫ a = a ▷ A ≫ actSecondRight rX S'')
    (hb : b ≫ contraction rS' lY = b) :
    crossPair a b ≫ S'' ◁ contraction rX lY = crossPair a b := by
  have e₁ : (α_ S'' X Y).hom ≫ S'' ◁ contraction rX lY =
      contraction (actSecondRight rX S'') lY ≫ (α_ S'' X Y).hom := by
    simp only [contraction_eq, actSecondRight]; monoidal
  have e₂ : a ▷ Y ≫ contraction (actSecondRight rX S'') lY =
      contraction (actSecondRight rS' X) lY ≫ a ▷ Y := by
    simpa using contraction_natural (g := 𝟙 Y) (l' := lY) ha.symm (by simp)
  have e₃ : (α_ X S' Y).inv ≫ contraction (actSecondRight rS' X) lY =
      X ◁ contraction rS' lY ≫ (α_ X S' Y).inv := by
    simp only [contraction_eq, actSecondRight]; monoidal
  simp only [crossPair, Category.assoc]
  rw [e₁, reassoc_of% e₂, reassoc_of% e₃, ← whiskerLeft_comp_assoc X, hb]

end Balance

section BarLinearity

variable {a : S ⊗ X ⟶ X ⊗ S'} {b : S' ⊗ Y ⟶ Y ⊗ S''}

/-- The crossing back of a pair is left linear. -/
theorem crossPairBar_left {lX : A ⊗ X ⟶ X} {lS : A ⊗ S ⟶ S}
    (ha : actFirstLeft lS X ≫ a = A ◁ a ≫ actFirstLeft lX S') :
    actFirstLeft lS (X ⊗ Y) ≫ crossPairBar a b =
      A ◁ crossPairBar a b ≫ actFirstLeft (actFirstLeft lX Y) S'' := by
  simp only [actFirstLeft, Category.assoc] at ha
  simp only [actFirstLeft, crossPairBar]
  calc
    _ = 𝟙 _ ⊗≫ ((α_ A S X).inv ≫ lS ▷ X ≫ a) ▷ Y ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ a ▷ Y ⊗≫ (lX ▷ (S' ⊗ Y) ≫ X ◁ b) ⊗≫ 𝟙 _ := by rw [ha]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The crossing back of a pair is right linear for its sheet. -/
theorem crossPairBar_right {rY : Y ⊗ A ⟶ Y} {rS : S'' ⊗ A ⟶ S''}
    (hb : actSecondRight rY S' ≫ b = b ▷ A ≫ actSecondRight rS Y) :
    actSecondRight (actSecondRight rY X) S ≫ crossPairBar a b =
      crossPairBar a b ▷ A ≫ actSecondRight rS (X ⊗ Y) := by
  simp only [actSecondRight, Category.assoc] at hb
  simp only [actSecondRight, crossPairBar]
  calc
    _ = 𝟙 _ ⊗≫ ((S ⊗ X) ◁ rY ≫ a ▷ Y) ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (Y ⊗ A) ⊗≫ X ◁ ((α_ S' Y A).hom ≫ S' ◁ rY ≫ b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hb]; monoidal

/-- The crossing back of a pair lets the other sheet pass. -/
theorem crossPairBar_right_other [BraidedCategory C] {ov : Bool} {rS : S ⊗ A ⟶ S}
    {rS' : S' ⊗ A ⟶ S'} {rS'' : S'' ⊗ A ⟶ S''}
    (ha : actFirstRight ov rS X ≫ a = a ▷ A ≫ actSecondRight rS' X)
    (hb : actFirstRight ov rS' Y ≫ b = b ▷ A ≫ actSecondRight rS'' Y) :
    actFirstRight ov rS (X ⊗ Y) ≫ crossPairBar a b =
      crossPairBar a b ▷ A ≫ actSecondRight rS'' (X ⊗ Y) := by
  have hex : (crossLeftwards ov A (X ⊗ Y)).hom = (α_ X Y A).hom ≫
      X ◁ (crossLeftwards ov A Y).hom ≫ (α_ X A Y).inv ≫ (crossLeftwards ov A X).hom ▷ Y ≫
        (α_ A X Y).hom := by
    cases ov <;> simp [crossLeftwards, braiding_tensor_left_hom, braiding_tensor_right_inv]
  simp only [actSecondRight, actFirstRight, Category.assoc] at ha hb
  simp only [actSecondRight, actFirstRight, crossPairBar, hex]
  calc
    _ = 𝟙 _ ⊗≫ (S ⊗ X) ◁ (crossLeftwards ov A Y).hom ⊗≫
          ((α_ S X A).hom ≫ S ◁ (crossLeftwards ov A X).hom ≫ (α_ S A X).inv ≫ rS ▷ X ≫ a) ▷ Y
            ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((S ⊗ X) ◁ (crossLeftwards ov A Y).hom ≫ a ▷ (A ⊗ Y)) ⊗≫
          X ◁ rS' ▷ Y ⊗≫ X ◁ b ⊗≫ 𝟙 _ := by rw [ha]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (Y ⊗ A) ⊗≫
          X ◁ ((α_ S' Y A).hom ≫ S' ◁ (crossLeftwards ov A Y).hom ≫ (α_ S' A Y).inv ≫
            rS' ▷ Y ≫ b) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hb]; monoidal

end BarLinearity

section BarBalance

variable [FrobeniusObj A] {a : S ⊗ X ⟶ X ⊗ S'} {b : S' ⊗ Y ⟶ Y ⊗ S''}

/-- The contraction towards the lower strand. -/
theorem contraction_crossPairBar {rS : S ⊗ A ⟶ S} {lX : A ⊗ X ⟶ X}
    (ha : contraction rS lX ≫ a = a) :
    contraction rS (actFirstLeft lX Y) ≫ crossPairBar a b = crossPairBar a b := by
  have e : contraction rS (actFirstLeft lX Y) =
      (α_ S X Y).inv ≫ contraction rS lX ▷ Y ≫ (α_ S X Y).hom := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  rw [e, crossPairBar]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ha]

/-- The contraction towards the upper strand. -/
theorem crossPairBar_contraction {rY : Y ⊗ A ⟶ Y} {lS : A ⊗ S'' ⟶ S''}
    (hb : b ≫ contraction rY lS = b) :
    crossPairBar a b ≫ contraction (actSecondRight rY X) lS = crossPairBar a b := by
  have e : contraction (actSecondRight rY X) lS =
      (α_ X Y S'').hom ≫ X ◁ contraction rY lS ≫ (α_ X Y S'').inv := by
    simp only [contraction_eq, actSecondRight]; monoidal
  rw [e, crossPairBar]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc X b, hb]

/-- The contraction between the two objects below a crossing back. -/
theorem contraction_whiskerLeft_crossPairBar {rX : X ⊗ A ⟶ X} {lY : A ⊗ Y ⟶ Y}
    {rS' : S' ⊗ A ⟶ S'} (ha : actSecondRight rX S ≫ a = a ▷ A ≫ actSecondRight rS' X)
    (hb : contraction rS' lY ≫ b = b) :
    S ◁ contraction rX lY ≫ crossPairBar a b = crossPairBar a b := by
  have e₁ : S ◁ contraction rX lY ≫ (α_ S X Y).inv =
      (α_ S X Y).inv ≫ contraction (actSecondRight rX S) lY := by
    simp only [contraction_eq, actSecondRight]; monoidal
  have e₂ : contraction (actSecondRight rX S) lY ≫ a ▷ Y =
      a ▷ Y ≫ contraction (actSecondRight rS' X) lY := by
    simpa using (contraction_natural (g := 𝟙 Y) (l' := lY) ha.symm (by simp)).symm
  have e₃ : contraction (actSecondRight rS' X) lY ≫ (α_ X S' Y).hom =
      (α_ X S' Y).hom ≫ X ◁ contraction rS' lY := by
    simp only [contraction_eq, actSecondRight]; monoidal
  rw [crossPairBar, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ← whiskerLeft_comp_assoc X, hb]

/-- The contraction between the two objects above a crossing back. -/
theorem crossPairBar_contraction_whiskerRight {rX : X ⊗ A ⟶ X} {lY : A ⊗ Y ⟶ Y}
    {lS' : A ⊗ S' ⟶ S'} (ha : a ≫ contraction rX lS' = a)
    (hb : actFirstLeft lS' Y ≫ b = A ◁ b ≫ actFirstLeft lY S'') :
    crossPairBar a b ≫ contraction rX lY ▷ S'' = crossPairBar a b := by
  have e₁ : (α_ X Y S'').inv ≫ contraction rX lY ▷ S'' =
      contraction rX (actFirstLeft lY S'') ≫ (α_ X Y S'').inv := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  have e₂ : X ◁ b ≫ contraction rX (actFirstLeft lY S'') =
      contraction rX (actFirstLeft lS' Y) ≫ X ◁ b := by
    simpa using contraction_natural (f := 𝟙 X) (r := rX) (r' := rX) (by simp) hb.symm
  have e₃ : (α_ X S' Y).hom ≫ contraction rX (actFirstLeft lS' Y) =
      contraction rX lS' ▷ Y ≫ (α_ X S' Y).hom := by
    simp only [contraction_eq, actFirstLeft]; monoidal
  simp only [crossPairBar, Category.assoc]
  rw [e₁, reassoc_of% e₂, reassoc_of% e₃, ← comp_whiskerRight_assoc a, ha]

end BarBalance

end DefectTQFT
