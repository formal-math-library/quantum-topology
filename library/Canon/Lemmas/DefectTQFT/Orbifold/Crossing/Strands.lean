/-
Composites of crossings of objects over strands.
-/
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Crossings of two objects and over two strands

A crossing of an object `X` over a strand is a map `X ⊗ S ⟶ S' ⊗ X`.  Two objects cross one
strand one after the other, one object crosses two strands one after the other, and the two
compositions commute.

## Main definitions

* `DefectTQFT.crossPair`, `DefectTQFT.crossPairBar`: two objects cross one strand.
* `DefectTQFT.dblCross`: one object crosses two strands.

## Main results

* `DefectTQFT.dblCross_crossPair`: the interchange.
* `DefectTQFT.crossPair_braiding`, `DefectTQFT.crossPair_braiding_inv`: the hexagons.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y S S' S'' S₁ S₂ S₁' S₂' : C}

/-- The pair `X ⊗ Y` crosses a strand: first `Y`, then `X`. -/
def crossPair (a : X ⊗ S' ⟶ S'' ⊗ X) (b : Y ⊗ S ⟶ S' ⊗ Y) : (X ⊗ Y) ⊗ S ⟶ S'' ⊗ (X ⊗ Y) :=
  (α_ X Y S).hom ≫ X ◁ b ≫ (α_ X S' Y).inv ≫ a ▷ Y ≫ (α_ S'' X Y).hom

/-- The pair `X ⊗ Y` crosses a strand back: first `X`, then `Y`. -/
def crossPairBar (a : S ⊗ X ⟶ X ⊗ S') (b : S' ⊗ Y ⟶ Y ⊗ S'') : S ⊗ (X ⊗ Y) ⟶ (X ⊗ Y) ⊗ S'' :=
  (α_ S X Y).inv ≫ a ▷ Y ≫ (α_ X S' Y).hom ≫ X ◁ b ≫ (α_ X Y S'').inv

/-- An object crosses two strands one after the other. -/
def dblCross (a : X ⊗ S₁ ⟶ S₁' ⊗ X) (b : X ⊗ S₂ ⟶ S₂' ⊗ X) :
    X ⊗ (S₁ ⊗ S₂) ⟶ (S₁' ⊗ S₂') ⊗ X :=
  (α_ X S₁ S₂).inv ≫ a ▷ S₂ ≫ (α_ S₁' X S₂).hom ≫ S₁' ◁ b ≫ (α_ S₁' S₂' X).inv

section Pair

variable (a : X ⊗ S' ⟶ S'' ⊗ X) (b : Y ⊗ S ⟶ S' ⊗ Y)

/-- A map of the lower strand moves to the crossing of the second object. -/
theorem whiskerLeft_crossPair {R : C} (g : R ⟶ S) :
    (X ⊗ Y) ◁ g ≫ crossPair a b = crossPair a (Y ◁ g ≫ b) := by
  simp [crossPair]

/-- A map of the upper strand moves to the crossing of the first object. -/
theorem crossPair_whiskerRight {R : C} (g : S'' ⟶ R) :
    crossPair a b ≫ g ▷ (X ⊗ Y) = crossPair (a ≫ g ▷ X) b := by
  simp [crossPair]

/-- A map of the middle strand moves between the two crossings. -/
theorem crossPair_mid {R : C} (g : S' ⟶ R) (a' : X ⊗ R ⟶ S'' ⊗ X) :
    crossPair (X ◁ g ≫ a') b = crossPair a' (b ≫ g ▷ Y) := by
  simp [crossPair]

/-- A map of the first object below a crossing of the pair. -/
theorem whiskerRight_fst_crossPair {X' : C} (f : X' ⟶ X) :
    f ▷ Y ▷ S ≫ crossPair a b =
      (α_ X' Y S).hom ≫ X' ◁ b ≫ (α_ X' S' Y).inv ≫ (f ▷ S' ≫ a) ▷ Y ≫ (α_ S'' X Y).hom := by
  simp only [crossPair, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, comp_whiskerRight, Category.assoc]

/-- A map of the second object below a crossing of the pair. -/
theorem whiskerRight_snd_crossPair (g : Y ⟶ Y) :
    (X ◁ g) ▷ S ≫ crossPair a b = crossPair a (g ▷ S ≫ b) := by
  simp [crossPair]

/-- A map of the first object above a crossing of the pair. -/
theorem crossPair_whiskerLeft_fst (f : X ⟶ X) :
    crossPair a b ≫ S'' ◁ (f ▷ Y) = crossPair (a ≫ S'' ◁ f) b := by
  simp [crossPair]

/-- A map of the second object above a crossing of the pair. -/
theorem crossPair_whiskerLeft_snd (g : Y ⟶ Y) :
    crossPair a b ≫ S'' ◁ (X ◁ g) = crossPair a (b ≫ S' ◁ g) := by
  simp only [crossPair, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

end Pair

section Double

variable (a : X ⊗ S₁ ⟶ S₁' ⊗ X) (b : X ⊗ S₂ ⟶ S₂' ⊗ X)

/-- A map of the first lower strand. -/
theorem whiskerLeft_fst_dblCross {R : C} (g : R ⟶ S₁) :
    X ◁ (g ▷ S₂) ≫ dblCross a b = dblCross (X ◁ g ≫ a) b := by
  simp [dblCross]

/-- A map of the second lower strand. -/
theorem whiskerLeft_snd_dblCross {R : C} (g : R ⟶ S₂) :
    X ◁ (S₁ ◁ g) ≫ dblCross a b = dblCross a (X ◁ g ≫ b) := by
  simp only [dblCross, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

/-- A map of the first upper strand. -/
theorem dblCross_whiskerRight_fst {R : C} (g : S₁' ⟶ R) :
    dblCross a b ≫ (g ▷ S₂') ▷ X = dblCross (a ≫ g ▷ X) b := by
  simp only [dblCross, Category.assoc, comp_whiskerRight]
  rw [← associator_inv_naturality_left, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]

/-- A map of the object between the two crossings. -/
theorem dblCross_mid (f : X ⟶ X) :
    dblCross (a ≫ S₁' ◁ f) b = dblCross a (f ▷ S₂ ≫ b) := by
  simp [dblCross]

/-- A map of the object below both crossings. -/
theorem whiskerRight_dblCross (f : X ⟶ X) :
    f ▷ (S₁ ⊗ S₂) ≫ dblCross a b = dblCross (f ▷ S₁ ≫ a) b := by
  simp [dblCross]

/-- A map of the object above both crossings. -/
theorem dblCross_whiskerLeft (f : X ⟶ X) :
    dblCross a b ≫ (S₁' ⊗ S₂') ◁ f = dblCross a (b ≫ S₂' ◁ f) := by
  simp [dblCross]

/-- The second crossing of `dblCross` after a map of its strand, with the associator. -/
theorem dblCross_hom (g : S₂ ⟶ S₂) :
    dblCross a (X ◁ g ≫ b) ≫ (α_ S₁' S₂' X).hom =
      (α_ X S₁ S₂).inv ≫ (a ⊗ₘ g) ≫ (α_ S₁' X S₂).hom ≫ S₁' ◁ b := by
  simp only [dblCross, Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_right_assoc]

end Double

/-- Two objects crossing two strands may do so in either order. -/
theorem dblCross_crossPair {T₁ T₂ : C} (a₁ : X ⊗ T₁ ⟶ S₁' ⊗ X) (b₁ : Y ⊗ S₁ ⟶ T₁ ⊗ Y)
    (a₂ : X ⊗ T₂ ⟶ S₂' ⊗ X) (b₂ : Y ⊗ S₂ ⟶ T₂ ⊗ Y) :
    dblCross (crossPair a₁ b₁) (crossPair a₂ b₂) =
      crossPair (dblCross a₁ a₂) (dblCross b₁ b₂) := by
  unfold dblCross crossPair
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (b₁ ▷ S₂) ⊗≫ (a₁ ▷ (Y ⊗ S₂) ≫ (S₁' ⊗ X) ◁ b₂) ⊗≫ S₁' ◁ a₂ ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable [BraidedCategory C]

/-- A pair crosses under by crossing one after the other. -/
theorem crossPair_braiding (X Y S : C) :
    crossPair (β_ X S).hom (β_ Y S).hom = (β_ (X ⊗ Y) S).hom := by
  simp [crossPair, braiding_tensor_left_hom]

/-- A pair crosses over by crossing one after the other. -/
theorem crossPair_braiding_inv (X Y S : C) :
    crossPair (β_ S X).inv (β_ S Y).inv = (β_ S (X ⊗ Y)).inv := by
  simp [crossPair, braiding_tensor_right_inv]

end DefectTQFT
