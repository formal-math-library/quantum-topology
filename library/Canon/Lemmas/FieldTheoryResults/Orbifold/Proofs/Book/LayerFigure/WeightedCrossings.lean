/-
Weights of the line and of the crossed objects at crossings side by side.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairMaps
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleBimodule

/-!
# Weighted crossings side by side

A crossing of two objects is the one after the other.  A weight of the line between the two may be
read at either of them, and weights at the ends of the line and conjugations of the objects are
those of the pair.

## Main results

* `FieldTheoryResults.Orbifold.crossPair_ends`, `crossPair_link`: the weights of the line.
* `FieldTheoryResults.Orbifold.crossPair_weighted`: weights that cancel between the two.
* `FieldTheoryResults.Orbifold.crossPair_conj`: conjugations of the two objects.
* `FieldTheoryResults.Orbifold.crossPair_pass_right`, `crossPair_pass_left`: weights past an object that
  weights of the line pass.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T A B : C}

/-- Weights at the two ends of the line are those of the pair. -/
theorem crossPair_ends (a : A ⊗ T ⟶ T ⊗ A) (b : B ⊗ T ⟶ T ⊗ B) (x z : T ⟶ T) :
    crossPair (a ≫ z ▷ A) (B ◁ x ≫ b) = (A ⊗ B) ◁ x ≫ crossPair a b ≫ z ▷ (A ⊗ B) := by
  simp [crossPair]

/-- A weight between the two objects is read at either. -/
theorem crossPair_link (a : A ⊗ T ⟶ T ⊗ A) (b : B ⊗ T ⟶ T ⊗ B) (y : T ⟶ T) :
    crossPair (A ◁ y ≫ a) b = crossPair a (b ≫ y ▷ B) := by
  simp [crossPair]

/-- Weights of two crossings that cancel between them. -/
theorem crossPair_weighted {w y : T ⟶ T} (h : w ≫ y = 𝟙 T) (a : A ⊗ T ⟶ T ⊗ A)
    (b : B ⊗ T ⟶ T ⊗ B) (x z : T ⟶ T) :
    crossPair (A ◁ y ≫ a ≫ z ▷ A) (B ◁ x ≫ b ≫ w ▷ B) =
      (A ⊗ B) ◁ x ≫ crossPair a b ≫ z ▷ (A ⊗ B) := by
  rw [crossPair_link, Category.assoc, Category.assoc, ← comp_whiskerRight, h, id_whiskerRight,
    Category.comp_id, crossPair_ends]

/-- Conjugations of the two objects are that of the pair. -/
theorem crossPair_conj (f : A ≅ A) (g : B ≅ B) (a : A ⊗ T ⟶ T ⊗ A) (b : B ⊗ T ⟶ T ⊗ B) :
    crossPair (f.hom ▷ T ≫ a ≫ T ◁ f.inv) (g.hom ▷ T ≫ b ≫ T ◁ g.inv) =
      (f.hom ⊗ₘ g.hom) ▷ T ≫ crossPair a b ≫ T ◁ (f.inv ⊗ₘ g.inv) := by
  have h := crossPair_natural (f := f.hom) (g := g.hom) (a := f.hom ▷ T ≫ a ≫ T ◁ f.inv) (a' := a)
    (b := g.hom ▷ T ≫ b ≫ T ◁ g.inv) (b' := b) (by simp [← MonoidalCategory.whiskerLeft_comp])
    (by simp [← MonoidalCategory.whiskerLeft_comp])
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.tensorHom_comp_tensorHom]
  simp

/-- Weights at the two ends of the line back are those of the pair. -/
theorem crossPairBar_ends (a : T ⊗ A ⟶ A ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) (x z : T ⟶ T) :
    crossPairBar (x ▷ A ≫ a) (b ≫ B ◁ z) = x ▷ (A ⊗ B) ≫ crossPairBar a b ≫ (A ⊗ B) ◁ z := by
  simp [crossPairBar]

/-- A weight between the two objects on the way back is read at either. -/
theorem crossPairBar_link (a : T ⊗ A ⟶ A ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) (w : T ⟶ T) :
    crossPairBar (a ≫ A ◁ w) b = crossPairBar a (w ▷ B ≫ b) := by
  simp [crossPairBar]

/-- Weights of two crossings back that cancel between them. -/
theorem crossPairBar_weighted {w y : T ⟶ T} (h : w ≫ y = 𝟙 T) (a : T ⊗ A ⟶ A ⊗ T)
    (b : T ⊗ B ⟶ B ⊗ T) (x z : T ⟶ T) :
    crossPairBar (x ▷ A ≫ a ≫ A ◁ w) (y ▷ B ≫ b ≫ B ◁ z) =
      x ▷ (A ⊗ B) ≫ crossPairBar a b ≫ (A ⊗ B) ◁ z := by
  rw [← Category.assoc (x ▷ A), crossPairBar_link, ← comp_whiskerRight_assoc, h, id_whiskerRight,
    Category.id_comp, crossPairBar_ends]

/-- Conjugations of the two objects on the way back are that of the pair. -/
theorem crossPairBar_conj (f : A ≅ A) (g : B ≅ B) (a : T ⊗ A ⟶ A ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) :
    crossPairBar (T ◁ f.hom ≫ a ≫ f.inv ▷ T) (T ◁ g.hom ≫ b ≫ g.inv ▷ T) =
      T ◁ (f.hom ⊗ₘ g.hom) ≫ crossPairBar a b ≫ (f.inv ⊗ₘ g.inv) ▷ T := by
  have h := crossPairBar_natural (f := f.hom) (g := g.hom) (a := T ◁ f.hom ≫ a ≫ f.inv ▷ T)
    (a' := a) (b := T ◁ g.hom ≫ b ≫ g.inv ▷ T) (b' := b) (by simp [← comp_whiskerRight])
    (by simp [← comp_whiskerRight])
  rw [reassoc_of% h, ← comp_whiskerRight, MonoidalCategory.tensorHom_comp_tensorHom]
  simp

/-- A weight passes the pair when it passes both objects. -/
theorem crossPair_pass {a : A ⊗ T ⟶ T ⊗ A} {b : B ⊗ T ⟶ T ⊗ B} {y : T ⟶ T}
    (ha : A ◁ y ≫ a = a ≫ y ▷ A) (hb : B ◁ y ≫ b = b ≫ y ▷ B) :
    (A ⊗ B) ◁ y ≫ crossPair a b = crossPair a b ≫ y ▷ (A ⊗ B) := by
  have e := crossPair_link a b y
  rw [ha, ← hb] at e
  have l := crossPair_ends a b y (𝟙 T)
  have r := crossPair_ends a b (𝟙 T) y
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Category.id_comp] at l r
  rw [← l, ← r, e]

/-- Weights at a crossing on the left of an object that they pass. -/
theorem crossPair_pass_right {b : B ⊗ T ⟶ T ⊗ B} {x : T ⟶ T} (hb : B ◁ x ≫ b = b ≫ x ▷ B)
    (a : A ⊗ T ⟶ T ⊗ A) (z : T ⟶ T) :
    crossPair (A ◁ x ≫ a ≫ z ▷ A) b = (A ⊗ B) ◁ x ≫ crossPair a b ≫ z ▷ (A ⊗ B) := by
  rw [crossPair_link, ← hb, crossPair_ends]

/-- Weights at a crossing on the right of an object that they pass. -/
theorem crossPair_pass_left {a : A ⊗ T ⟶ T ⊗ A} {z : T ⟶ T} (ha : A ◁ z ≫ a = a ≫ z ▷ A)
    (b : B ⊗ T ⟶ T ⊗ B) (x : T ⟶ T) :
    crossPair a (B ◁ x ≫ b ≫ z ▷ B) = (A ⊗ B) ◁ x ≫ crossPair a b ≫ z ▷ (A ⊗ B) := by
  rw [← Category.assoc, ← crossPair_link, ha, crossPair_ends]

/-- A weight passes the pair back when it passes both objects. -/
theorem crossPairBar_pass {a : T ⊗ A ⟶ A ⊗ T} {b : T ⊗ B ⟶ B ⊗ T} {y : T ⟶ T}
    (ha : y ▷ A ≫ a = a ≫ A ◁ y) (hb : y ▷ B ≫ b = b ≫ B ◁ y) :
    y ▷ (A ⊗ B) ≫ crossPairBar a b = crossPairBar a b ≫ (A ⊗ B) ◁ y := by
  have e := crossPairBar_link a b y
  rw [← ha, hb] at e
  have l := crossPairBar_ends a b y (𝟙 T)
  have r := crossPairBar_ends a b (𝟙 T) y
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Category.id_comp] at l r
  rw [← l, ← r, e]

/-- Weights at a crossing back on the left of an object that they pass. -/
theorem crossPairBar_pass_right {b : T ⊗ B ⟶ B ⊗ T} {z : T ⟶ T} (hb : z ▷ B ≫ b = b ≫ B ◁ z)
    (a : T ⊗ A ⟶ A ⊗ T) (x : T ⟶ T) :
    crossPairBar (x ▷ A ≫ a ≫ A ◁ z) b = x ▷ (A ⊗ B) ≫ crossPairBar a b ≫ (A ⊗ B) ◁ z := by
  rw [← Category.assoc, crossPairBar_link, hb, crossPairBar_ends]

/-- Weights at a crossing back on the right of an object that they pass. -/
theorem crossPairBar_pass_left {a : T ⊗ A ⟶ A ⊗ T} {x : T ⟶ T} (ha : x ▷ A ≫ a = a ≫ A ◁ x)
    (b : T ⊗ B ⟶ B ⊗ T) (z : T ⟶ T) :
    crossPairBar a (x ▷ B ≫ b ≫ B ◁ z) = x ▷ (A ⊗ B) ≫ crossPairBar a b ≫ (A ⊗ B) ◁ z := by
  rw [← crossPairBar_link, ← ha, crossPairBar_ends]

/-- A conjugation of the left object. -/
theorem crossPair_conj_left (f : A ≅ A) (a : A ⊗ T ⟶ T ⊗ A) (b : B ⊗ T ⟶ T ⊗ B) :
    crossPair (f.hom ▷ T ≫ a ≫ T ◁ f.inv) b =
      (f.hom ▷ B) ▷ T ≫ crossPair a b ≫ T ◁ (f.inv ▷ B) := by
  simpa using crossPair_conj f (Iso.refl B) a b

/-- A conjugation of the right object. -/
theorem crossPair_conj_right (g : B ≅ B) (a : A ⊗ T ⟶ T ⊗ A) (b : B ⊗ T ⟶ T ⊗ B) :
    crossPair a (g.hom ▷ T ≫ b ≫ T ◁ g.inv) =
      (A ◁ g.hom) ▷ T ≫ crossPair a b ≫ T ◁ (A ◁ g.inv) := by
  simpa using crossPair_conj (Iso.refl A) g a b

/-- A conjugation of the left object on the way back. -/
theorem crossPairBar_conj_left (f : A ≅ A) (a : T ⊗ A ⟶ A ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) :
    crossPairBar (T ◁ f.hom ≫ a ≫ f.inv ▷ T) b =
      T ◁ (f.hom ▷ B) ≫ crossPairBar a b ≫ (f.inv ▷ B) ▷ T := by
  simpa using crossPairBar_conj f (Iso.refl B) a b

/-- A conjugation of the right object on the way back. -/
theorem crossPairBar_conj_right (g : B ≅ B) (a : T ⊗ A ⟶ A ⊗ T) (b : T ⊗ B ⟶ B ⊗ T) :
    crossPairBar a (T ◁ g.hom ≫ b ≫ g.inv ▷ T) =
      T ◁ (A ◁ g.hom) ≫ crossPairBar a b ≫ (A ◁ g.inv) ▷ T := by
  simpa using crossPairBar_conj (Iso.refl A) g a b

end FieldTheoryResults.Orbifold

end
