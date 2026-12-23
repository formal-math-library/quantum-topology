import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exact pairings from invertible zigzags

In a monoidal category a unit and a counit whose two zigzags are invertible give an exact
pairing, after a change of the counit.

## Main results

* `BraidedDualizability.nonempty_exactPairing_of_isIso_zigzags`
* `BraidedDualizability.pairing_rightZigzag`, `pairing_leftZigzag`: the zigzags of a pairing
  moved to copies of its objects.
* `BraidedDualizability.folded_rightZigzag`, `folded_leftZigzag`: whiskered cells between
  foldings of triangles compose to zigzags.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x y : C}

/-- The zigzag on the right object of a unit and a counit. -/
abbrev rightSnake (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) : y ⟶ y :=
  (ρ_ y).inv ≫ y ◁ g ≫ (α_ y x y).inv ≫ e ▷ y ≫ (λ_ y).hom

/-- The zigzag on the left object of a unit and a counit. -/
abbrev leftSnake (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) : x ⟶ x :=
  (λ_ x).inv ≫ g ▷ x ≫ (α_ x y x).hom ≫ x ◁ e ≫ (ρ_ x).hom

/-- A change of the counit at its first factor precedes the zigzag on the right object. -/
theorem rightSnake_comp_whiskerRight (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) (f : y ⟶ y) :
    rightSnake g (f ▷ x ≫ e) = f ≫ rightSnake g e := by
  rw [rightSnake, rightSnake, comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- A change of the counit at its second factor precedes the zigzag on the left object. -/
theorem leftSnake_comp_whiskerLeft (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) (f : x ⟶ x) :
    leftSnake g (y ◁ f ≫ e) = f ≫ leftSnake g e := by
  rw [leftSnake, leftSnake, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- Two counits of one unit exchange their zigzags. -/
theorem whiskerLeft_leftSnake_comp (g : 𝟙_ C ⟶ x ⊗ y) (a b : y ⊗ x ⟶ 𝟙_ C) :
    y ◁ leftSnake g a ≫ b = rightSnake g b ▷ x ≫ a := by
  calc
    y ◁ leftSnake g a ≫ b
        = 𝟙 (y ⊗ x) ⊗≫ y ◁ g ▷ x ⊗≫ ((y ⊗ x) ◁ a ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by monoidal
    _ = 𝟙 (y ⊗ x) ⊗≫ y ◁ g ▷ x ⊗≫ (b ▷ (y ⊗ x) ≫ 𝟙_ C ◁ a) ⊗≫ 𝟙 (𝟙_ C) := by rw [whisker_exchange]
    _ = rightSnake g b ▷ x ≫ a := by monoidal

/-- A unit and a counit with invertible zigzags give an exact pairing. -/
theorem nonempty_exactPairing_of_isIso_zigzags (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C)
    (hr : IsIso (rightSnake g e)) (hl : IsIso (leftSnake g e)) :
    Nonempty (ExactPairing x y) := by
  set a := y ◁ inv (leftSnake g e) ≫ e with ha
  set b := inv (rightSnake g e) ▷ x ≫ e with hb
  have h₁ : leftSnake g a = 𝟙 x := by
    rw [ha, leftSnake_comp_whiskerLeft, IsIso.inv_hom_id]
  have h₂ : rightSnake g b = 𝟙 y := by
    rw [hb, rightSnake_comp_whiskerRight, IsIso.inv_hom_id]
  have hab : b = a := by
    simpa [h₁, h₂] using whiskerLeft_leftSnake_comp g a b
  rw [hab] at h₂
  refine ⟨{ coevaluation' := g, evaluation' := a,
            coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ }⟩
  · rw [← cancel_epi (ρ_ y).inv, ← cancel_mono (λ_ y).hom]
    simpa [rightSnake] using h₂
  · rw [← cancel_epi (λ_ x).inv, ← cancel_mono (ρ_ x).hom]
    simpa [leftSnake] using h₁

section Copies

variable [ExactPairing x y] {a b c d E₁ E₂ : C} (ia : y ≅ a) (ib : x ≅ b) (ic : y ≅ c) (id' : x ≅ d)

/-- The zigzag on the right object of a pairing moved to copies of the two objects is the
identification of the copies. -/
theorem pairing_rightZigzag :
    (ρ_ a).inv ≫ a ◁ (η_ x y ≫ (ib.hom ⊗ₘ ic.hom)) ≫ (α_ a b c).inv ≫
        ((ia.inv ⊗ₘ ib.inv) ≫ ε_ x y) ▷ c ≫ (λ_ c).hom = ia.inv ≫ ic.hom := by
  have h : (ρ_ y).inv ≫ y ◁ η_ x y ≫ (α_ y x y).inv ≫ ε_ x y ▷ y ≫ (λ_ y).hom = 𝟙 y := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp
  rw [whiskerLeft_comp, ← id_tensorHom a (ib.hom ⊗ₘ ic.hom), ← tensorHom_id, Category.assoc,
    associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.hom_inv_id, tensorHom_def,
    tensorHom_id, comp_whiskerRight, Category.assoc, Category.assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality, reassoc_of% h]

/-- The zigzag on the left object of a pairing moved to copies of the two objects is the
identification of the copies. -/
theorem pairing_leftZigzag :
    (λ_ d).inv ≫ (η_ x y ≫ (ib.hom ⊗ₘ ic.hom)) ▷ d ≫ (α_ b c d).hom ≫
        b ◁ ((ic.inv ⊗ₘ id'.inv) ≫ ε_ x y) ≫ (ρ_ b).hom = id'.inv ≫ ib.hom := by
  have h : (λ_ x).inv ≫ η_ x y ▷ x ≫ (α_ x y x).hom ≫ x ◁ ε_ x y ≫ (ρ_ x).hom = 𝟙 x := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  rw [comp_whiskerRight, ← tensorHom_id (ib.hom ⊗ₘ ic.hom) d, ← id_tensorHom b, Category.assoc,
    associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.hom_inv_id, tensorHom_def',
    id_tensorHom, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality, reassoc_of% h]

end Copies

/-- Two whiskered cells between foldings of triangles, composed, are the zigzag on the right. -/
theorem folded_rightZigzag {a b c ab bc abc u₁ u₂ : C} (v₁ : 𝟙_ C ≅ u₁) (v₂ : 𝟙_ C ≅ u₂)
    (μab : a ⊗ b ≅ ab) (μbc : b ⊗ c ≅ bc) (μa : a ⊗ u₁ ≅ a) (μc : u₂ ⊗ c ≅ c)
    (μ₁ : a ⊗ bc ≅ abc) (μ₂ : ab ⊗ c ≅ abc) (g : 𝟙_ C ⟶ b ⊗ c) (e : a ⊗ b ⟶ 𝟙_ C)
    (X : a ⟶ abc) (Y : abc ⟶ c)
    (hX : μa.hom ≫ X = (𝟙 a ⊗ₘ (v₁.inv ≫ g ≫ μbc.hom)) ≫ μ₁.hom)
    (hY : μ₂.hom ≫ Y = ((μab.inv ≫ e ≫ v₂.hom) ⊗ₘ 𝟙 c) ≫ μc.hom)
    (ha : a ◁ v₁.hom ≫ μa.hom = (ρ_ a).hom) (hc : v₂.hom ▷ c ≫ μc.hom = (λ_ c).hom)
    (hassoc : (α_ a b c).hom ≫ a ◁ μbc.hom ≫ μ₁.hom = μab.hom ▷ c ≫ μ₂.hom) :
    X ≫ Y = (ρ_ a).inv ≫ a ◁ g ≫ (α_ a b c).inv ≫ e ▷ c ≫ (λ_ c).hom := by
  rw [← cancel_epi (ρ_ a).hom, Iso.hom_inv_id_assoc, ← ha, Category.assoc, reassoc_of% hX,
    id_tensorHom, whiskerLeft_comp_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_comp_assoc]
  congr 1
  rw [← cancel_epi (α_ a b c).hom, Iso.hom_inv_id_assoc, reassoc_of% hassoc, hY, tensorHom_id,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, hc, hom_inv_whiskerRight_assoc]

/-- Two whiskered cells between foldings of triangles, composed, are the zigzag on the left. -/
theorem folded_leftZigzag {b c d bc cd bcd u₁ u₂ : C} (v₁ : 𝟙_ C ≅ u₁) (v₂ : 𝟙_ C ≅ u₂)
    (μbc : b ⊗ c ≅ bc) (μcd : c ⊗ d ≅ cd) (μd : u₁ ⊗ d ≅ d) (μb : b ⊗ u₂ ≅ b)
    (μ₁ : bc ⊗ d ≅ bcd) (μ₂ : b ⊗ cd ≅ bcd) (g : 𝟙_ C ⟶ b ⊗ c) (e : c ⊗ d ⟶ 𝟙_ C)
    (X : d ⟶ bcd) (Y : bcd ⟶ b)
    (hX : μd.hom ≫ X = ((v₁.inv ≫ g ≫ μbc.hom) ⊗ₘ 𝟙 d) ≫ μ₁.hom)
    (hY : μ₂.hom ≫ Y = (𝟙 b ⊗ₘ (μcd.inv ≫ e ≫ v₂.hom)) ≫ μb.hom)
    (hd : v₁.hom ▷ d ≫ μd.hom = (λ_ d).hom) (hb : b ◁ v₂.hom ≫ μb.hom = (ρ_ b).hom)
    (hassoc : (α_ b c d).hom ≫ b ◁ μcd.hom ≫ μ₂.hom = μbc.hom ▷ d ≫ μ₁.hom) :
    X ≫ Y = (λ_ d).inv ≫ g ▷ d ≫ (α_ b c d).hom ≫ b ◁ e ≫ (ρ_ b).hom := by
  rw [← cancel_epi (λ_ d).hom, Iso.hom_inv_id_assoc, ← hd, Category.assoc, reassoc_of% hX,
    tensorHom_id, comp_whiskerRight_assoc, hom_inv_whiskerRight_assoc, comp_whiskerRight_assoc]
  congr 1
  rw [← reassoc_of% hassoc, hY, id_tensorHom, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hb,
    whiskerLeft_hom_inv_assoc]

end BraidedDualizability
