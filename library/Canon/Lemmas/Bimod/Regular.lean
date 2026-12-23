import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Von Neumann regularity of bimodule maps over separable algebras

Let `A` be a separable algebra of a monoidal category `C`, with a section `s : A ⟶ A ⊗ A` of the
multiplication that is a map of bimodules, and write `p = ∑ p' ⊗ p''` for the image of the unit
under `s`.  For an object `X` with a left action `a` of `A` the morphism
`x ↦ ∑ p' ⊗ p'' x` is a section of `a` which commutes with the left actions of `A`
(`TensorCat.Bimod.leftSection`), and for a morphism `h : X ⟶ Y` between two such objects the
average `x ↦ ∑ p' h (p'' x)` commutes with the actions and equals `h` when `h` does
(`TensorCat.Bimod.leftAverage`).  The same holds on the right.

As a consequence (`TensorCat.Bimod.exists_comp_comp_eq`), if every morphism `f` of `C` is von
Neumann regular, that is `f ≫ g ≫ f = f` for some `g`, then so is every morphism of bimodules
over two separable algebras: average such a `g` on both sides.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Left

variable {A : C} [MonObj A] (s : A ⟶ A ⊗ A)

/-- The morphism `x ↦ ∑ p' ⊗ p'' x` for a left action `a` of `A` on `X`, where
`p = ∑ p' ⊗ p''` is the image of the unit of `A` under `s : A ⟶ A ⊗ A`.  When `s` is a section
of the multiplication and a map of bimodules, it is a section of `a` commuting with the left
actions. -/
def leftSection {X : C} (a : A ⊗ X ⟶ X) : X ⟶ A ⊗ X :=
  (λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ a

/-- The average `x ↦ ∑ p' h (p'' x)` of a morphism `h : X ⟶ Y` between two objects with left
actions `a` and `b` of `A`. -/
def leftAverage {X Y : C} (a : A ⊗ X ⟶ X) (b : A ⊗ Y ⟶ Y) (h : X ⟶ Y) : X ⟶ Y :=
  leftSection s a ≫ A ◁ h ≫ b

/-- Multiplying the element `p` on the right by `a` gives `s a`. -/
theorem unit_section_whiskerRight_mul (hR : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s := by
  rw [comp_whiskerRight, Category.assoc, hR, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- Multiplying the element `p` on the left by `a` gives `s a`. -/
theorem whiskerLeft_unit_section_mul (hL : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s := by
  rw [whiskerLeft_comp, Category.assoc, hL, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- `leftSection s a` is a section of the action `a`. -/
theorem leftSection_comp (h1 : s ≫ μ[A] = 𝟙 A) {X : C} (a : A ⊗ X ⟶ X)
    (ha1 : η[A] ▷ X ≫ a = (λ_ X).hom)
    (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a) :
    leftSection s a ≫ a = 𝟙 X := by
  unfold leftSection
  simp only [Category.assoc]
  rw [← ha, ← comp_whiskerRight_assoc, Category.assoc, h1, Category.comp_id, ha1,
    Iso.inv_hom_id]

/-- Acting and then applying `leftSection s a` is `b ⊗ x ↦ ∑ (s b)' ⊗ (s b)'' x`. -/
theorem comp_leftSection (hR : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) {X : C}
    (a : A ⊗ X ⟶ X) (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a) :
    a ≫ leftSection s a = s ▷ X ≫ (α_ A A X).hom ≫ A ◁ a := by
  have ha' : A ◁ a ≫ a = (α_ A A X).inv ≫ μ[A] ▷ X ≫ a := by
    rw [ha, Iso.inv_hom_id_assoc]
  unfold leftSection
  calc a ≫ (λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ a
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ a ≫ (η[A] ≫ s) ▷ X) ⊗≫ A ◁ a := by monoidal
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ s) ▷ (A ⊗ X) ≫ (A ⊗ A) ◁ a) ⊗≫ A ◁ a := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η[A] ≫ s) ▷ A ▷ X ⊗≫ A ◁ (A ◁ a ≫ a) := by monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ s) ▷ A ▷ X ⊗≫ A ◁ ((α_ A A X).inv ≫ μ[A] ▷ X ≫ a) := by rw [ha']
    _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ X ⊗≫ A ◁ a := by
      monoidal
    _ = 𝟙 _ ⊗≫ s ▷ X ⊗≫ A ◁ a := by rw [unit_section_whiskerRight_mul s hR]
    _ = s ▷ X ≫ (α_ A A X).hom ≫ A ◁ a := by monoidal

/-- Applying `leftSection s a` and then multiplying on the left is
`b ⊗ x ↦ ∑ (s b)' ⊗ (s b)'' x`. -/
theorem whiskerLeft_leftSection_comp
    (hL : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) {X : C} (a : A ⊗ X ⟶ X) :
    A ◁ leftSection s a ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      s ▷ X ≫ (α_ A A X).hom ≫ A ◁ a := by
  unfold leftSection
  calc A ◁ ((λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ a) ≫
        (α_ A A X).inv ≫ μ[A] ▷ X
      = 𝟙 _ ⊗≫ A ◁ ((η[A] ≫ s) ▷ X) ⊗≫ ((A ⊗ A) ◁ a ≫ μ[A] ▷ X) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((η[A] ≫ s) ▷ X) ⊗≫ (μ[A] ▷ (A ⊗ X) ≫ A ◁ a) := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ X ⊗≫ A ◁ a := by
      monoidal
    _ = 𝟙 _ ⊗≫ s ▷ X ⊗≫ A ◁ a := by rw [whiskerLeft_unit_section_mul s hL]
    _ = s ▷ X ≫ (α_ A A X).hom ≫ A ◁ a := by monoidal

/-- `leftSection s a` commutes with the left actions of `A`, on `X` by `a` and on `A ⊗ X` by
multiplication on the first factor. -/
theorem comp_leftSection_eq (hL : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hR : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) {X : C} (a : A ⊗ X ⟶ X)
    (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a) :
    a ≫ leftSection s a = A ◁ leftSection s a ≫ (α_ A A X).inv ≫ μ[A] ▷ X := by
  rw [comp_leftSection s hR a ha, whiskerLeft_leftSection_comp s hL a]

/-- `leftSection` is natural with respect to morphisms commuting with the left actions. -/
theorem comp_leftSection_of_comm {X Y : C} (a : A ⊗ X ⟶ X) (b : A ⊗ Y ⟶ Y) (f : X ⟶ Y)
    (hf : a ≫ f = A ◁ f ≫ b) : f ≫ leftSection s b = leftSection s a ≫ A ◁ f := by
  unfold leftSection
  calc f ≫ (λ_ Y).inv ≫ (η[A] ≫ s) ▷ Y ≫ (α_ A A Y).hom ≫ A ◁ b
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ (η[A] ≫ s) ▷ Y) ⊗≫ A ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ s) ▷ X ≫ (A ⊗ A) ◁ f) ⊗≫ A ◁ b := by rw [whisker_exchange]
    _ = (λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ (A ◁ f ≫ b) := by monoidal
    _ = ((λ_ X).inv ≫ (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ a) ≫ A ◁ f := by
      rw [← hf, whiskerLeft_comp]
      simp only [Category.assoc]

/-- The average of a morphism commutes with the left actions. -/
theorem comp_leftAverage (hL : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hR : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) {X Y : C} (a : A ⊗ X ⟶ X)
    (b : A ⊗ Y ⟶ Y) (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a)
    (hb : μ[A] ▷ Y ≫ b = (α_ A A Y).hom ≫ A ◁ b ≫ b) (h : X ⟶ Y) :
    a ≫ leftAverage s a b h = A ◁ leftAverage s a b h ≫ b := by
  unfold leftAverage
  rw [← Category.assoc, comp_leftSection_eq s hL hR a ha]
  calc (A ◁ leftSection s a ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ h ≫ b
      = A ◁ leftSection s a ≫ (α_ A A X).inv ≫ (μ[A] ▷ X ≫ A ◁ h) ≫ b := by
        simp only [Category.assoc]
    _ = A ◁ leftSection s a ≫ (α_ A A X).inv ≫ (A ⊗ A) ◁ h ≫ μ[A] ▷ Y ≫ b := by
        rw [← whisker_exchange, Category.assoc]
    _ = A ◁ leftSection s a ≫ (α_ A A X).inv ≫ (A ⊗ A) ◁ h ≫ (α_ A A Y).hom ≫ A ◁ b ≫ b := by
        rw [hb]
    _ = A ◁ (leftSection s a ≫ A ◁ h ≫ b) ≫ b := by monoidal

/-- The average of a morphism that commutes with the left actions is the morphism itself. -/
theorem leftAverage_eq_self (h1 : s ≫ μ[A] = 𝟙 A) {X Y : C} (a : A ⊗ X ⟶ X) (b : A ⊗ Y ⟶ Y)
    (ha1 : η[A] ▷ X ≫ a = (λ_ X).hom) (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a)
    (h : X ⟶ Y) (hh : a ≫ h = A ◁ h ≫ b) : leftAverage s a b h = h := by
  unfold leftAverage
  rw [← hh, ← Category.assoc, leftSection_comp s h1 a ha1 ha, Category.id_comp]

/-- Averaging is compatible with composition by morphisms that commute with the left actions. -/
theorem comp_leftAverage_comp {W X Y Z : C} (a₀ : A ⊗ W ⟶ W) (a : A ⊗ X ⟶ X) (b : A ⊗ Y ⟶ Y)
    (b₁ : A ⊗ Z ⟶ Z) (f : W ⟶ X) (hf : a₀ ≫ f = A ◁ f ≫ a) (f' : Y ⟶ Z)
    (hf' : b ≫ f' = A ◁ f' ≫ b₁) (h : X ⟶ Y) :
    f ≫ leftAverage s a b h ≫ f' = leftAverage s a₀ b₁ (f ≫ h ≫ f') := by
  unfold leftAverage
  simp only [Category.assoc, whiskerLeft_comp, hf']
  rw [reassoc_of% comp_leftSection_of_comm s a₀ a f hf]

end Left

section Right

variable {B : C} [MonObj B] (s : B ⟶ B ⊗ B)

/-- The morphism `x ↦ ∑ x q' ⊗ q''` for a right action `r` of `B` on `X`, where
`q = ∑ q' ⊗ q''` is the image of the unit of `B` under `s : B ⟶ B ⊗ B`.  When `s` is a section
of the multiplication and a map of bimodules, it is a section of `r` commuting with the right
actions. -/
def rightSection {X : C} (r : X ⊗ B ⟶ X) : X ⟶ X ⊗ B :=
  (ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B

/-- The average `x ↦ ∑ h (x q') q''` of a morphism `h : X ⟶ Y` between two objects with right
actions `r` and `r'` of `B`. -/
def rightAverage {X Y : C} (r : X ⊗ B ⟶ X) (r' : Y ⊗ B ⟶ Y) (h : X ⟶ Y) : X ⟶ Y :=
  rightSection s r ≫ h ▷ B ≫ r'

/-- `rightSection s r` is a section of the action `r`. -/
theorem rightSection_comp (h1 : s ≫ μ[B] = 𝟙 B) {X : C} (r : X ⊗ B ⟶ X)
    (hr1 : X ◁ η[B] ≫ r = (ρ_ X).hom)
    (hr : X ◁ μ[B] ≫ r = (α_ X B B).inv ≫ r ▷ B ≫ r) :
    rightSection s r ≫ r = 𝟙 X := by
  unfold rightSection
  simp only [Category.assoc]
  rw [← hr, ← whiskerLeft_comp_assoc, Category.assoc, h1, Category.comp_id, hr1,
    Iso.inv_hom_id]

/-- Acting and then applying `rightSection s r` is `x ⊗ b ↦ ∑ x (s b)' ⊗ (s b)''`. -/
theorem comp_rightSection (hL : B ◁ s ≫ (α_ B B B).inv ≫ μ[B] ▷ B = μ[B] ≫ s) {X : C}
    (r : X ⊗ B ⟶ X) (hr : X ◁ μ[B] ≫ r = (α_ X B B).inv ≫ r ▷ B ≫ r) :
    r ≫ rightSection s r = X ◁ s ≫ (α_ X B B).inv ≫ r ▷ B := by
  have hr' : r ▷ B ≫ r = (α_ X B B).hom ≫ X ◁ μ[B] ≫ r := by
    rw [hr, Iso.hom_inv_id_assoc]
  unfold rightSection
  calc r ≫ (ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B
      = 𝟙 _ ⊗≫ (r ▷ 𝟙_ C ≫ X ◁ (η[B] ≫ s)) ⊗≫ r ▷ B := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ B) ◁ (η[B] ≫ s) ≫ r ▷ (B ⊗ B)) ⊗≫ r ▷ B := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ B ◁ (η[B] ≫ s) ⊗≫ (r ▷ B ≫ r) ▷ B := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ B ◁ (η[B] ≫ s) ⊗≫ ((α_ X B B).hom ≫ X ◁ μ[B] ≫ r) ▷ B := by rw [hr']
    _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ s) ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ⊗≫ r ▷ B := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s ⊗≫ r ▷ B := by rw [whiskerLeft_unit_section_mul s hL]
    _ = X ◁ s ≫ (α_ X B B).inv ≫ r ▷ B := by monoidal

/-- Applying `rightSection s r` and then multiplying on the right is
`x ⊗ b ↦ ∑ x (s b)' ⊗ (s b)''`. -/
theorem rightSection_whiskerRight_comp
    (hR : s ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = μ[B] ≫ s) {X : C} (r : X ⊗ B ⟶ X) :
    rightSection s r ▷ B ≫ (α_ X B B).hom ≫ X ◁ μ[B] =
      X ◁ s ≫ (α_ X B B).inv ≫ r ▷ B := by
  unfold rightSection
  calc ((ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B) ▷ B ≫
        (α_ X B B).hom ≫ X ◁ μ[B]
      = 𝟙 _ ⊗≫ X ◁ ((η[B] ≫ s) ▷ B) ⊗≫ (r ▷ (B ⊗ B) ≫ X ◁ μ[B]) := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((η[B] ≫ s) ▷ B) ⊗≫ ((X ⊗ B) ◁ μ[B] ≫ r ▷ B) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ ((λ_ B).inv ≫ (η[B] ≫ s) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ⊗≫ r ▷ B := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s ⊗≫ r ▷ B := by rw [unit_section_whiskerRight_mul s hR]
    _ = X ◁ s ≫ (α_ X B B).inv ≫ r ▷ B := by monoidal

/-- `rightSection s r` commutes with the right actions of `B`, on `X` by `r` and on `X ⊗ B` by
multiplication on the second factor. -/
theorem comp_rightSection_eq (hL : B ◁ s ≫ (α_ B B B).inv ≫ μ[B] ▷ B = μ[B] ≫ s)
    (hR : s ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = μ[B] ≫ s) {X : C} (r : X ⊗ B ⟶ X)
    (hr : X ◁ μ[B] ≫ r = (α_ X B B).inv ≫ r ▷ B ≫ r) :
    r ≫ rightSection s r = rightSection s r ▷ B ≫ (α_ X B B).hom ≫ X ◁ μ[B] := by
  rw [comp_rightSection s hL r hr, rightSection_whiskerRight_comp s hR r]

/-- `rightSection` is natural with respect to morphisms commuting with the right actions. -/
theorem comp_rightSection_of_comm {X Y : C} (r : X ⊗ B ⟶ X) (r' : Y ⊗ B ⟶ Y) (f : X ⟶ Y)
    (hf : r ≫ f = f ▷ B ≫ r') : f ≫ rightSection s r' = rightSection s r ≫ f ▷ B := by
  unfold rightSection
  calc f ≫ (ρ_ Y).inv ≫ Y ◁ (η[B] ≫ s) ≫ (α_ Y B B).inv ≫ r' ▷ B
      = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ Y ◁ (η[B] ≫ s)) ⊗≫ r' ▷ B := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (η[B] ≫ s) ≫ f ▷ (B ⊗ B)) ⊗≫ r' ▷ B := by rw [← whisker_exchange]
    _ = (ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ (f ▷ B ≫ r') ▷ B := by monoidal
    _ = ((ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B) ≫ f ▷ B := by
      rw [← hf, comp_whiskerRight]
      simp only [Category.assoc]

/-- `rightSection s r` commutes with a left action `l` of an object `A` that commutes with the
right action `r`. -/
theorem comp_rightSection_of_middle {A X : C} (l : A ⊗ X ⟶ X) (r : X ⊗ B ⟶ X)
    (hm : l ▷ B ≫ r = (α_ A X B).hom ≫ A ◁ r ≫ l) :
    l ≫ rightSection s r = A ◁ rightSection s r ≫ (α_ A X B).inv ≫ l ▷ B := by
  unfold rightSection
  calc l ≫ (ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B
      = 𝟙 _ ⊗≫ (l ▷ 𝟙_ C ≫ X ◁ (η[B] ≫ s)) ⊗≫ r ▷ B := by monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ X) ◁ (η[B] ≫ s) ≫ l ▷ (B ⊗ B)) ⊗≫ r ▷ B := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ X ◁ (η[B] ≫ s) ⊗≫ (l ▷ B ≫ r) ▷ B := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ X ◁ (η[B] ≫ s) ⊗≫ ((α_ A X B).hom ≫ A ◁ r ≫ l) ▷ B := by rw [hm]
    _ = A ◁ ((ρ_ X).inv ≫ X ◁ (η[B] ≫ s) ≫ (α_ X B B).inv ≫ r ▷ B) ≫
        (α_ A X B).inv ≫ l ▷ B := by monoidal

/-- The average of a morphism commutes with the right actions. -/
theorem comp_rightAverage (hL : B ◁ s ≫ (α_ B B B).inv ≫ μ[B] ▷ B = μ[B] ≫ s)
    (hR : s ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = μ[B] ≫ s) {X Y : C} (r : X ⊗ B ⟶ X)
    (r' : Y ⊗ B ⟶ Y) (hr : X ◁ μ[B] ≫ r = (α_ X B B).inv ≫ r ▷ B ≫ r)
    (hr' : Y ◁ μ[B] ≫ r' = (α_ Y B B).inv ≫ r' ▷ B ≫ r') (h : X ⟶ Y) :
    r ≫ rightAverage s r r' h = rightAverage s r r' h ▷ B ≫ r' := by
  unfold rightAverage
  rw [← Category.assoc, comp_rightSection_eq s hL hR r hr]
  calc (rightSection s r ▷ B ≫ (α_ X B B).hom ≫ X ◁ μ[B]) ≫ h ▷ B ≫ r'
      = rightSection s r ▷ B ≫ (α_ X B B).hom ≫ (X ◁ μ[B] ≫ h ▷ B) ≫ r' := by
        simp only [Category.assoc]
    _ = rightSection s r ▷ B ≫ (α_ X B B).hom ≫ h ▷ (B ⊗ B) ≫ Y ◁ μ[B] ≫ r' := by
        rw [whisker_exchange, Category.assoc]
    _ = rightSection s r ▷ B ≫ (α_ X B B).hom ≫ h ▷ (B ⊗ B) ≫ (α_ Y B B).inv ≫ r' ▷ B ≫ r' := by
        rw [hr']
    _ = (rightSection s r ≫ h ▷ B ≫ r') ▷ B ≫ r' := by monoidal

/-- The average of a morphism that commutes with the right actions is the morphism itself. -/
theorem rightAverage_eq_self (h1 : s ≫ μ[B] = 𝟙 B) {X Y : C} (r : X ⊗ B ⟶ X)
    (r' : Y ⊗ B ⟶ Y) (hr1 : X ◁ η[B] ≫ r = (ρ_ X).hom)
    (hr : X ◁ μ[B] ≫ r = (α_ X B B).inv ≫ r ▷ B ≫ r) (h : X ⟶ Y)
    (hh : r ≫ h = h ▷ B ≫ r') : rightAverage s r r' h = h := by
  unfold rightAverage
  rw [← hh, ← Category.assoc, rightSection_comp s h1 r hr1 hr, Category.id_comp]

/-- Averaging is compatible with composition by morphisms that commute with the right
actions. -/
theorem comp_rightAverage_comp {W X Y Z : C} (r₀ : W ⊗ B ⟶ W) (r : X ⊗ B ⟶ X)
    (r' : Y ⊗ B ⟶ Y) (r₁ : Z ⊗ B ⟶ Z) (f : W ⟶ X) (hf : r₀ ≫ f = f ▷ B ≫ r) (f' : Y ⟶ Z)
    (hf' : r' ≫ f' = f' ▷ B ≫ r₁) (h : X ⟶ Y) :
    f ≫ rightAverage s r r' h ≫ f' = rightAverage s r₀ r₁ (f ≫ h ≫ f') := by
  unfold rightAverage
  simp only [Category.assoc, comp_whiskerRight, hf']
  rw [reassoc_of% comp_rightSection_of_comm s r₀ r f hf]

/-- The average over the right actions of a morphism that commutes with left actions of an
object `A`, which commute with the right actions, commutes with the left actions. -/
theorem comp_rightAverage_of_middle {A X Y : C} (l : A ⊗ X ⟶ X) (r : X ⊗ B ⟶ X)
    (l' : A ⊗ Y ⟶ Y) (r' : Y ⊗ B ⟶ Y) (hm : l ▷ B ≫ r = (α_ A X B).hom ≫ A ◁ r ≫ l)
    (hm' : l' ▷ B ≫ r' = (α_ A Y B).hom ≫ A ◁ r' ≫ l') (h : X ⟶ Y)
    (hh : l ≫ h = A ◁ h ≫ l') :
    l ≫ rightAverage s r r' h = A ◁ rightAverage s r r' h ≫ l' := by
  unfold rightAverage
  rw [← Category.assoc, comp_rightSection_of_middle s l r hm]
  calc (A ◁ rightSection s r ≫ (α_ A X B).inv ≫ l ▷ B) ≫ h ▷ B ≫ r'
      = A ◁ rightSection s r ≫ (α_ A X B).inv ≫ (l ≫ h) ▷ B ≫ r' := by
        simp only [Category.assoc, comp_whiskerRight]
    _ = A ◁ rightSection s r ≫ (α_ A X B).inv ≫ (A ◁ h) ▷ B ≫ l' ▷ B ≫ r' := by
        rw [hh, comp_whiskerRight, Category.assoc]
    _ = A ◁ rightSection s r ≫ (α_ A X B).inv ≫ (A ◁ h) ▷ B ≫ (α_ A Y B).hom ≫ A ◁ r' ≫ l' := by
        rw [hm']
    _ = A ◁ (rightSection s r ≫ h ▷ B ≫ r') ≫ l' := by monoidal

end Right

end Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Averaging over separability idempotents: if every morphism of the ambient category
is von Neumann regular, so is every morphism of bimodules over separable algebras. -/
theorem Bimod.exists_comp_comp_eq (hA : IsSeparableAlgebra A.X) (hB : IsSeparableAlgebra B.X)
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) {M N : Bimod A B}
    (f : M ⟶ N) : ∃ g : N ⟶ M, f ≫ g ≫ f = f := by
  obtain ⟨s, hs1, hsL, hsR⟩ := hA
  obtain ⟨t, ht1, htL, htR⟩ := hB
  obtain ⟨g₀, hg₀⟩ := hreg f.hom
  have hl : N.actLeft ≫ Bimod.leftAverage s N.actLeft M.actLeft g₀ =
      A.X ◁ Bimod.leftAverage s N.actLeft M.actLeft g₀ ≫ M.actLeft :=
    Bimod.comp_leftAverage s hsL hsR _ _ N.left_assoc M.left_assoc g₀
  refine ⟨⟨Bimod.rightAverage t N.actRight M.actRight
      (Bimod.leftAverage s N.actLeft M.actLeft g₀),
    Bimod.comp_rightAverage_of_middle t _ _ _ _ N.middle_assoc M.middle_assoc _ hl,
    Bimod.comp_rightAverage t htL htR _ _ N.right_assoc M.right_assoc _⟩, ?_⟩
  apply _root_.Bimod.hom_ext
  show f.hom ≫ Bimod.rightAverage t N.actRight M.actRight
    (Bimod.leftAverage s N.actLeft M.actLeft g₀) ≫ f.hom = f.hom
  rw [Bimod.comp_rightAverage_comp t M.actRight N.actRight M.actRight N.actRight f.hom
      f.right_act_hom f.hom f.right_act_hom,
    Bimod.comp_leftAverage_comp s M.actLeft N.actLeft M.actLeft N.actLeft f.hom f.left_act_hom
      f.hom f.left_act_hom, hg₀,
    Bimod.leftAverage_eq_self s hs1 _ _ M.one_actLeft M.left_assoc _ f.left_act_hom,
    Bimod.rightAverage_eq_self t ht1 _ _ M.actRight_one M.right_assoc _ f.right_act_hom]

end TensorCat
