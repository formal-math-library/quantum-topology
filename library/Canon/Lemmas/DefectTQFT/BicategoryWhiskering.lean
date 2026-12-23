/-
Whiskering the constraints of a bicategory by a 1-morphism.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Whiskering by a 1-morphism applied first

In a bicategory the whiskering of 2-morphisms and constraints by a 1-morphism `p` applied first,
written through the associators at `p`.  These are the equations that make `p ↦ p ≫ f` a
pseudofunctor in `f`.
-/

universe w v u

namespace DefectTQFT

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x a b c d : B} (p : x ⟶ a)

/-- Whiskering `f ◁ τ` by `p`. -/
theorem whiskerLeft_whiskerLeft_conj (f : a ⟶ b) {g h : b ⟶ c} (τ : g ⟶ h) :
    p ◁ f ◁ τ = (α_ p f g).inv ≫ (p ≫ f) ◁ τ ≫ (α_ p f h).hom := by bicategory

/-- Whiskering `τ ▷ h` by `p`. -/
theorem whiskerLeft_whiskerRight_conj {f g : a ⟶ b} (τ : f ⟶ g) (h : b ⟶ c) :
    p ◁ τ ▷ h = (α_ p f h).inv ≫ (p ◁ τ) ▷ h ≫ (α_ p g h).hom := by bicategory

/-- Whiskering an associator by `p`. -/
theorem whiskerLeft_associator_conj (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    p ◁ (α_ f g h).hom = (α_ p (f ≫ g) h).inv ≫ (α_ p f g).inv ▷ h ≫
      𝟙 _ ≫ (α_ (p ≫ f) g h).hom ≫ (α_ p f (g ≫ h)).hom := by bicategory

/-- Whiskering a left unitor by `p`. -/
theorem whiskerLeft_leftUnitor_conj (f : a ⟶ b) :
    p ◁ (λ_ f).hom = (α_ p (𝟙 a) f).inv ≫ (ρ_ p).hom ▷ f ≫ 𝟙 _ := by bicategory

/-- Whiskering a right unitor by `p`. -/
theorem whiskerLeft_rightUnitor_conj (f : a ⟶ b) :
    p ◁ (ρ_ f).hom = (α_ p f (𝟙 b)).inv ≫ (ρ_ (p ≫ f)).hom ≫ 𝟙 _ := by bicategory

end DefectTQFT
