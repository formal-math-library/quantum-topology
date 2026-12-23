/-
Graded additive 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Graded additive 2-categories

## Main definition

* `CategoryTheory.Bicategory.IsGradedAdditive`: a bicategory with graded additive categories of
  1-morphisms, in which composition is additive and of degree zero.
-/

universe w v u

namespace CategoryTheory

open Bicategory Limits ZeroObject GradedPreadditive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Graded

variable [∀ a b : B, GradedAdditive (a ⟶ b)]

variable (B) in
/-- A bicategory whose categories of 1-morphisms carry the structure of graded additive categories
is a *graded additive 2-category* when composition is additive in each variable and preserves the
degrees of 2-morphisms, that is, whiskering by a 1-morphism on either side sends a 2-morphism of
degree `s` to one of degree `s`, and the associativity and unit constraints have degree `0`.
`Bicategory.Grading.IsAdditive` is the same notion for a grading given as one structure on the
bicategory.

See more: lauda-categorification-quantum-sl2 p.26
See more: lauda-categorification-quantum-sl2 p.25
Convention: stated for bicategories, the weak 2-categories, with associativity and unit constraints of degree zero; a strict 2-category is the case in which the constraints are identities. -/
class Bicategory.IsGradedAdditive : Prop extends Bicategory.IsLocallyAdditive B where
  whiskerLeft_mem {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} {s : ℤ} :
    η ∈ homDeg g h s → f ◁ η ∈ homDeg (f ≫ g) (f ≫ h) s
  whiskerRight_mem {a b c : B} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c) {s : ℤ} :
    η ∈ homDeg f g s → η ▷ h ∈ homDeg (f ≫ h) (g ≫ h) s
  associator_mem {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom ∈ homDeg _ _ 0
  leftUnitor_mem {a b : B} (f : a ⟶ b) : (λ_ f).hom ∈ homDeg _ _ 0
  rightUnitor_mem {a b : B} (f : a ⟶ b) : (ρ_ f).hom ∈ homDeg _ _ 0

end Graded

namespace Bicategory

variable (B) [IsLocallyAdditive B]

instance IsLocallyAdditive.homBinaryBiproducts (a b : B) : HasBinaryBiproducts (a ⟶ b) :=
  hasBinaryBiproducts_of_finite_biproducts _

end Bicategory

end CategoryTheory
