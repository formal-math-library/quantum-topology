/-
Locally preadditive bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Locally preadditive bicategories

A bicategory whose categories of 1-morphisms are preadditive is *locally preadditive* when
horizontal composition is additive in each variable.  In terms of Mathlib's `Bicategory` this
says that both whiskerings are additive maps on 2-morphisms.  It is the condition under which
the additive completion of the bicategory, by formal direct sums of 1-morphisms and matrices of
2-morphisms, is formed.

* `CategoryTheory.Bicategory.LocallyPreadditive B`
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

/-- A bicategory `B`, each of whose categories of 1-morphisms `a ⟶ b` is preadditive, is
locally preadditive when whiskering a sum of 2-morphisms by a 1-morphism, on the left or on the
right, gives the sum of the whiskered 2-morphisms.  Then horizontal composition of 2-morphisms
is additive in each variable.  Under this condition the additive completion of `B` is formed:
the bicategory with the objects of `B` whose 1-morphisms are the formal finite direct sums of
1-morphisms of `B` and whose 2-morphisms are the matrices of 2-morphisms of `B`.

See more: standard textbooks -/
class LocallyPreadditive (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] : Prop where
  /-- Left whiskering is additive. -/
  whiskerLeft_add : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Right whiskering is additive. -/
  add_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
    (η + θ) ▷ h = η ▷ h + θ ▷ h

end CategoryTheory.Bicategory
