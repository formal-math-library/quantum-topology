/-
Linear bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linear bicategories

Over a commutative ring `k`, a bicategory whose categories of 1-morphisms are `k`-linear is
`k`-linear when whiskering by a 1-morphism, on either side, is `k`-linear on 2-morphisms.

* `CategoryTheory.BicategoryLinear k B`
-/

universe w w₁ v₁ u₁

open CategoryTheory.Bicategory

namespace CategoryTheory

/-- A `k`-linear bicategory: each category of 1-morphisms is `k`-linear, which is assumed, and
whiskering a 2-morphism by a 1-morphism on the left or on the right commutes with sums and with
the multiplication by scalars. By the interchange law horizontal composition is then
`k`-bilinear.

See more: rouquier-2-kac-moody p.10
See more: standard textbooks
Convention: 2-categories are bicategories; horizontal composition is given by whiskering, so its linearity is that of the two whiskerings. -/
class BicategoryLinear (k : Type w) [CommRing k] (B : Type u₁) [Bicategory.{w₁, v₁} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] : Prop where
  /-- Whiskering on the left preserves sums. -/
  whiskerLeft_add : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  /-- Whiskering on the left commutes with scalars. -/
  whiskerLeft_smul : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h),
    f ◁ (r • η) = r • (f ◁ η)
  /-- Whiskering on the right preserves sums. -/
  add_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
    (η + θ) ▷ h = η ▷ h + θ ▷ h
  /-- Whiskering on the right commutes with scalars. -/
  smul_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c),
    (r • η) ▷ h = r • (η ▷ h)

end CategoryTheory
