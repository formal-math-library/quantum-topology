/-
The monoidal category of endomorphisms of an object of a presented linear 2-category.
-/
import Canon.Bicategory.Presented
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Endomorphisms of an object of a presented 2-category

The endomorphisms of an object `a` of a 2-category given by generators and relations over `k`
form a monoidal category `EndMonoidal a`, with the composition of 1-morphisms as its tensor
product. Its arrows form `k`-modules, and the tensor product of arrows is `k`-bilinear:
`PresentedBicategory.endMonoidalPreadditive` and `PresentedBicategory.endMonoidalLinear`.
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} (a : PresentedBicategory k act reg dom cod R)

/-- Whiskering a zero 2-morphism on the left gives zero. -/
theorem whiskerLeft_zero {a b c : PresentedBicategory k act reg dom cod R} (f : a ⟶ b)
    (g h : b ⟶ c) : Bicategory.whiskerLeft f (0 : g ⟶ h) = 0 := by
  have e := whiskerLeft_smul_add f (1 : k) (0 : g ⟶ h) 0
  rw [one_smul, one_smul, add_zero] at e
  exact left_eq_add.1 e

/-- Whiskering a zero 2-morphism on the right gives zero. -/
theorem zero_whiskerRight {a b c : PresentedBicategory k act reg dom cod R} (f g : a ⟶ b)
    (h : b ⟶ c) : Bicategory.whiskerRight (0 : f ⟶ g) h = 0 := by
  have e := smul_add_whiskerRight (1 : k) (0 : f ⟶ g) 0 h
  rw [one_smul, one_smul, add_zero] at e
  exact left_eq_add.1 e

/-- Whiskering on the right with the identity 1-morphism of an equality of an object with
itself does nothing: composing with such a 1-morphism does not change a word. -/
theorem whiskerRight_eqToHom_self {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b = b) : Bicategory.whiskerRight η (eqToHom h) = η :=
  (whiskerRight_id' η).trans ((Category.id_comp _).trans (Category.comp_id η))

/-- Composing with the right unitor does nothing: composing a 1-morphism with an identity
1-morphism does not change its word. -/
theorem comp_rightUnitor_hom {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    (η : f ⟶ g) : η ≫ (Bicategory.rightUnitor g).hom = η :=
  Category.comp_id η

/-- The tensor product of the monoidal category of endomorphisms of an object is additive on
arrows. -/
instance endMonoidalPreadditive : MonoidalPreadditive (EndMonoidal a) where
  whiskerLeft_zero {M N P} := whiskerLeft_zero M N P
  zero_whiskerRight {M N P} := zero_whiskerRight N P M
  whiskerLeft_add {M N P} f g := by
    have e := whiskerLeft_smul_add M (1 : k) f g
    rwa [one_smul, one_smul] at e
  add_whiskerRight {M N P} f g := by
    have e := smul_add_whiskerRight (1 : k) f g M
    rwa [one_smul, one_smul] at e

/-- The tensor product of the monoidal category of endomorphisms of an object is `k`-linear on
arrows. -/
instance endMonoidalLinear : MonoidalLinear k (EndMonoidal a) where
  whiskerLeft_smul M N P r f := by
    have e := whiskerLeft_smul_add M r f 0
    rwa [add_zero, whiskerLeft_zero M N P, add_zero] at e
  smul_whiskerRight r N P f M := by
    have e := smul_add_whiskerRight r f 0 M
    rwa [add_zero, zero_whiskerRight N P M, add_zero] at e

end PresentedBicategory
