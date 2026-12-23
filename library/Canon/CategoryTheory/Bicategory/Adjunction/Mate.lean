import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Dagger.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Shift.Basic


universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

@[ext]
structure RightAdjoint.Hom {f : a ⟶ b} (X Y : RightAdjoint f) where
  hom : X.right ⟶ Y.right
  unit_comp : X.adj.unit ≫ f ◁ hom = Y.adj.unit

instance RightAdjoint.category (f : a ⟶ b) : Category (RightAdjoint f) where
  Hom X Y := RightAdjoint.Hom X Y
  id X := ⟨𝟙 _, by rw [whiskerLeft_id, Category.comp_id]⟩
  comp α β := ⟨α.hom ≫ β.hom, by rw [whiskerLeft_comp, reassoc_of% α.unit_comp, β.unit_comp]⟩

def IsAlmostBiadjoint (A : Type*) [AddMonoid A] [HasShift (b ⟶ a) A] (f : a ⟶ b) : Prop :=
  ∃ (l r : b ⟶ a) (_ : l ⊣ f) (_ : f ⊣ r) (n : A),
    Nonempty (r ≅ (shiftFunctor (b ⟶ a) n).obj l)

def IsAlmostFrobenius (f : a ⟶ b) : Prop :=
  ∃ (l r : b ⟶ a) (_ : l ⊣ f) (_ : f ⊣ r),
    (∃ s : a ⟶ a, IsEquivalence s ∧ Nonempty (r ≅ l ≫ s)) ∨
      (∃ s : b ⟶ b, IsEquivalence s ∧ Nonempty (r ≅ s ≫ l))

variable (R : Type*) [CommRing R] [StarRing R] (B) in
/-- A *`*`-bicategory* over a commutative ring `R` with an involution, such as the complex numbers:
a linear bicategory over `R`, in which the horizontal composition of 2-morphisms is bilinear like
the vertical one, with a dagger on each category of 1-morphisms. The dagger reverses the direction
of 2-morphisms, is antilinear and commutes with whiskering, and the associativity and unit
2-morphisms are unitary.

See more: standard textbooks -/
structure StarBicategory [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear R (a ⟶ b)]
    [∀ a b : B, DaggerCategory (a ⟶ b)] : Prop extends BicategoryLinear R B where
  /-- The dagger preserves sums. -/
  dagger_add {a b : B} {f g : a ⟶ b} (s t : f ⟶ g) : (s + t)† = s† + t†
  /-- The dagger of a scalar multiple is the multiple by the conjugate scalar. -/
  dagger_smul {a b : B} {f g : a ⟶ b} (r : R) (s : f ⟶ g) : (r • s)† = star r • s†
  /-- The dagger commutes with whiskering on the left. -/
  dagger_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (s : g ⟶ h) : (f ◁ s)† = f ◁ s†
  /-- The dagger commutes with whiskering on the right. -/
  dagger_whiskerRight {a b c : B} {f g : a ⟶ b} (s : f ⟶ g) (h : b ⟶ c) : (s ▷ h)† = s† ▷ h
  /-- The associativity 2-morphisms are unitary. -/
  isUnitary_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsUnitary (α_ f g h).hom
  /-- The left unit 2-morphisms are unitary. -/
  isUnitary_leftUnitor {a b : B} (f : a ⟶ b) : IsUnitary (λ_ f).hom
  /-- The right unit 2-morphisms are unitary. -/
  isUnitary_rightUnitor {a b : B} (f : a ⟶ b) : IsUnitary (ρ_ f).hom

namespace MonoidalBicategory.DualPair

variable {M : MonoidalBicategory B} (P : M.DualPair)

def leftMateIdIso : P.leftMate P (𝟙 P.right) ≅ M.leftCuspPath P.ev P.coev :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (M.tensorHomIso (Iso.refl _)
    (M.tensorIdIso _ _) ≪≫ M.tensorIdIso _ _) _ ≪≫ λ_ _))

def wrinkleDual (β : 𝟙 P.right ⟶ 𝟙 P.right) : 𝟙 P.left ⟶ 𝟙 P.left :=
  P.cuspLeft.inv ≫ P.leftMateIdIso.inv ≫ P.leftMate₂ P β ≫ P.leftMateIdIso.hom ≫ P.cuspLeft.hom

end MonoidalBicategory.DualPair

end CategoryTheory.Bicategory
