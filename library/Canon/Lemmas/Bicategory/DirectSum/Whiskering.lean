/-
Direct sums of 1-morphisms and composition, in a bicategory with additive whiskering.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums of 1-morphisms and composition

In a preadditive category a direct sum of two objects is a binary bicone with
`CategoryTheory.Limits.BinaryBicone.IsBilimit`.  This file transports such a direct sum along
isomorphisms of the summands and along an additive functor, and shows that in a bicategory whose
whiskerings are additive, composition with a 1-morphism on either side preserves zero
1-morphisms and direct sums of 1-morphisms.  The additivity of the whiskerings is taken as an
explicit hypothesis, so that the results apply to any formulation of a locally additive
2-category.

## Main definitions and results

* `CategoryTheory.binaryBiconeOfIso`, `CategoryTheory.binaryBiconeOfIsoIsBilimit`: a direct sum
  of `P` and `Q` is a direct sum of any objects isomorphic to them.
* `CategoryTheory.binaryBiconeOfIsZero`, `CategoryTheory.binaryBiconeOfIsZeroIsBilimit`: a zero
  object is a direct sum of two zero objects.
* `CategoryTheory.mapBinaryBiconeIsBilimit`: an additive functor carries a direct sum to a direct
  sum.
* `CategoryTheory.Bicategory.isZero_comp_right_of_add`,
  `CategoryTheory.Bicategory.isZero_comp_left_of_add`: a composite with a zero 1-morphism is
  a zero 1-morphism.
* `CategoryTheory.Bicategory.whiskerLeftBiprodIso`,
  `CategoryTheory.Bicategory.biprodWhiskerRightIso`: composition distributes over direct sums of
  1-morphisms.
-/

namespace CategoryTheory

open Limits

universe w v u v' u'

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A binary bicone on `P` and `Q` gives one on any two objects isomorphic to `P` and `Q`, with
the same point. -/
def binaryBiconeOfIso {P Q P' Q' : C} (c : BinaryBicone P Q) (eP : P ≅ P') (eQ : Q ≅ Q') :
    BinaryBicone P' Q' where
  pt := c.pt
  fst := c.fst ≫ eP.hom
  snd := c.snd ≫ eQ.hom
  inl := eP.inv ≫ c.inl
  inr := eQ.inv ≫ c.inr
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp

/-- A direct sum of `P` and `Q` is a direct sum of any two objects isomorphic to `P` and `Q`. -/
def binaryBiconeOfIsoIsBilimit {P Q P' Q' : C} {c : BinaryBicone P Q} (hc : c.IsBilimit)
    (eP : P ≅ P') (eQ : Q ≅ Q') : (binaryBiconeOfIso c eP eQ).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change (c.fst ≫ eP.hom) ≫ (eP.inv ≫ c.inl) + (c.snd ≫ eQ.hom) ≫ (eQ.inv ≫ c.inr) = 𝟙 c.pt
    rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsBilimit.binary_total hc)

/-- The binary bicone on two zero objects whose point is a third zero object, with all
projections and inclusions zero. -/
def binaryBiconeOfIsZero {P Q R : C} (hP : IsZero P) (hQ : IsZero Q) : BinaryBicone P Q where
  pt := R
  fst := 0
  snd := 0
  inl := 0
  inr := 0
  inl_fst := hP.eq_of_src _ _
  inl_snd := zero_comp
  inr_fst := zero_comp
  inr_snd := hQ.eq_of_src _ _

/-- A zero object is a direct sum of any two zero objects. -/
def binaryBiconeOfIsZeroIsBilimit {P Q R : C} (hP : IsZero P) (hQ : IsZero Q) (hR : IsZero R) :
    (binaryBiconeOfIsZero (R := R) hP hQ).IsBilimit :=
  isBinaryBilimitOfTotal _ (hR.eq_of_src _ _)

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- An additive functor carries a direct sum of two objects to a direct sum of their images. -/
def mapBinaryBiconeIsBilimit (F : C ⥤ D) [F.Additive] {P Q : C} {c : BinaryBicone P Q}
    (hc : c.IsBilimit) : (F.mapBinaryBicone c).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change F.map c.fst ≫ F.map c.inl + F.map c.snd ≫ F.map c.inr = 𝟙 (F.obj c.pt)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, IsBilimit.binary_total hc, F.map_id])

end Preadditive

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Left

variable (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
  f ◁ (η + θ) = f ◁ η + f ◁ θ)

include hl

/-- If whiskering on the left is additive, it carries the zero 2-morphism to zero. -/
theorem whiskerLeft_zero_of_add {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := hl f (0 : g ⟶ h) 0
  rwa [add_zero, left_eq_add] at this

/-- If whiskering on the left is additive, a composite `f ≫ g` with `g` a zero 1-morphism is a
zero 1-morphism. -/
theorem isZero_comp_right_of_add {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero g).1 hg,
    whiskerLeft_zero_of_add hl]

/-- If whiskering on the left is additive, composition with `f` before carries a binary bicone
on `P` and `Q` to one on `f ≫ P` and `f ≫ Q`. -/
def whiskerLeftBinaryBicone {a b c : B} (f : a ⟶ b) {P Q : b ⟶ c} (t : BinaryBicone P Q) :
    BinaryBicone (f ≫ P) (f ≫ Q) where
  pt := f ≫ t.pt
  fst := f ◁ t.fst
  snd := f ◁ t.snd
  inl := f ◁ t.inl
  inr := f ◁ t.inr
  inl_fst := by rw [← whiskerLeft_comp, t.inl_fst, whiskerLeft_id]
  inl_snd := by rw [← whiskerLeft_comp, t.inl_snd, whiskerLeft_zero_of_add hl]
  inr_fst := by rw [← whiskerLeft_comp, t.inr_fst, whiskerLeft_zero_of_add hl]
  inr_snd := by rw [← whiskerLeft_comp, t.inr_snd, whiskerLeft_id]

/-- If whiskering on the left is additive, composition with `f` before carries a direct sum of
`P` and `Q` to a direct sum of `f ≫ P` and `f ≫ Q`. -/
def whiskerLeftBinaryBiconeIsBilimit {a b c : B} (f : a ⟶ b) {P Q : b ⟶ c}
    {t : BinaryBicone P Q} (ht : t.IsBilimit) : (whiskerLeftBinaryBicone hl f t).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change f ◁ t.fst ≫ f ◁ t.inl + f ◁ t.snd ≫ f ◁ t.inr = 𝟙 (f ≫ t.pt)
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← hl, IsBilimit.binary_total ht, whiskerLeft_id])

/-- If whiskering on the left is additive, composition distributes over direct sums of
1-morphisms on the right: `f ≫ (P ⊞ Q) ≅ (f ≫ P) ⊞ (f ≫ Q)`. -/
noncomputable def whiskerLeftBiprodIso {a b c : B} (f : a ⟶ b) (P Q : b ⟶ c)
    [HasBinaryBiproduct P Q] [HasBinaryBiproduct (f ≫ P) (f ≫ Q)] :
    f ≫ (P ⊞ Q) ≅ (f ≫ P) ⊞ (f ≫ Q) :=
  biprod.uniqueUpToIso _ _
    (whiskerLeftBinaryBiconeIsBilimit hl f (BinaryBiproduct.isBilimit P Q))

end Left

section Right

variable (hr : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
  (η + θ) ▷ h = η ▷ h + θ ▷ h)

include hr

/-- If whiskering on the right is additive, it carries the zero 2-morphism to zero. -/
theorem zero_whiskerRight_of_add {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  have := hr (0 : f ⟶ g) 0 h
  rwa [add_zero, left_eq_add] at this

/-- If whiskering on the right is additive, a composite `f ≫ g` with `f` a zero 1-morphism is a
zero 1-morphism. -/
theorem isZero_comp_left_of_add {a b c : B} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero f).1 hf,
    zero_whiskerRight_of_add hr]

/-- If whiskering on the right is additive, composition with `h` after carries a binary bicone
on `P` and `Q` to one on `P ≫ h` and `Q ≫ h`. -/
def whiskerRightBinaryBicone {a b c : B} {P Q : a ⟶ b} (t : BinaryBicone P Q) (h : b ⟶ c) :
    BinaryBicone (P ≫ h) (Q ≫ h) where
  pt := t.pt ≫ h
  fst := t.fst ▷ h
  snd := t.snd ▷ h
  inl := t.inl ▷ h
  inr := t.inr ▷ h
  inl_fst := by rw [← comp_whiskerRight, t.inl_fst, id_whiskerRight]
  inl_snd := by rw [← comp_whiskerRight, t.inl_snd, zero_whiskerRight_of_add hr]
  inr_fst := by rw [← comp_whiskerRight, t.inr_fst, zero_whiskerRight_of_add hr]
  inr_snd := by rw [← comp_whiskerRight, t.inr_snd, id_whiskerRight]

/-- If whiskering on the right is additive, composition with `h` after carries a direct sum of
`P` and `Q` to a direct sum of `P ≫ h` and `Q ≫ h`. -/
def whiskerRightBinaryBiconeIsBilimit {a b c : B} {P Q : a ⟶ b} {t : BinaryBicone P Q}
    (ht : t.IsBilimit) (h : b ⟶ c) : (whiskerRightBinaryBicone hr t h).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    change t.fst ▷ h ≫ t.inl ▷ h + t.snd ▷ h ≫ t.inr ▷ h = 𝟙 (t.pt ≫ h)
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← hr, IsBilimit.binary_total ht, id_whiskerRight])

/-- If whiskering on the right is additive, composition distributes over direct sums of
1-morphisms on the left: `(P ⊞ Q) ≫ h ≅ (P ≫ h) ⊞ (Q ≫ h)`. -/
noncomputable def biprodWhiskerRightIso {a b c : B} (P Q : a ⟶ b) (h : b ⟶ c)
    [HasBinaryBiproduct P Q] [HasBinaryBiproduct (P ≫ h) (Q ≫ h)] :
    (P ⊞ Q) ≫ h ≅ (P ≫ h) ⊞ (Q ≫ h) :=
  biprod.uniqueUpToIso _ _
    (whiskerRightBinaryBiconeIsBilimit hr (BinaryBiproduct.isBilimit P Q) h)

end Right

end Bicategory

end CategoryTheory
