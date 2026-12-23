import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.Retract

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `X` is transparent exactly when `c_{X,Y}` is the inverse of `c_{Y,X}` for every `Y`.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_iff_hom_eq_inv {X : C} :
    IsTransparent X ↔ ∀ Y : C, (β_ X Y).hom = (β_ Y X).inv :=
  forall_congr' fun Y => Iso.comp_hom_eq_id (β_ Y X)

/-- `X` is transparent exactly when `c_{X,Y} ∘ c_{Y,X} = id_{Y ⊗ X}` for every `Y` (the double
braiding taken in the other order).
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_iff_swap {X : C} :
    IsTransparent X ↔ ∀ Y : C, (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) :=
  isTransparent_iff_hom_eq_inv.trans (forall_congr' fun Y => (Iso.hom_comp_eq_id (β_ Y X)).symm)

/-- A retract of a transparent object is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_of_retract {X X' : C} (h : Retract X' X) (hX : IsTransparent X) :
    IsTransparent X' := fun Y => by
  calc (β_ X' Y).hom ≫ (β_ Y X').hom
      = (β_ X' Y).hom ≫ (β_ Y X').hom ≫ (h.i ≫ h.r) ▷ Y := by
        rw [h.retract, id_whiskerRight, Category.comp_id]
    _ = h.i ▷ Y ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ h.r ▷ Y := by
        rw [comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc,
          braiding_naturality_right_assoc]
    _ = 𝟙 (X' ⊗ Y) := by
        rw [hX Y, Category.id_comp, ← comp_whiskerRight, h.retract, id_whiskerRight]

/-- An object isomorphic to a transparent object is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_of_iso {X X' : C} (e : X ≅ X') (hX : IsTransparent X) :
    IsTransparent X' :=
  isTransparent_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hX

/-- Transparency is invariant under isomorphism.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_iff_of_iso {X X' : C} (e : X ≅ X') :
    IsTransparent X ↔ IsTransparent X' :=
  ⟨isTransparent_of_iso e, isTransparent_of_iso e.symm⟩

/-- The Müger centre is closed under isomorphisms.
Catalogue: qt-def-m-ger-center. -/
theorem mugerCenter_isClosedUnderIsomorphisms :
    (mugerCenter C).IsClosedUnderIsomorphisms :=
  ⟨fun e hX => isTransparent_of_iso e hX⟩

section Additive

variable [Preadditive C] [MonoidalPreadditive C]

/-- If the identity of `B` is a finite sum `∑ pⱼ ≫ iⱼ` of maps factoring through transparent
objects `Xⱼ`, then `B` is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_of_sum_eq_id {B : C} {J : Type w} (s : Finset J) {X : J → C}
    (p : ∀ j, B ⟶ X j) (i : ∀ j, X j ⟶ B) (hs : ∑ j ∈ s, p j ≫ i j = 𝟙 B)
    (hX : ∀ j ∈ s, IsTransparent (X j)) : IsTransparent B := fun Y => by
  calc (β_ B Y).hom ≫ (β_ Y B).hom
      = (∑ j ∈ s, p j ≫ i j) ▷ Y ≫ (β_ B Y).hom ≫ (β_ Y B).hom := by
        rw [hs, id_whiskerRight, Category.id_comp]
    _ = ∑ j ∈ s, p j ▷ Y ≫ i j ▷ Y ≫ (β_ B Y).hom ≫ (β_ Y B).hom := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by rw [comp_whiskerRight, Category.assoc]
    _ = ∑ j ∈ s, p j ▷ Y ≫ i j ▷ Y := Finset.sum_congr rfl fun j hj => by
        rw [braiding_naturality_left_assoc, braiding_naturality_right,
          ← Category.assoc (β_ (X j) Y).hom, hX j hj Y, Category.id_comp]
    _ = 𝟙 (B ⊗ Y) := by
        rw [← id_whiskerRight, ← hs, sum_whiskerRight]
        exact Finset.sum_congr rfl fun j _ => (comp_whiskerRight _ _ _).symm

/-- The biproduct `X ⊞ X'` of two transparent objects is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_biprod {X X' : C} [HasBinaryBiproduct X X'] (hX : IsTransparent X)
    (hX' : IsTransparent X') : IsTransparent (X ⊞ X') := fun Y => by
  have hB : ∀ {Z : C} (p : X ⊞ X' ⟶ Z) (i : Z ⟶ X ⊞ X'), IsTransparent Z →
      (p ≫ i) ▷ Y ≫ (β_ (X ⊞ X') Y).hom ≫ (β_ Y (X ⊞ X')).hom = (p ≫ i) ▷ Y := by
    intro Z p i hZ
    rw [comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc,
      braiding_naturality_right, ← Category.assoc (β_ Z Y).hom, hZ Y, Category.id_comp]
  calc (β_ (X ⊞ X') Y).hom ≫ (β_ Y (X ⊞ X')).hom
      = (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ▷ Y ≫ (β_ (X ⊞ X') Y).hom ≫
          (β_ Y (X ⊞ X')).hom := by
        rw [biprod.total, id_whiskerRight, Category.id_comp]
    _ = 𝟙 ((X ⊞ X') ⊗ Y) := by
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hB _ _ hX, hB _ _ hX',
          ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]

/-- A finite biproduct `⨁ f` of transparent objects is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_biproduct {J : Type w} [Fintype J] (f : J → C) [HasBiproduct f]
    (hf : ∀ j, IsTransparent (f j)) : IsTransparent (⨁ f) :=
  isTransparent_of_sum_eq_id Finset.univ (biproduct.π f) (biproduct.ι f)
    (IsBilimit.total (biproduct.isBilimit f)) fun j _ => hf j

end Additive

section Duals

/-- The double braiding of the unit with any object is trivial (in both orders). -/
theorem braiding_tensorUnit_comp (Y : C) :
    (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = 𝟙 _ ∧
      (β_ Y (𝟙_ C)).hom ≫ (β_ (𝟙_ C) Y).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, and_self]

/-- If `X` is transparent and `(X, D)` is an exact pairing (`D` a right dual of `X`), then `D` is
transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_of_exactPairing {X D : C} [ExactPairing X D] (hX : IsTransparent X) :
    IsTransparent D := fun Y => by
  have h1 : η_ X D ▷ Y ≫ (β_ (X ⊗ D) Y).hom ≫ (β_ Y (X ⊗ D)).hom = η_ X D ▷ Y := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right, ← Category.assoc,
      (braiding_tensorUnit_comp Y).1, Category.id_comp]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom] at h1
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h1
  rw [← comp_whiskerRight_assoc, hX Y, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc] at h1
  have key : η_ X D ▷ Y ≫ (α_ X D Y).hom ≫ X ◁ ((β_ D Y).hom ≫ (β_ Y D).hom) =
      η_ X D ▷ Y ≫ (α_ X D Y).hom := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp] using
      h1 =≫ (α_ X D Y).hom
  apply (tensorLeftHomEquiv Y X D (D ⊗ Y)).injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [key, whiskerLeft_id, Category.comp_id]

/-- If `X` is transparent and `(D, X)` is an exact pairing (`D` a left dual of `X`), then `D` is
transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_of_exactPairing' {X D : C} [ExactPairing D X] (hX : IsTransparent X) :
    IsTransparent D := by
  rw [isTransparent_iff_swap] at hX ⊢
  intro Y
  have h1 : Y ◁ η_ D X ≫ (β_ Y (D ⊗ X)).hom ≫ (β_ (D ⊗ X) Y).hom = Y ◁ η_ D X := by
    rw [braiding_naturality_right_assoc, braiding_naturality_left, ← Category.assoc,
      (braiding_tensorUnit_comp Y).2, Category.id_comp]
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom] at h1
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h1
  rw [← whiskerLeft_comp_assoc, hX Y, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc] at h1
  have key : Y ◁ η_ D X ≫ (α_ Y D X).inv ≫ ((β_ Y D).hom ≫ (β_ D Y).hom) ▷ X =
      Y ◁ η_ D X ≫ (α_ Y D X).inv := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, comp_whiskerRight] using
      h1 =≫ (α_ Y D X).inv
  apply (tensorRightHomEquiv Y D X (Y ⊗ D)).injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  rw [key, id_whiskerRight, Category.comp_id]

/-- The right dual `Xᘁ` of a transparent object is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_rightDual [RightRigidCategory C] {X : C} (hX : IsTransparent X) :
    IsTransparent Xᘁ :=
  isTransparent_of_exactPairing hX

/-- The left dual `ᘁX` of a transparent object is transparent.
Catalogue: qt-def-m-ger-center. -/
theorem isTransparent_leftDual [LeftRigidCategory C] {X : C} (hX : IsTransparent X) :
    IsTransparent (ᘁX) :=
  isTransparent_of_exactPairing' hX

end Duals

end BraidedCategory

end CategoryTheory
