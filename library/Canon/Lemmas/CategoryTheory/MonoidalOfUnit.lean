/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Products.Basic

/-!
# Monoidal categories from an associative product and an idempotent unit

A product with a natural associator satisfying the pentagon and an object `E` whose two products
`E ⊗ -` and `- ⊗ E` are isomorphic to the identity functor make the category monoidal: the unitors
are the ones that the isomorphism `E ⊗ E ≅ E` cancels to, and the triangle follows.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `CategoryTheory.exists_monoidalCategory_of_unit`: the monoidal structure.
-/

universe v u

namespace CategoryTheory.MonoidalOfUnit

variable {C : Type u} [Category.{v} C] (T : C × C ⥤ C)

/-- The product of two maps. -/
abbrev tmap {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') : T.obj (X, Y) ⟶ T.obj (X', Y') :=
  T.map (Prod.mkHom f g)

variable {T}

theorem tmap_id (X Y : C) : tmap T (𝟙 X) (𝟙 Y) = 𝟙 (T.obj (X, Y)) :=
  T.map_id (X, Y)

theorem tmap_comp {X X' X'' Y Y' Y'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : tmap T f g ≫ tmap T f' g' = tmap T (f ≫ f') (g ≫ g') :=
  (T.map_comp _ _).symm

@[reassoc]
theorem tmap_comp_left {X X' X'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : C) :
    tmap T (f ≫ f') (𝟙 Y) = tmap T f (𝟙 Y) ≫ tmap T f' (𝟙 Y) := by
  rw [tmap_comp, Category.comp_id]

@[reassoc]
theorem tmap_comp_right (X : C) {Y Y' Y'' : C} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tmap T (𝟙 X) (g ≫ g') = tmap T (𝟙 X) g ≫ tmap T (𝟙 X) g' := by
  rw [tmap_comp, Category.comp_id]

variable (α : ∀ X Y Z : C, T.obj ((T.obj (X, Y)), Z) ≅ T.obj (X, (T.obj (Y, Z))))
  (hα : ∀ {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z'),
    tmap T (tmap T f g) k ≫ (α X' Y' Z').hom = (α X Y Z).hom ≫ tmap T f (tmap T g k))
  (hpentagon : ∀ W X Y Z : C, tmap T (α W X Y).hom (𝟙 Z) ≫ (α W (T.obj (X, Y)) Z).hom ≫
      tmap T (𝟙 W) (α X Y Z).hom = (α (T.obj (W, X)) Y Z).hom ≫ (α W X (T.obj (Y, Z))).hom)
  {E : C} (i : T.obj (E, E) ≅ E) (hl : (Prod.sectR E C ⋙ T).FullyFaithful)
  (hr : (Prod.sectL C E ⋙ T).FullyFaithful)

/-- The left unitor: the isomorphism whose product with `E` is `i`. -/
noncomputable def leftUnitor (X : C) : T.obj (E, X) ≅ X :=
  hl.preimageIso ((α E E X).symm ≪≫ T.mapIso (Iso.prod i (Iso.refl X)))

/-- The right unitor: the isomorphism whose product with `E` is `i`. -/
noncomputable def rightUnitor (X : C) : T.obj (X, E) ≅ X :=
  hr.preimageIso (α X E E ≪≫ T.mapIso (Iso.prod (Iso.refl X) i))

theorem tmap_leftUnitor (X : C) :
    tmap T (𝟙 E) (leftUnitor α i hl X).hom = (α E E X).inv ≫ tmap T i.hom (𝟙 X) :=
  hl.map_preimage _

theorem tmap_rightUnitor (X : C) :
    tmap T (rightUnitor α i hr X).hom (𝟙 E) = (α X E E).hom ≫ tmap T (𝟙 X) i.hom :=
  hr.map_preimage _

include hα in
theorem leftUnitor_naturality {X Y : C} (f : X ⟶ Y) :
    tmap T (𝟙 E) f ≫ (leftUnitor α i hl Y).hom = (leftUnitor α i hl X).hom ≫ f := by
  apply hl.map_injective
  show tmap T (𝟙 E) (_ ≫ _) = tmap T (𝟙 E) (_ ≫ _)
  rw [tmap_comp_right, tmap_comp_right, tmap_leftUnitor, tmap_leftUnitor]
  have h : tmap T (𝟙 E) (tmap T (𝟙 E) f) ≫ (α E E Y).inv =
      (α E E X).inv ≫ tmap T (tmap T (𝟙 E) (𝟙 E)) f := by
    rw [Iso.comp_inv_eq, Category.assoc, hα, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Category.assoc, tmap_id, tmap_comp, tmap_comp]
  simp

include hα in
theorem rightUnitor_naturality {X Y : C} (f : X ⟶ Y) :
    tmap T f (𝟙 E) ≫ (rightUnitor α i hr Y).hom = (rightUnitor α i hr X).hom ≫ f := by
  apply hr.map_injective
  show tmap T (_ ≫ _) (𝟙 E) = tmap T (_ ≫ _) (𝟙 E)
  rw [tmap_comp_left, tmap_comp_left, tmap_rightUnitor, tmap_rightUnitor, ← Category.assoc, hα,
    Category.assoc, Category.assoc, tmap_id, tmap_comp, tmap_comp]
  simp

include hα hpentagon in
/-- The triangle: both sides agree after the product with the middle unit is inserted. -/
theorem triangle (X Y : C) :
    (α X E Y).hom ≫ tmap T (𝟙 X) (leftUnitor α i hl Y).hom =
      tmap T (rightUnitor α i hr X).hom (𝟙 Y) := by
  have h : tmap T (rightUnitor α i hr X).hom (𝟙 (T.obj (E, Y))) =
      tmap T (𝟙 (T.obj (X, E))) (leftUnitor α i hl Y).hom ≫ (α X E Y).hom := by
    rw [← cancel_epi (α (T.obj (X, E)) E Y).hom, ← tmap_id, ← hα, tmap_rightUnitor,
      tmap_comp_left, Category.assoc, hα, ← tmap_id X E, hα, tmap_leftUnitor, tmap_comp_right]
    rw [← reassoc_of% hpentagon X E E Y, ← tmap_comp_right_assoc (T := T) X (α E E Y).hom,
      Iso.hom_inv_id, tmap_id, Category.id_comp]
  refine (cancel_epi (T.mapIso (Iso.prod (Iso.refl (T.obj (X, E))) (leftUnitor α i hl Y))).hom).1
    ?_
  show tmap T (𝟙 (T.obj (X, E))) (leftUnitor α i hl Y).hom ≫ _ = tmap T (𝟙 (T.obj (X, E))) _ ≫ _
  rw [← reassoc_of% h, tmap_comp, tmap_comp]
  simp

end CategoryTheory.MonoidalOfUnit

namespace CategoryTheory

open MonoidalOfUnit

variable {C : Type u} [Category.{v} C] {T : C × C ⥤ C}

/-- A product with an associator satisfying the pentagon and an object whose products with all
objects on both sides are naturally isomorphic to them make a monoidal category. -/
theorem exists_monoidalCategory_of_unit (α : ∀ X Y Z : C, T.obj (T.obj (X, Y), Z) ≅
      T.obj (X, T.obj (Y, Z)))
    (hα : ∀ {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z'),
      tmap T (tmap T f g) k ≫ (α X' Y' Z').hom = (α X Y Z).hom ≫ tmap T f (tmap T g k))
    (hpentagon : ∀ W X Y Z : C, tmap T (α W X Y).hom (𝟙 Z) ≫ (α W (T.obj (X, Y)) Z).hom ≫
        tmap T (𝟙 W) (α X Y Z).hom = (α (T.obj (W, X)) Y Z).hom ≫ (α W X (T.obj (Y, Z))).hom)
    (E : C) (l : Prod.sectR E C ⋙ T ≅ 𝟭 C) (r : Prod.sectL C E ⋙ T ≅ 𝟭 C) :
    ∃ M : MonoidalCategory C,
      Nonempty (@MonoidalCategory.tensor _ _ M ≅ T) ∧ Nonempty (M.tensorUnit ≅ E) := by
  have hl := (Functor.FullyFaithful.id C).ofIso l.symm
  have hr := (Functor.FullyFaithful.id C).ofIso r.symm
  let S : MonoidalCategoryStruct C :=
    { tensorObj := fun X Y => T.obj (X, Y)
      tensorHom := fun f g => tmap T f g
      whiskerLeft := fun X _ _ g => tmap T (𝟙 X) g
      whiskerRight := fun f Y => tmap T f (𝟙 Y)
      tensorUnit := E
      associator := α
      leftUnitor := leftUnitor α (l.app E) hl
      rightUnitor := rightUnitor α (l.app E) hr }
  let M : MonoidalCategory C :=
    @MonoidalCategory.ofTensorHom C _ S tmap_id (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun f₁ f₂ g₁ g₂ => tmap_comp f₁ g₁ f₂ g₂) hα
      (leftUnitor_naturality α hα _ hl) (rightUnitor_naturality α hα _ hr) hpentagon
      (triangle α hα hpentagon _ hl hr)
  exact ⟨M, ⟨NatIso.ofComponents (fun _ => Iso.refl _)
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)⟩, ⟨Iso.refl _⟩⟩

end CategoryTheory
