/-
Isofibrations of categories.
-/
import Mathlib.CategoryTheory.EqToHom

/-!
# Isofibrations

A functor is an isofibration when isomorphisms of the target lift along it. Isofibrations compose.

## Main definitions

* `FieldTheoryResults.IsIsofibration`: isofibrations.
-/

namespace FieldTheoryResults

open CategoryTheory

/-- A functor is an isofibration when every isomorphism out of the image of an object lifts to an
isomorphism out of the object.

See more: standard textbooks -/
class IsIsofibration {A B : Type*} [Category A] [Category B] (F : A ⥤ B) : Prop where
  /-- Isomorphisms lift. -/
  exists_lift : ∀ (x : A) {y : B} (e : F.obj x ≅ y),
    ∃ (x' : A) (e' : x ≅ x') (h : F.obj x' = y), F.map e'.hom ≫ eqToHom h = e.hom

/-- A composite of isofibrations is an isofibration. -/
instance {A B C : Type*} [Category A] [Category B] [Category C] (F : A ⥤ B) (G : B ⥤ C)
    [IsIsofibration F] [IsIsofibration G] : IsIsofibration (F ⋙ G) where
  exists_lift x z e := by
    obtain ⟨y, e₁, h₁, w₁⟩ := IsIsofibration.exists_lift (F := G) (F.obj x) e
    obtain ⟨x', e₂, h₂, w₂⟩ := IsIsofibration.exists_lift (F := F) x e₁
    subst h₁ h₂
    refine ⟨x', e₂, rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id] at w₁ w₂
    simp [w₂, w₁]

end FieldTheoryResults
