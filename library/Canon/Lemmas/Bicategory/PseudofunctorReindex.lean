/-
A pseudofunctor with other, isomorphic, images of its 1-morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Changing the images of 1-morphisms

Given isomorphisms from the images of the 1-morphisms under a pseudofunctor to other 1-morphisms,
these other 1-morphisms are again the images under a pseudofunctor.

## Main definitions

* `CategoryTheory.Pseudofunctor.reindexMaps`: the pseudofunctor with the new images.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {Y : Type u₂} [Bicategory.{w₂, v₂} Y]

/-- Changes of the outer factors of a triple composite cancel. -/
theorem reindexMaps_cancel {a b c d : Y} {p p' : a ⟶ b} (u : p ≅ p') (q : b ⟶ c) {r r' : c ⟶ d}
    (w : r ≅ r') {t : a ⟶ d} (k : p ≫ q ≫ r ⟶ t) :
    p ◁ q ◁ w.hom ≫ (α_ p q r').inv ≫ u.hom ▷ q ▷ r' ≫ (α_ p' q r').hom ≫
      p' ◁ q ◁ w.inv ≫ (α_ p' q r).inv ≫ u.inv ▷ q ▷ r ≫ (α_ p q r).hom ≫ k = k :=
  calc _ = p ◁ (q ◁ w.hom) ≫ u.hom ▷ (q ≫ r') ≫ p' ◁ (q ◁ w.inv) ≫ u.inv ▷ (q ≫ r) ≫ k := by
        simp
    _ = _ := by
        rw [whisker_exchange_assoc]
        simp

/-- A pseudofunctor with other, isomorphic, images of the 1-morphisms. -/
@[simps obj map map₂]
def reindexMaps (T : X ⥤ᵖ Y) (g : ∀ {a b : X}, (a ⟶ b) → (T.obj a ⟶ T.obj b))
    (e : ∀ {a b : X} (f : a ⟶ b), T.map f ≅ g f) : X ⥤ᵖ Y where
  obj := T.obj
  map := g
  map₂ {_ _ f f'} η := (e f).inv ≫ T.map₂ η ≫ (e f').hom
  mapId a := (e (𝟙 a)).symm ≪≫ T.mapId a
  mapComp f f' := (e (f ≫ f')).symm ≪≫ T.mapComp f f' ≪≫
    whiskerRightIso (e f) _ ≪≫ whiskerLeftIso _ (e f')
  map₂_id := by intros; simp
  map₂_comp := by intros; simp
  map₂_whisker_left := by intros; simp [T.map₂_whisker_left, whisker_exchange_assoc]
  map₂_whisker_right := by intros; simp [T.map₂_whisker_right, whisker_exchange_assoc]
  map₂_associator := by
    intro a b c d f₁ f₂ f₃
    simp [T.map₂_associator, whisker_exchange_assoc]
    erw [reindexMaps_cancel (e f₁) (T.map f₂) (e f₃)]
  map₂_left_unitor := by intros; simp [T.map₂_left_unitor, whisker_exchange_assoc]
  map₂_right_unitor := by intros; simp [T.map₂_right_unitor]; rw [← whisker_exchange_assoc]; simp

end CategoryTheory.Pseudofunctor
