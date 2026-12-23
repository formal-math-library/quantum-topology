/-
Functors that respect the structure of a braided monoidal category strictly.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Strict braided functors

A functor that carries the unit, tensor products, associators, unitors and braidings to those of
the target is a braided monoidal functor, with identities as comparison maps.

## Main definitions

* `CategoryTheory.Functor.Braided.ofStrict`: the structure.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

/-- Morphisms that are equal up to equalities of their ends differ by these equalities. -/
theorem eqToHom_comp_of_heq {C : Type*} [Category* C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hX : X' = X) (hY : Y' = Y) (h : HEq f g) : eqToHom hX ≫ f = g ≫ eqToHom hY := by
  subst hX hY
  simp [eq_of_heq h]

variable {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [BraidedCategory D]

/-- A functor that respects the unit, tensor products and the structure isomorphisms strictly is
braided monoidal, with identities as comparison maps. -/
abbrev Braided.ofStrict (F : C ⥤ D) (hε : 𝟙_ D = F.obj (𝟙_ C))
    (hμ : ∀ X Y, F.obj X ⊗ F.obj Y = F.obj (X ⊗ Y))
    (hmap : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'), HEq (F.map (f ⊗ₘ g)) (F.map f ⊗ₘ F.map g))
    (hα : ∀ X Y Z, HEq (F.map (α_ X Y Z).hom) (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom)
    (hl : ∀ X, HEq (F.map (λ_ X).hom) (λ_ (F.obj X)).hom)
    (hr : ∀ X, HEq (F.map (ρ_ X).hom) (ρ_ (F.obj X)).hom)
    (hβ : ∀ X Y, HEq (F.map (β_ X Y).hom) (β_ (F.obj X) (F.obj Y)).hom) : F.Braided where
  toMonoidal := CoreMonoidal.toMonoidal
    { εIso := eqToIso hε
      μIso X Y := eqToIso (hμ X Y)
      μIso_hom_natural_left f Z := by
        have h := hmap f (𝟙 Z)
        rw [tensorHom_id, F.map_id, tensorHom_id] at h
        exact (eqToHom_comp_of_heq (hμ _ _) (hμ _ _) h).symm
      μIso_hom_natural_right X f := by
        have h := hmap (𝟙 X) f
        rw [id_tensorHom, F.map_id, id_tensorHom] at h
        exact (eqToHom_comp_of_heq (hμ _ _) (hμ _ _) h).symm
      associativity X Y Z := by
        have h := eqToHom_comp_of_heq (by rw [hμ, hμ]) (by rw [hμ, hμ]) (hα X Y Z)
        simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
          eqToHom_trans_assoc, h]
      left_unitality X := by
        have h := eqToHom_comp_of_heq (by rw [← hμ, ← hε]) rfl (hl X)
        simp only [eqToIso.hom, eqToHom_whiskerRight, eqToHom_trans_assoc, h, eqToHom_refl,
          Category.comp_id]
      right_unitality X := by
        have h := eqToHom_comp_of_heq (by rw [← hμ, ← hε]) rfl (hr X)
        simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_trans_assoc, h, eqToHom_refl,
          Category.comp_id] }
  braided X Y := eqToHom_comp_of_heq (hμ X Y) (hμ Y X) (hβ X Y)

end CategoryTheory.Functor
