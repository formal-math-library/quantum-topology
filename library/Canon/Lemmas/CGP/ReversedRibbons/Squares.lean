/-
Squares of morphisms over the images of a monoidal functor.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Squares over the images of a functor

Morphisms from the images of some objects under a monoidal functor `F` to other objects fit into
squares with the images of the structure morphisms of a monoidal category, of braidings and of
twists.

## Main results

* `CGP.ReversedRibbons.map_associator_comp`, `CGP.ReversedRibbons.map_braiding_comp`,
  `CGP.ReversedRibbons.map_twist_comp`: such squares.
* `CGP.ReversedRibbons.conj_comp`: composites of three morphisms.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.OplaxMonoidal (η δ)

namespace CGP.ReversedRibbons

section Functor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

/-- Inverse morphisms fit into the inverse square. -/
theorem map_inv_comp {A B : C} {A' B' : D} (f : A ≅ B) (f' : A' ≅ B') (a : F.obj A ⟶ A')
    (b : F.obj B ⟶ B') (h : F.map f.hom ≫ b = a ≫ f'.hom) : F.map f.inv ≫ a = b ≫ f'.inv := by
  rw [← cancel_epi (F.map f.hom), ← Category.assoc, ← F.map_comp, f.hom_inv_id, F.map_id,
    Category.id_comp, ← Category.assoc, h, Category.assoc, f'.hom_inv_id, Category.comp_id]

/-- A composite of three morphisms, the outer ones in commutative squares. -/
theorem conj_comp {A A₁ B B₁ : C} {A' A₁' B' B₁' : D} (f : A ⟶ B) {s : A₁ ⟶ A} {t : B ⟶ B₁}
    {s' : A₁' ⟶ A'} {t' : B' ⟶ B₁'} {a : F.obj A ≅ A'} {a₁ : F.obj A₁ ≅ A₁'} {b : F.obj B ≅ B'}
    {b₁ : F.obj B₁ ≅ B₁'} (hs : F.map s ≫ a.hom = a₁.hom ≫ s')
    (ht : F.map t ≫ b₁.hom = b.hom ≫ t') :
    s' ≫ (a.inv ≫ F.map f ≫ b.hom) ≫ t' = a₁.inv ≫ F.map (s ≫ f ≫ t) ≫ b₁.hom := by
  obtain rfl : s' = a₁.inv ≫ F.map s ≫ a.hom := by rw [hs, Iso.inv_hom_id_assoc]
  simp only [F.map_comp, Category.assoc, ht.symm, Iso.hom_inv_id_assoc]

/-- The images of twists. -/
theorem map_twist_comp {θ : 𝟭 C ≅ 𝟭 C} {θD : 𝟭 D ≅ 𝟭 D}
    (hθ : ∀ V, F.map (θ.hom.app V) = θD.hom.app (F.obj V)) {A : C} {A' : D} (a : F.obj A ⟶ A') :
    F.map (θ.hom.app A) ≫ a = a ≫ θD.hom.app A' := by
  rw [hθ]
  exact (θD.hom.naturality a).symm

end Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D)

section Monoidal

variable [F.Monoidal]

/-- The images of associators. -/
theorem map_associator_comp {A B E : C} {A' B' E' : D} (a : F.obj A ⟶ A') (b : F.obj B ⟶ B')
    (e : F.obj E ⟶ E') :
    F.map (α_ A B E).hom ≫ δ F A (B ⊗ E) ≫ (a ⊗ₘ (δ F B E ≫ (b ⊗ₘ e))) =
      (δ F (A ⊗ B) E ≫ ((δ F A B ≫ (a ⊗ₘ b)) ⊗ₘ e)) ≫ (α_ A' B' E').hom := by
  have h1 : a ⊗ₘ (δ F B E ≫ (b ⊗ₘ e)) = F.obj A ◁ δ F B E ≫ (a ⊗ₘ (b ⊗ₘ e)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (δ F A B ≫ (a ⊗ₘ b)) ⊗ₘ e = δ F A B ▷ F.obj E ≫ ((a ⊗ₘ b) ⊗ₘ e) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1, h2, Category.assoc, Category.assoc, associator_naturality,
    Functor.OplaxMonoidal.associativity_assoc]

/-- The images of left unitors. -/
theorem map_leftUnitor_comp {A : C} {A' : D} (a : F.obj A ⟶ A') :
    F.map (λ_ A).hom ≫ a = (δ F (𝟙_ C) A ≫ (η F ⊗ₘ a)) ≫ (λ_ A').hom := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]
  simp

/-- The images of right unitors. -/
theorem map_rightUnitor_comp {A : C} {A' : D} (a : F.obj A ⟶ A') :
    F.map (ρ_ A).hom ≫ a = (δ F A (𝟙_ C) ≫ (a ⊗ₘ η F)) ≫ (ρ_ A').hom := by
  rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality]
  simp

/-- The images of products. -/
theorem map_tensorHom_comp {A B A₁ B₁ : C} {A' B' A₁' B₁' : D} {f : A ⟶ A₁} {g : B ⟶ B₁}
    {f' : A' ⟶ A₁'} {g' : B' ⟶ B₁'} {a : F.obj A ⟶ A'} {b : F.obj B ⟶ B'} {a₁ : F.obj A₁ ⟶ A₁'}
    {b₁ : F.obj B₁ ⟶ B₁'} (hf : F.map f ≫ a₁ = a ≫ f') (hg : F.map g ≫ b₁ = b ≫ g') :
    F.map (f ⊗ₘ g) ≫ δ F A₁ B₁ ≫ (a₁ ⊗ₘ b₁) = (δ F A B ≫ (a ⊗ₘ b)) ≫ (f' ⊗ₘ g') := by
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, hf, hg, Category.assoc,
    tensorHom_comp_tensorHom]

end Monoidal

/-- The images of braidings. -/
theorem map_braiding_comp [BraidedCategory C] [BraidedCategory D] [F.Braided] {A B : C} {A' B' : D}
    (a : F.obj A ⟶ A') (b : F.obj B ⟶ B') :
    F.map (β_ A B).hom ≫ δ F B A ≫ (b ⊗ₘ a) = (δ F A B ≫ (a ⊗ₘ b)) ≫ (β_ A' B').hom := by
  simp only [Functor.map_braiding, Category.assoc, BraidedCategory.braiding_naturality,
    Functor.Monoidal.μ_δ_assoc]

end CGP.ReversedRibbons
