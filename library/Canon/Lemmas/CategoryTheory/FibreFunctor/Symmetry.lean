import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetry of a category with a faithful monoidal functor to a symmetric category

For a faithful monoidal functor `F : C ⥤ D`, `D` symmetric, at most one braiding of `C` makes `F`
braided, such a braiding is symmetric, and there is one as soon as for all `A`, `B` some morphism
`A ⊗ B ⟶ B ⊗ A` becomes the symmetry of `D` and `F` reflects isomorphisms. This is how a fibre
functor determines the commutativity constraint.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Monoidal] [F.Faithful]

/-- Two braidings that `F` takes to the symmetry of `D` are equal. -/
theorem braidedCategory_eq (B₁ B₂ : BraidedCategory C)
    (h₁ : ∀ A B, μ F A B ≫ F.map (B₁.braiding A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A)
    (h₂ : ∀ A B, μ F A B ≫ F.map (B₂.braiding A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A) :
    B₁ = B₂ := by
  have h : B₁.braiding = B₂.braiding := by
    funext A B
    exact Iso.ext (F.map_injective ((cancel_epi (μ F A B)).1 ((h₁ A B).trans (h₂ A B).symm)))
  cases B₁
  cases B₂
  cases h
  rfl

/-- A braiding that `F` takes to the symmetry of `D` is a symmetry. -/
theorem symmetry_of_map_braiding [BraidedCategory C]
    (h : ∀ A B : C, μ F A B ≫ F.map (β_ A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A)
    (A B : C) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  refine F.map_injective ((cancel_epi (μ F A B)).1 ?_)
  rw [F.map_comp, reassoc_of% h A B, h B A, SymmetricCategory.symmetry_assoc, F.map_id,
    Category.comp_id]

/-- If every pair of objects has a morphism that `F` takes to the symmetry of `D`, then exactly
one braiding of `C` is taken to it, and it is a symmetry. -/
theorem existsUnique_symmetric_braiding [F.ReflectsIsomorphisms]
    (hswap : ∀ A B : C, ∃ s : A ⊗ B ⟶ B ⊗ A,
      μ F A B ≫ F.map s = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A) :
    (∃! S : BraidedCategory C, ∀ A B,
      μ F A B ≫ F.map (S.braiding A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A) ∧
    ∀ S : BraidedCategory C,
      (∀ A B, μ F A B ≫ F.map (S.braiding A B).hom = (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A) →
      ∀ A B, (S.braiding A B).hom ≫ (S.braiding B A).hom = 𝟙 (A ⊗ B) := by
  choose s hs using hswap
  have hiso : ∀ A B, IsIso (s A B) := fun A B => by
    have : IsIso (μ F A B ≫ F.map (s A B)) := by rw [hs]; infer_instance
    have : IsIso (F.map (s A B)) := IsIso.of_isIso_comp_left (μ F A B) _
    exact isIso_of_reflects_iso _ F
  refine ⟨⟨BraidedCategory.ofFaithful F (fun A B => @asIso _ _ _ _ (s A B) (hiso A B))
    (fun A B => hs A B), fun A B => hs A B, fun S hS => ?_⟩, fun S hS A B => ?_⟩
  · exact braidedCategory_eq F _ _ hS fun A B => hs A B
  · exact @symmetry_of_map_braiding _ _ _ _ _ _ _ F _ _ S hS A B

end CategoryTheory.FibreFunctor
