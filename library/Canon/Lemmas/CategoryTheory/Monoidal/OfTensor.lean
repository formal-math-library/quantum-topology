/-
Natural isomorphisms of monoidal functors that respect tensor products.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal natural isomorphisms

A natural isomorphism of monoidal functors that respects tensor products respects the units, because
an invertible idempotent is the identity.

* `TensorCat.unitCompatible_of_tensor`: it respects the units.
* `TensorCat.isMonoidal_of_tensor`: it is monoidal.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- An isomorphism of monoidal functors that respects the tensor structures respects the units. -/
theorem unitCompatible_of_tensor {A : Type*} [Category* A] [MonoidalCategory A] {B : Type*}
    [Category* B] [MonoidalCategory B] (F F' : A ⥤ B) [F.Monoidal] [F'.Monoidal] (τ : F ≅ F')
    (h : ∀ x y, μ F x y ≫ τ.hom.app (x ⊗ y) = (τ.hom.app x ⊗ₘ τ.hom.app y) ≫ μ F' x y) :
    ε F ≫ τ.hom.app (𝟙_ A) = ε F' := by
  set u := ε F ≫ τ.hom.app (𝟙_ A) ≫ Functor.OplaxMonoidal.η F'
  suffices hu : u = 𝟙 (𝟙_ B) by
    have hu' := congrArg (· ≫ ε F') hu
    simpa [u] using hu'
  have hl := h (𝟙_ A) (𝟙_ A)
  have hn := τ.hom.naturality (λ_ (𝟙_ A)).hom
  -- an invertible idempotent is the identity
  have huu : (u ⊗ₘ u) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ u := by
    have e : ∀ (H : A ⥤ B) [H.Monoidal],
        (ε H ⊗ₘ ε H) ≫ μ H (𝟙_ A) (𝟙_ A) ≫ H.map (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ B)).hom ≫ ε H := by
      intro H _
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
        leftUnitor_naturality]
    calc (u ⊗ₘ u) ≫ (λ_ (𝟙_ B)).hom
        = (u ⊗ₘ u) ≫ (ε F' ⊗ₘ ε F') ≫ μ F' _ _ ≫ F'.map (λ_ (𝟙_ A)).hom ≫
            Functor.OplaxMonoidal.η F' := by
          rw [reassoc_of% e F']; simp
      _ = (ε F ⊗ₘ ε F) ≫ (τ.hom.app _ ⊗ₘ τ.hom.app _) ≫ μ F' _ _ ≫ F'.map (λ_ (𝟙_ A)).hom ≫
            Functor.OplaxMonoidal.η F' := by
          simp only [u, ← Category.assoc, tensorHom_comp_tensorHom]
          simp
      _ = _ := by
          rw [← reassoc_of% hl, ← reassoc_of% hn, reassoc_of% e F]
  have : IsIso u := by dsimp [u]; infer_instance
  have hr : (u ⊗ₘ u) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ u ≫ u := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
      ← unitors_equal, leftUnitor_naturality_assoc]
  rw [hr, cancel_epi] at huu
  rwa [← cancel_epi u, Category.comp_id]

/-- A natural isomorphism of monoidal functors compatible with the tensor maps is monoidal. -/
theorem isMonoidal_of_tensor {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*}
    [Category* D] [MonoidalCategory D] {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal]
    (τ : F ≅ F')
    (h : ∀ X Y, μ F X Y ≫ τ.hom.app (X ⊗ Y) = (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ F' X Y) :
    NatTrans.IsMonoidal τ.hom where
  tensor := h
  unit := unitCompatible_of_tensor F F' τ h

end TensorCat
