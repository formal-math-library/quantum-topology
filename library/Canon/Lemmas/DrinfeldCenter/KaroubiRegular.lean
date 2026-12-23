/-
Regularity of the morphisms of the Drinfeld centre descends from the Karoubi envelope.
-/
import Canon.Lemmas.CategoryTheory.KaroubiCenter
import Canon.TensorCat.DrinfeldCenter

/-!
# Regular morphisms of the Drinfeld centre and the Karoubi envelope

A morphism `φ` is regular when `φ ≫ ψ ≫ φ = φ` for some `ψ` in the opposite direction.  The
functor from the Drinfeld centre of a monoidal category `D` to the Drinfeld centre of its
Karoubi envelope is full and faithful, so a morphism of the centre of `D` is regular as soon
as its image is.

## Main result

* `TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_karoubi`: if every morphism of the Drinfeld
  centre of the Karoubi envelope of `D` is regular, so is every morphism of the Drinfeld centre
  of `D`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents

universe v u

namespace TensorCat.DrinfeldCenter

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- If every morphism of the Drinfeld centre of the Karoubi envelope of a monoidal category `D`
is regular, then every morphism `φ` of the Drinfeld centre of `D` is regular: `φ ≫ ψ ≫ φ = φ`
for some `ψ`. -/
theorem exists_comp_comp_eq_of_karoubi
    (hreg : letI := Karoubi.monoidalCategory (C := D)
      ∀ {A B : DrinfeldCenter (Karoubi D)} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ)
    {A B : DrinfeldCenter D} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  let _ := Karoubi.monoidalCategory (C := D)
  let F : DrinfeldCenter D ⥤ DrinfeldCenter (Karoubi D) := Karoubi.centerFunctor D
  have : F.Full := Karoubi.centerFunctor_full
  have : F.Faithful := Karoubi.centerFunctor_faithful
  obtain ⟨ψ', hψ'⟩ := hreg (F.map φ)
  obtain ⟨ψ, rfl⟩ := F.map_surjective ψ'
  refine ⟨ψ, F.map_injective ?_⟩
  rw [F.map_comp, F.map_comp]
  exact hψ'

end TensorCat.DrinfeldCenter
