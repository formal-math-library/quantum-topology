import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Linear bicategories and horizontal composition

* `CategoryTheory.bicategoryLinear_iff_bilinear`: a bicategory with linear categories of
  1-morphisms is linear exactly when the horizontal composition of 2-morphisms is bilinear.
-/

open CategoryTheory.Bicategory

namespace CategoryTheory

/-- A bicategory whose categories of 1-morphisms are `k`-linear is `k`-linear exactly when the
horizontal composition of 2-morphisms is `k`-bilinear. -/
theorem bicategoryLinear_iff_bilinear {k B : Type*} [CommRing k] [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] :
    BicategoryLinear k B ↔ ∀ (a b c : B) (f g : a ⟶ b) (f' g' : b ⟶ c),
      ∃ β : (f ⟶ g) →ₗ[k] (f' ⟶ g') →ₗ[k] (f ≫ f' ⟶ g ≫ g'), ∀ η θ, β η θ = η ▷ f' ≫ g ◁ θ := by
  refine ⟨fun h a b c f g f' g' => ⟨LinearMap.mk₂ k (fun η θ => η ▷ f' ≫ g ◁ θ) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩, fun h => ⟨fun {a b c} f g g' η θ => ?_, fun {a b c} f g g' r η => ?_,
      fun {a b c} f g η θ f' => ?_, fun {a b c} f g r η f' => ?_⟩⟩
  · simp [h.add_whiskerRight]
  · simp [h.smul_whiskerRight]
  · simp [h.whiskerLeft_add]
  · simp [h.whiskerLeft_smul]
  · obtain ⟨β, hβ⟩ := h a b c f f g g'
    simpa [hβ] using (β (𝟙 f)).map_add η θ
  · obtain ⟨β, hβ⟩ := h a b c f f g g'
    simpa [hβ] using (β (𝟙 f)).map_smul r η
  · obtain ⟨β, hβ⟩ := h a b c f g f' f'
    simpa only [hβ, whiskerLeft_id, Category.comp_id] using β.map_add₂ η θ (𝟙 f')
  · obtain ⟨β, hβ⟩ := h a b c f g f' f'
    simpa only [hβ, whiskerLeft_id, Category.comp_id] using β.map_smul₂ r η (𝟙 f')

end CategoryTheory
