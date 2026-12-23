import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Cones that receive no maps

## Main result

* `CategoryTheory.ObjectProperty.rightOrthogonal_of_bijective`: if composition with `X ⟶ Y` is
  bijective on the maps from the objects of a class, then the cone receives no maps from these.
-/

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If composition with `f` is bijective on the maps from the objects of a class that is stable
under shifts, then there are no maps from these to the cone of `f`. -/
theorem rightOrthogonal_of_bijective {P : ObjectProperty C} [P.IsStableUnderShift ℤ] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (hf : ∀ W, P W → Function.Bijective fun u : W ⟶ X => u ≫ f) : P.rightOrthogonal Z := by
  intro W u hW
  let e : (W⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ W := (shiftEquiv C (1 : ℤ)).counitIso.app W
  obtain ⟨v, hv⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.hom ≫ u ≫ h)
  have h₀ : v ≫ f = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
    have h₁ : h ≫ f⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [Functor.map_comp, hv, Category.assoc, Category.assoc, h₁, comp_zero, comp_zero,
      Functor.map_zero])
  have hv₀ : v = 0 := (hf _ (P.le_shift (-1) W hW)).1 (h₀.trans zero_comp.symm)
  rw [hv₀, Functor.map_zero] at hv
  obtain ⟨w, rfl⟩ := Triangle.coyoneda_exact₃ _ hT u (zero_of_epi_comp e.hom hv.symm)
  obtain ⟨w, rfl⟩ := (hf W hW).2 w
  have h₁ : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) h₁).trans comp_zero)

end CategoryTheory.ObjectProperty
