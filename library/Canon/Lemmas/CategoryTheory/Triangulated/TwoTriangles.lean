/-
Comparing two distinguished triangles.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Comparing two distinguished triangles

We record criteria for distinguished triangles with isomorphic objects or comparable morphisms to
have isomorphic remaining objects.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_iso₁_of_mor₂`
* `CategoryTheory.Pretriangulated.nonempty_iso₃_of_mor₁`
-/

namespace CategoryTheory.Pretriangulated

open Category Limits Preadditive

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A distinguished triangle stays distinguished when its second and third objects are replaced
by isomorphic ones. -/
theorem distinguished_replace₂₃ {X Y Z Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (e₂ : Y ≅ Y') (e₃ : Z ≅ Z') :
    Triangle.mk (f ≫ e₂.hom) (e₂.inv ≫ g ≫ e₃.hom) (e₃.inv ≫ h) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) e₂.symm e₃.symm ?_ ?_ ?_)
  · change (f ≫ e₂.hom) ≫ e₂.inv = 𝟙 X ≫ f
    simp
  · change (e₂.inv ≫ g ≫ e₃.hom) ≫ e₃.inv = e₂.inv ≫ g
    simp
  · change (e₃.inv ≫ h) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = e₃.inv ≫ h
    simp

/-- A distinguished triangle stays distinguished when its first object is replaced by an
isomorphic one. -/
theorem distinguished_replace₁ {X Y Z X' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (e : X ≅ X') :
    Triangle.mk (e.inv ≫ f) g (h ≫ e.hom⟦(1 : ℤ)⟧' ) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · change (e.inv ≫ f) ≫ 𝟙 Y = e.inv ≫ f
    simp
  · change g ≫ 𝟙 Z = 𝟙 Y ≫ g
    simp
  · change (h ≫ e.hom⟦(1 : ℤ)⟧' ) ≫ e.inv⟦(1 : ℤ)⟧' = 𝟙 Z ≫ h
    simp [← Functor.map_comp]

/-- The first objects of two distinguished triangles whose second morphisms correspond under
isomorphisms are isomorphic. -/
theorem nonempty_iso₁_of_mor₂ {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ X'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hT' : Triangle.mk f' g' h' ∈ distTriang C)
    (b : Y ≅ Y') (c : Z ≅ Z') (hc : g ≫ c.hom = b.hom ≫ g') : Nonempty (X ≅ X') := by
  obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hT' b.hom c.hom hc
  let φ : Triangle.mk f g h ⟶ Triangle.mk f' g' h' :=
    { hom₁ := a, hom₂ := b.hom, hom₃ := c.hom, comm₁ := ha₁, comm₂ := hc, comm₃ := ha₂ }
  have := isIso₁_of_isIso₂₃ φ hT hT' b.isIso_hom c.isIso_hom
  exact ⟨@asIso _ _ _ _ a this⟩

/-- The third objects of two distinguished triangles whose first morphisms differ by an
automorphism of the source are isomorphic. -/
theorem nonempty_iso₃_of_mor₁ {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    {f' : X ⟶ Y} {g' : Y ⟶ Z'} {h' : Z' ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hT' : Triangle.mk f' g' h' ∈ distTriang C)
    (c : X ⟶ X) [IsIso c] (hc : f = c ≫ f') : Nonempty (Z ≅ Z') := by
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ hT hT'
    (Arrow.isoMk (@asIso _ _ X X c inferInstance) (Iso.refl Y) (by subst hc; exact (comp_id _).symm))
  exact ⟨Triangle.π₃.mapIso e⟩

end CategoryTheory.Pretriangulated
