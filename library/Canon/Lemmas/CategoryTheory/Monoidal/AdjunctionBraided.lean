import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Adjunctions between braided monoidal categories

Let `L ⊣ R` be a monoidal adjunction between braided monoidal categories. We show that the structure
maps of `L` are compatible with the braidings if those of `R` are, and conversely. We also show that
transformations of left adjoints are monoidal if the ones of the right adjoints are.
-/

open CategoryTheory MonoidalCategory Functor LaxMonoidal OplaxMonoidal

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section Braided

variable [BraidedCategory C] [BraidedCategory D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

include adj in
/-- The left adjoint of a lax braided functor is compatible with the braidings. -/
theorem Adjunction.δ_braiding [L.OplaxMonoidal] [R.LaxBraided] [adj.IsMonoidal] (X Y : C) :
    δ L X Y ≫ (β_ _ _).hom = L.map (β_ X Y).hom ≫ δ L Y X := by
  apply (adj.homEquiv _ _).injective
  have h₁ := adj.unit_app_tensor_comp_map_δ X Y
  have h₂ := adj.unit_app_tensor_comp_map_δ Y X
  have h₃ := adj.unit.naturality (β_ X Y).hom
  have h₄ := LaxBraided.braided (F := R) (L.obj X) (L.obj Y)
  have h₅ := BraidedCategory.braiding_naturality (adj.unit.app X) (adj.unit.app Y)
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.id_obj, Functor.comp_obj,
    Functor.id_map, Functor.comp_map] at *
  rw [reassoc_of% h₁, h₄, reassoc_of% h₅, ← reassoc_of% h₃, h₂]

include adj in
/-- The right adjoint of a braided functor is compatible with the braidings. -/
theorem Adjunction.μ_braiding [L.Braided] [R.LaxMonoidal] [adj.IsMonoidal] (X Y : D) :
    μ R X Y ≫ R.map (β_ X Y).hom = (β_ _ _).hom ≫ μ R Y X := by
  apply (adj.homEquiv _ _).symm.injective
  have h₁ := adj.map_μ_comp_counit_app_tensor X Y
  have h₂ := adj.map_μ_comp_counit_app_tensor Y X
  have h₃ := adj.counit.naturality (β_ X Y).hom
  have h₄ := BraidedCategory.braiding_naturality (adj.counit.app X) (adj.counit.app Y)
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Functor.id_obj, Functor.comp_obj,
    Functor.id_map, Functor.comp_map, Category.assoc] at *
  rw [h₃, reassoc_of% h₁, h₄, h₂]
  simp

/-- A monoidal functor is braided if its comparison maps are compatible with the braidings. -/
theorem μ_braiding_of_δ (F : C ⥤ D) [F.Monoidal] {X Y : C}
    (h : δ F X Y ≫ (β_ _ _).hom = F.map (β_ X Y).hom ≫ δ F Y X) :
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ _ _).hom ≫ μ F Y X := by
  rw [← cancel_epi (δ F X Y), Monoidal.δ_μ_assoc, reassoc_of% h, Monoidal.δ_μ, Category.comp_id]

end Braided

/-- The transformation of left adjoints that corresponds to a monoidal transformation of right
adjoints is monoidal. -/
theorem Adjunction.isMonoidal_conjugateEquiv_symm {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) [L₁.LaxMonoidal] [L₂.LaxMonoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal]
    [adj₁.unit.IsMonoidal] [adj₂.counit.IsMonoidal] (σ : R₁ ⟶ R₂) [σ.IsMonoidal] :
    ((conjugateEquiv adj₁ adj₂).symm σ).IsMonoidal := by
  have h : (conjugateEquiv adj₁ adj₂).symm σ = L₂.leftUnitor.inv ≫
      whiskerRight (adj₁.unit ≫ whiskerLeft L₁ σ) L₂ ≫ (L₁.associator R₂ L₂).hom ≫
        whiskerLeft L₁ adj₂.counit ≫ L₁.rightUnitor.hom := by
    ext X
    simp [conjugateEquiv_symm_apply_app]
  rw [h]
  infer_instance

end CategoryTheory
