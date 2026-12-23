import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic.Sanity

namespace SSet

universe u

open CategoryTheory Simplicial

/-- The identity of `C` is an object of `LFib C`.
Catalogue: ht-def-left-fibration. -/
theorem exists_LFib_id (C : SSet.{u}) :
    ∃ Y : LFib C, ObjectProperty.FullSubcategory.obj Y = Over.mk (𝟙 C) :=
  ⟨⟨Over.mk (𝟙 C), leftFibrations_id C⟩, rfl⟩

/-- The inclusion of vertex `0` into `Δ[1]` is not an object of `LFib Δ[1]`.
Catalogue: ht-def-left-fibration. -/
theorem LFib_obj_ne_stdSimplex_δ_one (Y : LFib Δ[1]) :
    ObjectProperty.FullSubcategory.obj Y ≠ Over.mk (stdSimplex.δ (1 : Fin 2)) := by
  intro h
  have hY := Y.property
  rw [h] at hY
  exact not_leftFibrations_stdSimplex_δ_one hY

/-- Every left fibration over `C` is a vertex of the ∞-category `LFib.nerve C`.
Catalogue: ht-def-left-fibration. -/
theorem LFib.exists_nerve_vertex (C : SSet.{u}) (Y : LFib C) :
    ∃ v : (LFib.nerve C) _⦋0⦌, v.obj ⟨⟨0⟩⟩ = Y :=
  ⟨{ obj _ := Y
     map _ _ := SemiCartesianMonoidalCategory.toUnit _ ≫ eId SSet Y
     map_id _ := by
       ext n x
       apply Subtype.ext
       apply Functor.HomObj.ext
       funext m f
       rfl
     map_comp _ _ _ := by
       ext n x
       apply Subtype.ext
       apply Functor.HomObj.ext
       funext m f
       exact (Category.id_comp _).symm }, rfl⟩

/-- Mapping spaces of `LFib.nerve C` are fibres over `C`: the mapping space into the terminal
left fibration `𝟙 C` has at most one simplex in each degree.
Catalogue: ht-def-left-fibration. -/
theorem LFib.subsingleton_sHom_id {C : SSet.{u}} (X : LFib C) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((SimplicialCategory.sHom X
      ⟨Over.mk (𝟙 C), leftFibrations_id C⟩).obj n) := by
  constructor
  intro a b
  apply Subtype.ext
  apply Functor.HomObj.ext
  funext m f
  exact (a.2 m f).trans (b.2 m f).symm

end SSet

namespace SSet.OverSHomSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

/-- The vertices of the space of maps over `C` are the maps over `C`. -/
theorem nonempty_vertexEquiv {C : SSet.{u}} (X Y : Over C) :
    Nonempty ((overSHom X Y) _⦋0⦌ ≃ (X ⟶ Y)) :=
  ⟨((overSHomEquiv X Y).trans (SSet.unitHomEquiv _)).symm⟩

end SSet.OverSHomSanity
