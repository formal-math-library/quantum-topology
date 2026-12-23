/-
Colimits in the components of a monoidal category.
-/
import Canon.Lemmas.TensorCat.Component
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Components are closed under colimits

An object of a monoidal category that is a colimit of objects of a component lies in the
component, so a component has the coequalisers of the category and its inclusion preserves them.
-/

universe v u

namespace DefectTQFT

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {p q : 𝟙_ C ⟶ 𝟙_ C}

/-- A component is closed under all colimits that exist in the ambient category. -/
instance componentSubcategory_isClosedUnderColimitsOfShape (J : Type*) [Category J] :
    (componentSubcategory p q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    rw [componentSubcategory_iff_unitor]
    have hd := fun j => (componentSubcategory_iff_unitor _).mp (h.prop_diag_obj j)
    constructor
    · refine h.isColimit.hom_ext fun j => ?_
      change h.ι.app j ≫ (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = h.ι.app j ≫ 𝟙 X
      refine (leftUnitor_conj_naturality (X := h.diag.obj j) (Y := X) p (h.ι.app j)).symm.trans ?_
      exact (congrArg (· ≫ _) (hd j).1).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    · refine h.isColimit.hom_ext fun j => ?_
      change h.ι.app j ≫ (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom = h.ι.app j ≫ 𝟙 X
      refine (rightUnitor_conj_naturality (X := h.diag.obj j) (Y := X) q (h.ι.app j)).symm.trans ?_
      exact (congrArg (· ≫ _) (hd j).2).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The inclusion of a component preserves the colimits of the ambient category. -/
instance component_ι_preservesColimitsOfShape (J : Type*) [Category J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (componentSubcategory p q).ι :=
  inferInstance

end DefectTQFT
