/-
Modules over a linear category as an abelian category.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Modules over a linear category as an abelian category

Linear functors to modules are closed under subobjects, quotients, limits and colimits among all
functors, so they form an abelian category with pointwise limits and colimits.  Restriction along
a linear functor is exact.

## Main definitions

* `CategoryTheory.Linear.RightModule.restrict F`: restriction along a linear functor.
-/

universe w v u u'

open CategoryTheory Limits
open scoped ZeroObject

noncomputable section

namespace CategoryTheory.Linear

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

/-- A subfunctor of a linear functor is linear. -/
instance : (IsLinearCopresheaf k C).IsClosedUnderSubobjects where
  prop_of_mono {F G} f hf hG := fun X Y r a b => by
    rw [← cancel_mono (f.app Y), f.naturality, hG r a b, Preadditive.add_comp, Linear.smul_comp,
      Preadditive.comp_add, Linear.comp_smul, f.naturality, f.naturality]

/-- A quotient of a linear functor is linear. -/
instance : (IsLinearCopresheaf k C).IsClosedUnderQuotients where
  prop_of_epi {F G} f hf hF := fun X Y r a b => by
    rw [← cancel_epi (f.app X), ← f.naturality, hF r a b, Preadditive.add_comp, Linear.smul_comp,
      Preadditive.comp_add, Linear.comp_smul, f.naturality, f.naturality]

/-- The functors that are zero are linear. -/
instance : (IsLinearCopresheaf k C).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun X Y r a b =>
    ((Functor.zero_obj X).eq_of_src _ _)⟩

/-- Colimits of linear functors are linear. -/
instance (J : Type*) [Category J] [HasColimitsOfShape J (ModuleCat.{v} k)] :
    (IsLinearCopresheaf k C).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le F := by
    rintro ⟨p⟩ X Y r a b
    refine (isColimitOfPreserves ((evaluation C (ModuleCat.{v} k)).obj X) p.isColimit).hom_ext
      fun j => ?_
    dsimp
    simp only [Preadditive.comp_add, Linear.comp_smul, ← NatTrans.naturality]
    rw [p.prop_diag_obj j r a b, Preadditive.add_comp, Linear.smul_comp]

/-- Limits of linear functors are linear. -/
instance (J : Type*) [Category J] [HasLimitsOfShape J (ModuleCat.{v} k)] :
    (IsLinearCopresheaf k C).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le F := by
    rintro ⟨p⟩ X Y r a b
    refine (isLimitOfPreserves ((evaluation C (ModuleCat.{v} k)).obj Y) p.isLimit).hom_ext
      fun j => ?_
    dsimp
    simp only [Preadditive.add_comp, Linear.smul_comp, NatTrans.naturality]
    rw [p.prop_diag_obj j r a b, Preadditive.comp_add, Linear.comp_smul]

/-- Finite products of linear functors are linear. -/
instance : (IsLinearCopresheaf k C).IsClosedUnderFiniteProducts :=
  .of_isClosedUnderLimitsOfShape.{0} fun _ _ => inferInstance

/-- Right modules form an abelian category. -/
instance : Abelian (RightModule k C) := inferInstanceAs
  (Abelian (IsLinearCopresheaf k C).FullSubcategory)

namespace RightModule

variable {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- Restriction of right modules along a linear functor. -/
def restrict (F : C ⥤ D) [F.Additive] [F.Linear k] : RightModule k D ⥤ RightModule k C :=
  (IsLinearCopresheaf k C).lift
    ((IsLinearCopresheaf k D).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F) fun M => by
    intro X Y r f g
    change M.obj.map (F.map (r • f + g)) = r • M.obj.map (F.map f) + M.obj.map (F.map g)
    rw [F.map_add, F.map_smul]
    exact M.property r _ _

variable (F : C ⥤ D) [F.Additive] [F.Linear k]

instance : (restrict (k := k) F).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (restrict (k := k) F) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (restrict (k := k) F ⋙ (IsLinearCopresheaf k C).ι) :=
      inferInstanceAs (PreservesLimitsOfShape J
        ((IsLinearCopresheaf k D).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (IsLinearCopresheaf k C).ι

instance : PreservesFiniteColimits (restrict (k := k) F) where
  preservesFiniteColimits J _ _ := by
    have : PreservesColimitsOfShape J (restrict (k := k) F ⋙ (IsLinearCopresheaf k C).ι) :=
      inferInstanceAs (PreservesColimitsOfShape J
        ((IsLinearCopresheaf k D).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (IsLinearCopresheaf k C).ι

end RightModule

end CategoryTheory.Linear

end
