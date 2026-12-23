import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGCatCont.MappingSpace
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.InfinityCat.CoherentNerveFinal
import Canon.Lemmas.InfinityCat.FunctorModule.Zero
import Canon.Lemmas.InfinityCat.MonoLocal

/-!
# The zero DG category

Complexes act on the point.  This DG category receives one linear functor from each DG category, so
it is a terminal object of the infinity-category of DG categories.

## Main results

* `DerivedGeometry.CocompleteDGCategory.zero`: the zero DG category.
* `DerivedGeometry.CocompleteDGCategory.isStronglyFinal_zero`: it is terminal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SimplicialCategory (sHom homEquiv')

namespace DerivedGeometry.CocompleteDGCategory

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The zero DG category: the complexes act on the point. -/
noncomputable def zero : CocompleteDGCategory k :=
  have hq := isSymmetricMonoidal_modProj (groundSemifree k)
  have hz := isEquivalence_toPoint_functorModule hq
  { total := functorModule (𝟙 NFin.{u + 1}) (vectProj k)
    toBase := functorModule.toBase (𝟙 NFin.{u + 1}) (vectProj k)
    toVect := functorModule.toAlgebra (𝟙 NFin.{u + 1}) (vectProj k)
    isCommutativeModule := isCommutativeModule_zeroModule hq
    isStableCategory := isStableCategory_of_isEquivalence_toPoint hz
    hasSmallColimits := hasSmallColimits_of_isEquivalence_toPoint hz
    preservesColimits := fun T _ =>
      (isCommutativeModule_zeroModule hq).preservesColimits_of_isEquivalence_toPoint hz T }

variable {k}

/-- The space of maps to the zero DG category is a point. -/
theorem isIso_toUnit_mappingSpace_zero (C : CocompleteDGCategory k) :
    IsIso (toUnit (mappingSpace C (zero k) : SSet.{u + 1})) := by
  obtain ⟨F, hF⟩ := C.isCommutativeModule.exists_isCocontinuousModuleFunctor_zeroModule.{u}
  have hv := (homEquiv'_mem_mappingSpace_iff (C := C) (D := zero k) (Over.homMk F
    ((comp_lift _ _ _).trans (congrArg₂ lift hF.2.1 hF.1)))).2 hF
  have : Mono (zero k).toOver.hom := mono_lift_zeroModule
  have h : ∀ d, Subsingleton ((mappingSpace C (zero k) : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun a b => Subtype.ext
      ((subsingleton_overSHom_of_mono (T := C.toOver) (W := (zero k).toOver) d).elim _ _)⟩
  exact ⟨toUnit _ ≫ (SSet.const ⟨_, hv⟩ : 𝟙_ SSet.{u + 1} ⟶ mappingSpace C (zero k)),
    SSet.hom_eq_of_subsingleton h _ _, toUnit_unique _ _⟩

/-- **The zero DG category is terminal.** -/
theorem isStronglyFinal_zero : IsStronglyFinal
    (CoherentNerve.objVertex (C := (subcategory k).Obj) (zero k) : (DGCatCont k) _⦋0⦌) :=
  CoherentNerve.isStronglyFinal_vertexOf (C := (subcategory k).Obj) (zero k)
    fun (C : CocompleteDGCategory k) =>
      have := isIso_toUnit_mappingSpace_zero C
      (HigherCat.isWeakEquivalence_of_isIso
        (toUnit (mappingSpace C (zero k) : SSet.{u + 1})) :)

end DerivedGeometry.CocompleteDGCategory
