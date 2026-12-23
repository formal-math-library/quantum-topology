import Canon.DerivedGeometry.DGCategory.Continuous
import Canon.Lemmas.InfinityCat.LinearFunctorSpace

/-!
# Spaces of maps of DG categories

The space of maps between two DG categories is the core of the infinity-category of linear functors
that preserve small colimits.  So it is a Kan complex, and it is the mapping space of the
infinity-category of DG categories.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, 10.3.6.

## Main results

* `DerivedGeometry.CocompleteDGCategory.kanComplex_sHom`
* `DerivedGeometry.CocompleteDGCategory.exists_isWeakEquivalence_mapSpace`
-/

universe u

open CategoryTheory SSet MonoidalCategory InfinityCat
open SimplicialCategory (sHom)

namespace DerivedGeometry.CocompleteDGCategory

variable {k : Type u} [CommRing k] (C D : CocompleteDGCategory k)

/-- The infinity-category of linear functors that preserve small colimits. -/
noncomputable abbrev functors : ((ihom C.total).obj D.total).Subcomplex :=
  cocontinuousModuleFunctors.{u} C.toBase C.toVect D.toBase D.toVect

/-- The spaces of maps are Kan complexes. -/
instance kanComplex_sHom (X Y : (subcategory k).Obj) : KanComplex (sHom X Y) :=
  let D : CocompleteDGCategory k := Y
  D.isCommutativeModule.kanComplex_linearFunctorSpace _ _

/-- **The mapping space of two DG categories** is the core of the infinity-category of linear
functors that preserve small colimits. -/
theorem exists_isWeakEquivalence_mapSpace :
    ∃ ν : SSet.uliftFunctor.{u + 2, u + 1}.obj (core (functors C D : SSet.{u + 1})) ⟶
        SSet.mapSpace (DGCatCont k)
          (CoherentNerve.vertexOf (C := (subcategory k).Obj) C)
          (CoherentNerve.vertexOf (C := (subcategory k).Obj) D),
      HigherCat.IsWeakEquivalence ν :=
  ⟨SSet.uliftFunctor.map (linearFunctorSpaceIso.{u} C.toBase C.toVect D.toBase D.toVect).inv ≫ _,
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      (FurtherTheory.AnimatedEquivalence.isWeakEquivalence_mappingUnit
        (C := (subcategory k).Obj) C D)⟩

end DerivedGeometry.CocompleteDGCategory
