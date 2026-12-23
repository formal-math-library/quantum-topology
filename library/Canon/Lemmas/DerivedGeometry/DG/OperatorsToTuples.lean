import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms

/-!
# Semifree tuples over one algebra among all semifree tuples

The maps of semifree tuples over one algebra are maps of semifree tuples, and their extensions to
the forms are the constant forms.

## Main definitions and results

* `DerivedGeometry.SemifreeOperators.toTuples R`: the functor;
* `DerivedGeometry.SemifreeOperators.toTuples_comp_tupleConstantForms`: its constant forms.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry.SemifreeOperators

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Tuples over one algebra, as semifree tuples. -/
noncomputable def toTuples : SemifreeOperators R.1 ⥤ SemifreeTuples k where
  obj := toTuple
  map F := InducedCategory.homMk F.1
  map_id _ := InducedCategory.hom_ext rfl
  map_comp _ _ := InducedCategory.hom_ext rfl

/-- The extensions to the forms of the maps over one algebra are the constant forms. -/
theorem toTuples_comp_tupleConstantForms :
    toTuples R ⋙ tupleConstantForms k = constantFormsFunctor R := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq ?_
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  show tupleExtension F.1 d = levelExtension F d
  exact SemifreeTuple.hom_ext_constants
    ((tupleExtension_algHom _ d).trans ((congrArg (formsMap · d) F.2).trans
      ((formsMap_id R d).trans (levelExtension_algHom F d).symm)))
    ((tupleExtension_indexHom _ d).trans (levelExtension_indexHom F d).symm)
    ((constants_tupleExtension _ d).trans (constants_levelExtension F d).symm)

/-- The constant forms factor through all semifree tuples. -/
theorem constantForms_ι :
    constantForms R ≫ (Mod (algebraVertex R)).ι =
      nerveMap (toTuples R) ≫ nerveMap (tupleConstantForms k) ≫
        CoherentNerve.ofNerve (moduleTuples k).Obj :=
  (SSet.Subcomplex.lift_ι _ _).trans (congrArg (fun G : SemifreeOperators R.1 ⥤ _ =>
    nerveMap G ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
      (toTuples_comp_tupleConstantForms R).symm)

end DerivedGeometry.SemifreeOperators
