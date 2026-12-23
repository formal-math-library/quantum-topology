import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.LinearColimit.ModuleDiagram

/-!
# The complexes of modules in the coherent nerve of semifree modules

The complexes of modules, among the modules over the ground ring, are the nerve of the functor
from modules to the simplicial category of semifree modules, followed by the coherent nerve.

## Main results

* `DerivedGeometry.moduleComplexes_connectiveToModules`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- The two functors from modules to tuples of modules over the ground ring agree. -/
theorem moduleOperators_comp_constantFormsFunctor :
    moduleOperators k ⋙ constantFormsFunctor (groundSemifree k) =
      discreteModuleObjects k ⋙
        CoherentNerve.underlying (C := (moduleTuples k).Obj)
          (semifreeModulesIncl (groundSemifree k)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun V W f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : chainMapHom (R := groundSemifree k) (homCycleOfHom (moduleCoordsHom f)) =
      moduleHomTuple f :=
    Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ x => moduleCoordsHom_apply f _)
  show (constantFormsFunctor (groundSemifree k)).map (moduleHomTuple f) = _
  rw [← h]
  show _ = (CoherentNerve.underlying (C := (moduleTuples k).Obj)
    (semifreeModulesIncl (groundSemifree k))).map
      ((moduleFunctor (groundSemifree k)).map (InducedCategory.homMk (moduleCoordsHom f) :
        (moduleInclusion k).obj V ⟶ (moduleInclusion k).obj W))
  refine (Subtype.ext (NatTrans.ext (funext fun m => ?_))).symm
  exact moduleHom_app (R := groundSemifree k) (P := moduleComplex V) (Q := moduleComplex W)
    (n := m) (moduleCoordsHom f)

/-- The complexes of modules are the coherent nerve of the semifree modules in degree zero. -/
theorem moduleComplexes_connectiveToModules :
    moduleComplexes k ≫ connectiveToModules k =
      nerveMap (discreteModuleObjects k) ≫ CoherentNerve.ofNerve _ ≫
        toModuleCategory (groundSemifree k) := by
  rw [← cancel_mono (moduleCategoryIncl (groundSemifree k)), Category.assoc, Category.assoc,
    Category.assoc, toModuleCategory_incl]
  refine Eq.trans ?_ (congrArg (nerveMap (discreteModuleObjects k) ≫ ·)
    (CoherentNerve.ofNerve_comp_mapOfEnriched (semifreeModulesIncl (groundSemifree k)))).symm
  refine Eq.trans ?_ (congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (moduleTuples k).Obj)
    (moduleOperators_comp_constantFormsFunctor k))
  rfl

end DerivedGeometry
