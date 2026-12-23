import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.InfinityCat.NerveToHomotopy

/-!
# The nerve of the semifree modules, on homotopy categories

The nerve of the semifree modules over a semifree algebra maps to the infinity-category of modules.
On homotopy categories this takes a map of modules to its class.

## Main definitions and results

* `DerivedGeometry.hoModules`: the modules and the classes of their maps;
* `DerivedGeometry.nerveToModules`: the map of the nerve;
* `DerivedGeometry.nerveToHo_nerveToModules`: it gives the classes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Semifree modules and the classes of their maps. -/
def hoModules : SemifreeModuleCat R.1.obj ⥤
    ((truncation 2).obj (moduleCategory R)).HomotopyCategory where
  obj M := LeftClass.hoObj (moduleObject R M)
  map f := moduleClass f.hom
  map_id _ := homMk_chainMapEdge_id
  map_comp f g := (moduleClass_comp f.hom g.hom).symm

/-- The map of the nerve of the semifree modules to the modules. -/
abbrev nerveToModules : nerve (SemifreeModuleCat R.1.obj) ⟶ moduleCategory R :=
  nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj ≫ toModuleCategory R

variable {R} {M N : SemifreeModuleCat R.1.obj}

variable (M) in
/-- The objects are the semifree modules. -/
theorem nerveToModules_obj :
    (nerveToModules R).app (op ⦋0⦌) (nerveEquiv.symm M) = moduleObject R M :=
  (congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj
    ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋0⦌)
      ((nerveMap (moduleFunctor R)).app (op ⦋0⦌) (nerveEquiv.symm M))))).trans
        (toModuleCategory_vertexOf (R := R) M)

/-- The edges are the maps. -/
theorem nerveToModules_edge (f : M ⟶ N) :
    (nerveToModules R).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (chainMapEdge (R := R) (DGModule.homCycleOfHom f.hom)).edge := by
  refine Eq.trans ?_ (toModuleCategory_edge (R := R) f.hom)
  have h : (nerveMap (moduleFunctor R)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((moduleFunctor R).map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun t => (toModuleCategory R).app (op ⦋1⦌)
    ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌) t)) h

variable (R) in
/-- **On homotopy categories the nerve gives the classes of the maps.** -/
theorem nerveToHo_nerveToModules :
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (nerveToModules R)) = hoModules R := by
  refine CategoryTheory.Functor.ext (fun M => congrArg (HomotopyCategory.mk
    (V := (truncation 2).obj (moduleCategory R))) (nerveToModules_obj M)) fun M N f => ?_
  refine (mapHomotopyCategory_homMk _ _).trans (TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _).symm
  exact (nerveToModules_edge f).symm

end DerivedGeometry
