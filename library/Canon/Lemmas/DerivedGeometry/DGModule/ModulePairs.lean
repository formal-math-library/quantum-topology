import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearResolution

/-!
# Dg modules over semifree algebras as objects of the family of modules

A semifree algebra with any dg module over it goes functorially to the family of modules, through
the semifree resolution of the module.

## Main definitions

* `DerivedGeometry.DGModulePair k`: the category of semifree algebras with dg modules;
* `DerivedGeometry.DGModulePair.model k`: the functor to the simplicial category of tuples, over
  the functor to algebras by `DerivedGeometry.DGModulePair.model_toAlgebra`.
-/

universe u

open CategoryTheory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- A semifree algebra with a dg module over it. -/
structure DGModulePair where
  /-- The algebra. -/
  alg : {R : CommDGAlgCat.{u} k // IsSemifree R}
  /-- The module. -/
  module : DGModule alg.1.obj

namespace DGModulePair

/-- The pair with the algebra forgotten to be semifree and commutative. -/
abbrev toDGModuleOver (X : DGModulePair k) : DGModuleOver.{u} k :=
  ⟨X.alg.1.obj, X.module⟩

noncomputable instance : Category.{u} (DGModulePair k) where
  Hom X Y := X.toDGModuleOver ⟶ Y.toDGModuleOver
  id X := 𝟙 X.toDGModuleOver
  comp f g := f ≫ g

variable (k) in
/-- The semifree resolution of the module of a pair. -/
noncomputable def resolution : DGModulePair k ⥤ SemifreePair k where
  obj X := ⟨X.alg, ((DGModuleOver.resolution k).obj X.toDGModuleOver).module⟩
  map f := (DGModuleOver.resolution k).map f
  map_id X := (DGModuleOver.resolution k).map_id X.toDGModuleOver
  map_comp f g := (DGModuleOver.resolution k).map_comp f g

variable (k) in
/-- The algebra of a pair. -/
def toAlgebra : DGModulePair k ⥤ SemifreeAlgebraMaps k where
  obj X := X.alg
  map f := InducedCategory.homMk (InducedCategory.homMk (DGModuleOver.Hom.algHom f))

variable (k) in
/-- The object of the family of modules given by a pair. -/
noncomputable def model : DGModulePair k ⥤ (moduleTuples k).Obj :=
  resolution k ⋙ SemifreePair.toTuples k ⋙ tupleConstantForms k

/-- The model lies over the algebra. -/
theorem resolution_toAlgebra :
    (resolution k ⋙ SemifreePair.toTuples k) ⋙ SemifreeTuples.toAlgebra k = toAlgebra k :=
  rfl

/-- The nerve of the model lies over the algebras with forms. -/
theorem model_toAlgebra :
    (nerveMap (model k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj) ≫
      moduleFamilyToAlgebra k =
    nerveMap (toAlgebra k ⋙ algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj := by
  have h := congrArg (nerveMap (resolution k ⋙ SemifreePair.toTuples k) ≫ ·)
    (tupleConstantForms_toAlgebra (k := k))
  exact h

end DGModulePair

end DerivedGeometry
