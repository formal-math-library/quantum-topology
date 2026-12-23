import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.ModelFunctor
import Canon.Lemmas.DerivedGeometry.DGModule.UnaryQuasiIso

/-!
# Complexes of vector spaces are semifree

Replacing each complex of comodules over the field by its semifree model is inverse, up to
natural quasi-isomorphisms over the positions, to the functor that sees a semifree complex of
vector spaces as a complex of comodules over the field, and both keep quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.modelUnit k`, `DerivedGeometry.ComoduleTuple.modelCounit k`: the
  transformations, with `isQuasiIso_modelUnit_app` and `isQuasiIso_modelCounit_app`.
* `DerivedGeometry.ComoduleTuple.isQuasiIso_models_map`: the models keep quasi-isomorphisms.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

namespace ComoduleComplex

variable {H : Type u} [CommRing H] [Bialgebra k H] (M : ComoduleComplex k H)

/-- A complex maps onto its semifree model. -/
def modelMap : M.toDGModule ⟶ M.model.toDGModule where
  toLinearMap := M.toModel.toLinearMap
  map_mem h := M.toModel_mem h
  map_d x := M.toModel_diff x

/-- The map onto the model is a quasi-isomorphism. -/
theorem quasiIsomorphisms_modelMap :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj M.modelMap :=
  DGModule.quasiIsomorphisms_of_bijective M.toModel.bijective fun _ y hy =>
    ⟨M.toModel.symm y, M.toModel_symm_mem hy, M.toModel.apply_symm_apply y⟩

end ComoduleComplex

namespace ComoduleTuple

variable {H : Type u} [CommRing H] [Bialgebra k H]

/-- The map of a tuple onto its models is a quasi-isomorphism. -/
theorem isQuasiIso_toModels (X : ComoduleTuple k H) : ModuleTuple.IsQuasiIso X.toModels :=
  @ModuleTuple.isQuasiIso_of_maps_eq _ _ _ _ _ _ _ X.toModels (inferInstanceAs (IsIso (𝟙 X.index))) id (fun j => ModuleTuple.fibre_id j)
    (fun j => (X.obj j).modelMap) (fun j => (X.obj j).quasiIsomorphisms_modelMap) fun _ _ => rfl

/-- The map of the models of a tuple back to it is a quasi-isomorphism. -/
theorem isQuasiIso_ofModels (X : ComoduleTuple k H) : ModuleTuple.IsQuasiIso X.ofModels :=
  @ModuleTuple.isQuasiIso_of_maps_eq _ _ _ _ _ _ _ X.ofModels (inferInstanceAs (IsIso (𝟙 X.index))) id (fun j => ModuleTuple.fibre_id j)
    (fun j => (X.obj j).ofModel) (fun j => (X.obj j).quasiIsomorphisms_ofModel) fun _ _ => rfl

/-- The models of a quasi-isomorphism form a quasi-isomorphism. -/
theorem isQuasiIso_models_map {X Y : ComoduleTuple k H} (f : X ⟶ Y)
    (hf : ModuleTuple.IsQuasiIso f.1) : ModuleTuple.IsQuasiIso ((models k H).map f).1 :=
  (isQuasiIso_ofModels X).comp (hf.comp (isQuasiIso_toModels Y)
    (groundAlgebra_hom_ext _ _) (groundAlgebra_hom_ext _ _))
      (groundAlgebra_hom_ext _ _) (groundAlgebra_hom_ext _ _)

variable (k) in
/-- A tuple of semifree complexes maps onto the models of its underlying complexes. -/
def modelUnit : 𝟭 (SemifreeOperators (groundAlgebra k)) ⟶
    SemifreeOperators.toComoduleTuple k ⋙ models k k where
  app X := ⟨toModels ((SemifreeOperators.toComoduleTuple k).obj X), rfl⟩
  naturality X Y F := Subtype.ext
    ((modelIso ((SemifreeOperators.toComoduleTuple k).obj X)).hom_inv_id_assoc
      (F.1 ≫ toModels ((SemifreeOperators.toComoduleTuple k).obj Y))).symm

variable (k) in
/-- A tuple of complexes of comodules over the field maps onto its models. -/
def modelCounit : 𝟭 (ComoduleTuple k k) ⟶
    models k k ⋙ SemifreeOperators.toComoduleTuple k where
  app X := ⟨X.toModels, fun j => isEquivariant_self (M := X.obj)
    (N := ComoduleComplex.ofDGModule (X.obj j).model.toDGModule) (X.toModels.maps j)⟩
  naturality X Y f := Subtype.ext ((modelIso X).hom_inv_id_assoc (f.1 ≫ Y.toModels)).symm

/-- The components of the unit are quasi-isomorphisms. -/
theorem isQuasiIso_modelUnit_app (X : SemifreeOperators (groundAlgebra k)) :
    ModuleTuple.IsQuasiIso ((modelUnit k).app X).1 :=
  isQuasiIso_toModels _

/-- The components of the counit are quasi-isomorphisms. -/
theorem isQuasiIso_modelCounit_app (X : ComoduleTuple k k) :
    ModuleTuple.IsQuasiIso ((modelCounit k).app X).1 :=
  isQuasiIso_toModels X

end ComoduleTuple

end DerivedGeometry
