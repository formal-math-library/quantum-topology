import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.DerivedGeometry.Representation.Tuple
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.SemifreeModel
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices

/-!
# The semifree models of tuples of complexes of comodules

The isomorphisms of complexes of comodules onto their semifree models give a functor from tuples
of complexes of comodules to tuples of semifree complexes of vector spaces, isomorphic to the
functor forgetting the coactions.

## Main definitions

* `DerivedGeometry.ComoduleTuple.modelIso`: the isomorphism at a tuple;
* `DerivedGeometry.ComoduleTuple.models k H`: the functor;
* `DerivedGeometry.ComoduleTuple.restrictModelsIso`: it does not depend on the coactions.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- The semifree models of a tuple of complexes of comodules. -/
abbrev modelObj (X : ComoduleTuple k H) : SemifreeOperators (groundAlgebra k) :=
  ⟨X.index, fun a => (X.obj a).model⟩

/-- The map of a tuple of complexes to its models. -/
def toModels (X : ComoduleTuple k H) : X.toModuleTuple ⟶ X.modelObj.toModuleTuple where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear _ X.toModuleTuple.obj a (ModuleTuple.fibre_id a) _
    (X.obj a).toModel.toLinearMap.toAddMonoidHom (X.obj a).toModel_mem
    (fun r u => (X.obj a).toModel.map_smul r u) (X.obj a).toModel_diff

/-- The map of the models of a tuple of complexes to it. -/
def ofModels (X : ComoduleTuple k H) : X.modelObj.toModuleTuple ⟶ X.toModuleTuple where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear _ X.modelObj.toModuleTuple.obj a (ModuleTuple.fibre_id a) _
    (X.obj a).toModel.symm.toLinearMap.toAddMonoidHom (X.obj a).toModel_symm_mem
    (fun r u => (X.obj a).toModel.symm.map_smul r u) fun u =>
      (X.obj a).toModel.injective (Eq.trans ((X.obj a).toModel.apply_symm_apply _)
        (((X.obj a).toModel_diff _).trans (congrArg (X.obj a).model.toDGModule.d
          ((X.obj a).toModel.apply_symm_apply u))).symm)

/-- The isomorphism of a tuple of complexes onto its models. -/
def modelIso (X : ComoduleTuple k H) : X.toModuleTuple ≅ X.modelObj.toModuleTuple where
  hom := X.toModels
  inv := X.ofModels
  hom_inv_id := by
    refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun a x => ?_
    change ((Koszul.crossing _ _ _).negOnePow : ℤ) •
      (X.obj a).toModel.symm ((X.obj a).toModel (x a).val) = (x a).val
    rw [show Koszul.crossing X.toModels.indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul, LinearEquiv.symm_apply_apply]
  inv_hom_id := by
    refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun a x => ?_
    change ((Koszul.crossing _ _ _).negOnePow : ℤ) •
      (X.obj a).toModel ((X.obj a).toModel.symm (x a).val) = (x a).val
    rw [show Koszul.crossing X.ofModels.indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul]
    exact (X.obj a).toModel.apply_symm_apply _

variable (k H) in
/-- The models, as a functor to tuples of semifree complexes of vector spaces. -/
def models : ComoduleTuple k H ⥤ SemifreeOperators (groundAlgebra k) where
  obj := modelObj
  map {X Y} f := ⟨(modelIso X).inv ≫ f.1 ≫ (modelIso Y).hom, groundAlgebra_hom_ext _ _⟩
  map_id X := Subtype.ext
    ((congrArg ((modelIso X).inv ≫ ·) (Category.id_comp _)).trans (modelIso X).inv_hom_id)
  map_comp {X Y Z} f g := Subtype.ext (by
    change _ ≫ (f.1 ≫ g.1) ≫ _ = (_ ≫ f.1 ≫ _) ≫ _ ≫ g.1 ≫ _
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- The models do not depend on the coactions, up to a natural isomorphism. -/
def restrictModelsIso {H' : Type u} [CommRing H'] [Bialgebra k H'] (h : H →ₐc[k] H') :
    restrict h ⋙ models k H' ≅ models k H :=
  NatIso.ofComponents
    (fun X =>
      { hom := ⟨(modelIso ((restrict h).obj X)).inv ≫ (modelIso X).hom,
          groundAlgebra_hom_ext _ _⟩
        inv := ⟨(modelIso X).inv ≫ (modelIso ((restrict h).obj X)).hom,
          groundAlgebra_hom_ext _ _⟩
        hom_inv_id := Subtype.ext ((Category.assoc _ _ _).trans
          ((congrArg ((modelIso ((restrict h).obj X)).inv ≫ ·)
            ((modelIso X).hom_inv_id_assoc _)).trans (modelIso _).inv_hom_id))
        inv_hom_id := Subtype.ext ((Category.assoc _ _ _).trans
          ((congrArg ((modelIso X).inv ≫ ·)
            ((modelIso ((restrict h).obj X)).hom_inv_id_assoc _)).trans (modelIso X).inv_hom_id)) })
    fun {X Y} f => Subtype.ext <| ((Category.assoc _ _ _).trans
      (congrArg ((modelIso ((restrict h).obj X)).inv ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (f.1 ≫ ·) ((modelIso ((restrict h).obj Y)).hom_inv_id_assoc _))))).trans
      ((Category.assoc _ _ _).trans (congrArg ((modelIso ((restrict h).obj X)).inv ≫ ·)
        ((modelIso X).hom_inv_id_assoc _))).symm

end DerivedGeometry.ComoduleTuple
