import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeTransformation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Origin

/-!
# The counit of a cofree complex at the origin

Under the comparison of the extensions to the field with the models, the component at the origin
of the transformation of `ε : M → W` is the map of the models that `ε` gives.

## Main results

* `DerivedGeometry.ComoduleComplex.counitHom`: `ε` as a map of complexes of vector spaces;
* `DerivedGeometry.ComoduleComplex.cofreeTransformation_origin_comp_originMap`.
-/

universe u

open CategoryTheory Opposite InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ComoduleComplex

open ComoduleTuple Translation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {M W : ComoduleComplex k H}
  (hW : ∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

/-- A linear map of complexes, as a map of dg modules over the ground algebra. -/
def counitHom : M.toDGModule ⟶ W.toDGModule where
  toLinearMap :=
    { toFun := ε
      map_add' := ε.map_add
      map_smul' := fun r x => ε.map_smul r x }
  map_mem h := hε h
  map_d := hd

/-- The map of the models. -/
def counitModels : (ComoduleTuple.single M).modelObj.toModuleTuple ⟶
    (ComoduleTuple.single W).modelObj.toModuleTuple :=
  ModuleTuple.unaryHom (𝟙 _) (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    fun _ => ModuleTuple.toRestrictId (modelHom (counitHom ε hε hd))

/-- On the extensions to the field the component is the map of the models. -/
theorem cofreeComponent_origin_comp_originToModels :
    cofreeComponent ε hε hd Translation.origin ≫ originToModels (ComoduleTuple.single W) =
      originToModels (ComoduleTuple.single M) ≫ counitModels ε hε hd := by
  refine extensionObj_hom_ext (a := TrivialTorsors.origin k H) (X := ComoduleTuple.single M)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun (j : Fin 1) x => ?_
  refine (ModuleTuple.comp_unaryHom_maps
    (X := extensionObj (TrivialTorsors.origin k H) (ComoduleTuple.single W))
    (Y := (ComoduleTuple.single W).modelObj.toModuleTuple) toGround (𝟙 _) id
    (fun i => ModuleTuple.fibre_id i) (fun _ => originLift W)
    (cofreeComponent ε hε hd Translation.origin) j _).trans ?_
  refine Eq.trans ?_ (originToModels_comp_maps (ComoduleTuple.single M) (counitModels ε hε hd) j x).symm
  refine (congrArg (originLift W).toLinearMap (?_ :
    _ = W.toExtension (CommAlgCat.of k k) (ε (x j).val))).trans
      ((originLift_toExtension W _).trans ?_)
  · refine (congrArg (fun G => G.toLinearMap (M.toExtension (CommAlgCat.of k k) (x j).val))
      (?_ : cofreeHom ε hε hd (invPoint Translation.origin) =
        linearExtension (CommAlgCat.of k k) ε hε hd)).trans
          (linearExtension_toExtension ε hε hd _)
    exact (congrArg (cofreeHom ε hε hd) (show invPoint Translation.origin =
      WithConv.ofConv (1 : WithConv (H →ₐ[k] CommAlgCat.of k k)) from
        congrArg (fun g : HopfAlgebra.Points k H k => (Units.val g).ofConv) inv_one)).trans
          (cofreeHom_one ε hε hd)
  · exact (congrArg (fun z => W.toModel (ε z)) (M.toModel.symm_apply_apply (x j).val)).symm

variable [CharZero k]

/-- **The component at the origin and the comparison with the models.** -/
theorem cofreeTransformation_origin_comp_originMap :
    (ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin) ≫
          (originMap k H).app (ComoduleTuple.single W) =
      (originMap k H).app (ComoduleTuple.single M) ≫
        (InducedCategory.homMk (counitModels ε hε hd) :
          (modelTuples k H).obj (ComoduleTuple.single M) ⟶
            (modelTuples k H).obj (ComoduleTuple.single W)) := by
  refine InducedCategory.hom_ext ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ originToModels (ComoduleTuple.single W))
    ((ModuleTuple.toSemifreeTuplesMap k).naturality
      (cofreeComponent ε hε hd Translation.origin))).trans ((Category.assoc _ _ _).trans
        ((congrArg ((ModuleTuple.toSemifreeTuplesMap k).app _ ≫ ·)
          (cofreeComponent_origin_comp_originToModels ε hε hd)).trans
            (Category.assoc _ _ _).symm)))

end DerivedGeometry.ComoduleComplex
