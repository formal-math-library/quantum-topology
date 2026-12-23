import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.ExactCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.DataCells
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Pipeline

/-!
# The cells of cell data in the space of a diagram of strings

The cells of cell data are anchored, so they have images in the space of a diagram of strings. The
images compose and multiply as the axioms of a model ask, given the identifications with identities
and with the unit, which hold only up to paths.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace GammaSpace

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- Anchored strings give points of the space of the diagram. -/
noncomputable def anchoredMap : P.stringSpace.anchored ⟶ P.moritaSpace :=
  discreteLift (i := 0)
      (discreteLift (i := 1)
          (P.stringSpace.anchoredInclusion ≫ InjectiveReplacement.unit P.stringSpace)
          (hasConstantObjects_constantPart _ _ (by simp)) ≫
        InjectiveReplacement.unit P.columnStage)
      (hasConstantObjects_constantPart _ _ (by simp)) ≫
    InjectiveReplacement.unit P.edgeStage

end TensorMoritaDiagram

namespace TensorMoritaCellData

open TensorMoritaCells

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

attribute [local instance] BimoduleCategory.regular

/-- The composites of bimodule functors that cell data supply. -/
def functorComposites (h : P.IsStringDiagram) : FunctorComposites d.cells where
  identity_functor F := (d.transformationCell_id F).symm
  exists_comp_transformation η θ := ⟨_, d.isComposite_transformationPairCell η θ⟩
  comp F G := d.compCell F G
  isComposite_comp F G := d.isComposite_compCell F G
  exists_assoc F G H := d.exists_comp_assoc F G H
  exists_whisker η θ ζ hζ := d.exists_whiskerCell h η θ ζ hζ

/-- The composites along objects that cell data supply. -/
def bimoduleComposites : BimoduleComposites d.cells where
  comp B hB := d.bimoduleCompCell B hB
  isComposite_comp B hB := d.isComposite_bimoduleCompCell B hB
  square h := d.horizontalCell h
  faces_square h := d.faces_horizontalCell h
  exists_cube h h' η θ ζ hζ := d.exists_horizontalTransformationCell h h' η θ ζ hζ

/-- The products that cell data supply. -/
def productCells : ProductCells d.cells where
  objProd e := d.objProdCell e
  faces_objProd e := d.faces_objProdCell e
  bimoduleProd e := d.bimoduleProdCell e
  faces_bimoduleProd e := d.faces_bimoduleProdCell e
  functorProd h := d.functorProdCell h
  faces_functorProd h := d.faces_functorProdCell h
  exists_externalTransformation h h' η η' ζ hζ :=
    d.exists_externalTransformationCell h h' η η' ζ hζ

/-- The cells of cell data in the space of a diagram of strings. -/
noncomputable def moritaCells : TensorMoritaCells k P.moritaSpace :=
  d.cells.anchor.map P.anchoredMap

/-- The cells compose, given the identity functors up to paths. -/
theorem composesFunctors_moritaCells (h : P.IsStringDiagram)
    (hid : ∀ {C D : FiniteTensorCat.{w, w, w + 1} k}
      (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      SSet.π₀.mk (identity (d.moritaCells.bimodule M)) =
        SSet.π₀.mk (d.moritaCells.functor (M := M) (N := M)
          (BimoduleFunctor.id k C.carrier D.carrier M.carrier))) :
    d.moritaCells.ComposesFunctors :=
  (d.functorComposites h).anchor.composesFunctors P.anchoredMap hid

/-- The cells compose by relative tensor products, given the regular bimodule categories up to
paths. -/
theorem composesBimodules_moritaCells (hid : ∀ C : FiniteTensorCat.{w, w, w + 1} k,
      SSet.π₀.mk (identity (d.moritaCells.obj C)) =
        SSet.π₀.mk (d.moritaCells.bimodule (FiniteTensorCat.regularBimodule k C))) :
    d.moritaCells.ComposesBimodules :=
  d.bimoduleComposites.anchor.composesBimodules P.anchoredMap hid

/-- The cells multiply by Deligne products, given the unit up to paths. -/
theorem hasDeligneProduct_moritaCells (hunit : ∀ u : (P.moritaSpace.level 0).Object,
      SSet.π₀.mk (Object.map (P.moritaSpace.levelMap ⟨fun i : Fin 0 ↦ i.elim0⟩) u) =
        SSet.π₀.mk (d.moritaCells.obj (FiniteTensorCat.vect k))) :
    d.moritaCells.HasDeligneProduct :=
  d.productCells.anchor.hasDeligneProduct P.anchoredMap hunit

end TensorMoritaCellData

end Canon
