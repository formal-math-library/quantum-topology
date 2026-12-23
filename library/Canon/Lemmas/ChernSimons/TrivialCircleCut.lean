/-
The fields of the trivial group on the circle times a surface, and the cut along the surface.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CircleProductCut
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# A cut along a surface over the trivial group

For the trivial group, to which the universal data with values `a` belong, the field on `S¹ × M`
cut along `{1} × M` is the field on the cylinder `[0, 1] × M`.

## Main results

* `ChernSimons.TrivialGroup.circleField`, `ChernSimons.TrivialGroup.cylinderThreeField`
* `ChernSimons.TrivialGroup.circleCut`
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

variable (M : BordismB.ClosedOrientedManifold 2)

/-- The field of the trivial group on `S¹ × M`, with the empty boundary. -/
@[reducible] def circleField : ThreeManifoldField (𝓡 0) Unit where
  carrier := BordismB.CircleProduct.Carrier M
  orientation := BordismB.CircleProduct.orientation M
  EP := EuclideanSpace ℝ (Fin 3)
  HP := EuclideanHalfSpace 3
  IP := 𝓡∂ 3
  bundle := bundle (BordismB.CircleProduct.Carrier M)
  isSmooth := isSmooth (BordismB.CircleProduct.Carrier M) (𝓡∂ 3)
  connection := 0
  isConnection := isConnection (BordismB.CircleProduct.Carrier M) (𝓡∂ 3)
  boundary := emptySurfaceField
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    (Set.range_eq_empty _).trans (BordismB.CircleProduct.boundary_eq_empty M).symm,
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  restriction q := isEmptyElim q
  mem_connectionMaps := mem_connectionMaps fun x => isEmptyElim x
  proj_restriction q := isEmptyElim q

/-- The field of the trivial group on the cylinder over `M`. -/
@[reducible] def cylinderThreeField : ThreeManifoldField (𝓡 0) Unit where
  carrier := (BordismB.CircleProduct.cylinderBend M).carrier
  orientation := (BordismB.CircleProduct.cylinderBend M).orientation
  EP := EuclideanSpace ℝ (Fin 3)
  HP := EuclideanHalfSpace 3
  IP := 𝓡∂ 3
  bundle := bundle (BordismB.CircleProduct.cylinderBend M).carrier
  isSmooth := isSmooth (BordismB.CircleProduct.cylinderBend M).carrier (𝓡∂ 3)
  connection := 0
  isConnection := isConnection (BordismB.CircleProduct.cylinderBend M).carrier (𝓡∂ 3)
  boundary := surfaceField (M.sum M.reverse)
  incl := (BordismB.CircleProduct.cylinderBend M).outEnd
  contMDiff_incl := (BordismB.CircleProduct.cylinderBend M).contMDiff_outEnd
  isBoundary := (BordismB.CircleProduct.cylinderBend M).isBoundary_outEnd_of_empty
  restriction := (BordismB.CircleProduct.cylinderBend M).outEnd
  mem_connectionMaps := mem_connectionMaps (BordismB.CircleProduct.cylinderBend M).contMDiff_outEnd
  proj_restriction _ := rfl

/-- The field on `S¹ × M` cut along `{1} × M` is the field on the cylinder. -/
@[reducible] def circleCut : (circleField M).Cut (surfaceField M) where
  embedding := BordismB.CircleProduct.embedding M
  embeddingMap := BordismB.CircleProduct.embedding M
  embeddingMap_mem := mem_connectionMaps (BordismB.CircleProduct.contMDiff_embedding M)
  proj_embeddingMap _ := rfl
  cut := cylinderThreeField M
  glue := BordismB.CircleProduct.glue M
  preserves := BordismB.CircleProduct.preserves_glue M
  glueMap := BordismB.CircleProduct.glue M
  glueMap_mem := mem_connectionMaps (BordismB.CircleProduct.contMDiff_glue M)
  proj_glueMap _ := rfl
  old := emptyHom emptySurfaceField _
  plus :=
    { base := Sum.inl
      contMDiff_base := ContMDiff.inl
      injective_base := Sum.inl_injective
      preserves := Manifold.Orientation.preserves_inl _ _
      map := Sum.inl
      mem_connectionMaps := mem_connectionMaps ContMDiff.inl
      proj_map := fun _ => rfl }
  minus :=
    { base := Sum.inr
      contMDiff_base := ContMDiff.inr
      injective_base := Sum.inr_injective
      preserves := Manifold.Orientation.preserves_inr _ _
      map := Sum.inr
      mem_connectionMaps := mem_connectionMaps ContMDiff.inr
      proj_map := fun _ => rfl }
  isCutAlong := BordismB.CircleProduct.isCutAlong_glue M
  glue_old := funext fun x => isEmptyElim x
  glueMap_old := funext fun q => isEmptyElim q
  glueMap_plus := funext fun q => (BordismB.CircleProduct.glue_outEnd M q).1
  glueMap_minus := funext fun q => (BordismB.CircleProduct.glue_outEnd M q).2

end ChernSimons.TrivialGroup
