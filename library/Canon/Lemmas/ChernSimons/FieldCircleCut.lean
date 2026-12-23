/-
The product field on the circle times a surface, and its cut along the surface.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CircleProductCut
import Canon.Lemmas.ChernSimons.FieldProduct
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# A closed field cut along a surface

For a group of units the product field on `S¹ × M` has empty boundary, and cut along `{1} × M`
it is the product field on the cylinder `[0, 1] × M`.

## Main results

* `ChernSimons.UnitsProduct.circleField`: the closed field.
* `ChernSimons.UnitsProduct.circleCut`: its cut along the product field on `M`.
-/

open Bundle MulOpposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UnitsProduct

attribute [local instance] PrincipalBundle.rightMulAction

variable (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (M : BordismB.ClosedOrientedManifold 2)

/-- The product field on `S¹ × M`, with the empty boundary. -/
@[reducible] def circleField : ThreeManifoldField 𝓘(ℝ, R) Rˣ :=
  threeField R (BordismB.CircleProduct.orientation M) (BordismB.ClosedOrientedManifold.empty 2)
    (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
      (Set.range_eq_empty _).trans (BordismB.CircleProduct.boundary_eq_empty M).symm,
      fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩

/-- The product field on `S¹ × M` cut along `{1} × M` is the one on the cylinder. -/
@[reducible] def circleCut : (circleField R M).Cut (surfaceField R M) where
  embedding := BordismB.CircleProduct.embedding M
  embeddingMap := Prod.map (BordismB.CircleProduct.embedding M) id
  embeddingMap_mem := PrincipalBundle.prodMap_pullback_productUnitsForm (𝓡 2) (𝓡∂ 3)
    (BordismB.CircleProduct.contMDiff_embedding M)
  proj_embeddingMap _ := rfl
  cut := cylinderField R M
  glue := BordismB.CircleProduct.glue M
  preserves := BordismB.CircleProduct.preserves_glue M
  glueMap := Prod.map (BordismB.CircleProduct.glue M) id
  glueMap_mem := PrincipalBundle.prodMap_pullback_productUnitsForm (𝓡∂ 3) (𝓡∂ 3)
    (BordismB.CircleProduct.contMDiff_glue M)
  proj_glueMap _ := rfl
  old := surfaceHom R (M := BordismB.ClosedOrientedManifold.empty 2) (N := M.sum M.reverse)
    (f := fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    fun x => isEmptyElim x
  plus := surfaceHom R (M := M) (N := M.sum M.reverse) ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _)
  minus := surfaceHom R (M := M.reverse) (N := M.sum M.reverse) ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _)
  isCutAlong := BordismB.CircleProduct.isCutAlong_glue M
  glue_old := funext fun x => isEmptyElim x
  glueMap_old := funext fun q => isEmptyElim q.1
  glueMap_plus := funext fun q =>
    Prod.ext (BordismB.CircleProduct.glue_outEnd M q.1).1 rfl
  glueMap_minus := funext fun q =>
    Prod.ext (BordismB.CircleProduct.glue_outEnd M q.1).2 rfl

/-- The boundary of the cylinder over a non-empty surface is not empty. -/
theorem nonempty_cylinderField_boundary [Nonempty M.carrier] :
    Nonempty (cylinderField R M).boundary.surface.carrier :=
  ⟨Sum.inl (Classical.arbitrary M.carrier)⟩

end ChernSimons.UnitsProduct
