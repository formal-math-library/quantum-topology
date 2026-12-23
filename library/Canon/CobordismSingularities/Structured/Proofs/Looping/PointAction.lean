import Canon.CobordismSingularities.Collar.Proofs.PointBord
import Canon.CobordismSingularities.Proofs.Looping.SourceAction
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointEquivariance

/-!
# The bordisms of the point datum from rotated bordisms with free boundary

A matrix `g` of `O(d)`, `d = n - (c + 1)`, changes the frames of a bordism with free boundary of
dimension `d + 1` by `diag(g, 1)`.  Its strata as a bordism of the datum of the point of
codimension `c + 1` are then rotated, so the map of the source to the bordisms of the datum
commutes with the actions.

## Main results

* `CobordismSingularities.Looping.pointBordHom_rotate`: the source to the point datum.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (pointDatum pointBordHom sourceSub rotateShapeTuple
  isRotationStableGraphs_pointShape)

noncomputable section

namespace CobordismSingularities.Looping

variable {n c : ℕ}

/-- **The map to the point datum commutes with the rotations.** -/
theorem pointBordHom_rotate (hc : c + 1 ≤ n) {U : Index n} {L : SimplexCategoryᵒᵖ}
    (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
    (p : ((sourceSub (n - (c + 1)) n).toDiagram.obj U).obj L) :
    ((pointBordHom hc).app U).app L
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin (n - (c + 1))) ℝ))
          ((sourceSub (n - (c + 1)) n).toDiagram.obj U) γ p) =
      rotateShapeTuple (X := (pointDatum n c hc).toShape) (isRotationStableGraphs_pointShape hc) γ
        (((pointBordHom hc).app U).app L p) :=
  Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
    Collar.pointGraphs_rotate hc γ (p.1.1.1.2 β) j))

end CobordismSingularities.Looping

end
