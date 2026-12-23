/-
Maps of pinned spaces at the points given by paths.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedPoints

/-!
# Images of pinned points

The map of pinned spaces of a map of bisimplicial spaces takes the point with given marks and
paths to the image of the point, with the images of the marks and of the paths.

## Main results

* `HigherCat.Bridge.pinnedMap_pinPoint`: **the image of a pinned point.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

noncomputable section

namespace HigherCat.Bridge

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {N a : SimplexCategoryᵒᵖ}
  {y : ((Y.obj N).obj a) _⦋0⦌}

/-- **The image of a pinned point** has the images of the marks and the paths. -/
theorem pinnedMap_pinPoint (φ : Y ⟶ Y') (P : VertexPaths y) {y' : ((Y'.obj N).obj a) _⦋0⦌}
    (P' : VertexPaths y') (hy : ((φ.app N).app a).app (op ⦋0⦌) y = y')
    (hm : ∀ v, mapPoint φ (P.mark v) = P'.mark v)
    (hp : ∀ v, P.path v ≫ (φ.app (op ⦋0⦌)).app a = P'.path v) :
    (((pinnedMap φ).app N).app a).app (op ⦋0⦌) (pinPoint P) = pinPoint P' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (congrArg (fun t => (t.app N).app a) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app N).app a) (markLeg_naturality φ))).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [pinHom, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const hy)
  · refine vertexPower.hom_ext fun v => ?_
    exact congrArg (fun x => (SSet.const x : Δ[0] ⟶ discrete.obj (levelPoint Y' 0))) (hm v)
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    exact vertexPower.hom_ext fun v => hp v

end HigherCat.Bridge
