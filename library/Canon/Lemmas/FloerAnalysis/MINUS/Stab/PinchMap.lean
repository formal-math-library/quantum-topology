/-
The map of the model of a stabilised surface to the torus that pinches the old piece.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The pinch

The model of a stabilised surface maps to the torus by the identity on the new piece and, on the
old piece, by a function `g` read in the coordinate at the puncture, which agrees with the rule of
the gluing where the two pieces meet.  For `g` a cut-off multiple of `1 / ζ` the old piece outside
a small disc goes to the puncture.  Differentiability, holomorphicity and the bound on the
derivative come from those of `g`.

## Main definitions

* `FloerAnalysis.Stab.pinchMap c g`: the map.
* `FloerAnalysis.Stab.IsPinchFunction c g`: what is asked of `g`.

## Main results

* `FloerAnalysis.Stab.IsPinchFunction.{continuous, contMDiff, pinchMap_oldMap}`: the map is
  continuous and smooth and is `g` on the old piece.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

open Classical in
/-- The pinch: the identity on the new piece and, elsewhere, the point of the torus with
coordinate `g` at the puncture. -/
def pinchMap (g : X → ℂ) (z : ModelSurface c) : AngleTorus :=
  if z ∈ (newMap c).target then (newMap c).symm z
  else (torusCoordinates.coord 0).symm (g ((oldMap c).symm z))

/-- A function that can be read at the puncture: smooth on the old piece, with values in the disc
of radius four, and equal to the rule of the gluing where the pieces meet. -/
structure IsPinchFunction (g : X → ℂ) : Prop where
  /-- It is smooth on the old piece. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (oldMap c).source
  /-- Its values are in the disc. -/
  norm_lt : ∀ x ∈ (oldMap c).source, ‖g x‖ < 4
  /-- It is the inverse of the coordinate where the pieces meet. -/
  eq_inv : ∀ x ∈ (oldMap c).source, x ∈ (c.coord 0).source → g x = (c.coord 0 x)⁻¹

/-- On the new piece the pinch is the identity. -/
theorem pinchMap_newMap (g : X → ℂ) {y : AngleTorus} (hy : y ∈ (newMap c).source) :
    pinchMap c g (newMap c y) = y := by
  rw [pinchMap, if_pos ((newMap c).map_source hy), (newMap c).left_inv hy]

variable {c} {g : X → ℂ} (hg : IsPinchFunction c g)
include hg

/-- On the old piece the pinch is `g`, read at the puncture. -/
theorem IsPinchFunction.pinchMap_oldMap {x : X} (hx : x ∈ (oldMap c).source) :
    pinchMap c g (oldMap c x) = (torusCoordinates.coord 0).symm (g x) := by
  by_cases h : oldMap c x ∈ (newMap c).target
  · obtain ⟨hxc, -, hy, hy'⟩ := coord_of_oldMap_eq_newMap c hx ((newMap c).map_target h)
      ((newMap c).right_inv h).symm
    rw [pinchMap, if_pos h, hg.eq_inv x hx hxc, ← hy', (torusCoordinates.coord 0).left_inv hy]
  · rw [pinchMap, if_neg h, (oldMap c).left_inv hx]

/-- The coordinate of the pinch of a point of the old piece is `g`. -/
theorem IsPinchFunction.coord_pinchMap_oldMap {x : X} (hx : x ∈ (oldMap c).source) :
    torusCoordinates.coord 0 (pinchMap c g (oldMap c x)) = g x := by
  rw [hg.pinchMap_oldMap hx, (torusCoordinates.coord 0).right_inv]
  rw [torusCoordinates_target, mem_ball_zero_iff]
  exact hg.norm_lt x hx

/-- The pinch is smooth. -/
theorem IsPinchFunction.contMDiff :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pinchMap c g) := by
  intro z
  rcases mem_oldMap_target_or c z with hz | hz
  · have hsub : MapsTo g (oldMap c).source (torusCoordinates.coord 0).target := fun x hx => by
      rw [torusCoordinates_target, mem_ball_zero_iff]
      exact hg.norm_lt x hx
    have hcoord : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (torusCoordinates.coord 0).symm
        (torusCoordinates.coord 0).target :=
      contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas (torusCoordinates.coord_mem 0))
    refine (((hcoord.comp (hg.contMDiffOn.comp (contMDiffOn_real (contMDiffOn_oldMap c).2)
      fun w hw => (oldMap c).map_target hw) fun w hw => hsub ((oldMap c).map_target hw))).congr
      fun w hw => ?_).contMDiffAt ((oldMap c).open_target.mem_nhds hz)
    rw [Function.comp_apply, Function.comp_apply, ← hg.pinchMap_oldMap ((oldMap c).map_target hw),
      (oldMap c).right_inv hw]
  · refine ((contMDiffOn_real (contMDiffOn_newMap c).2).congr fun w hw => ?_).contMDiffAt
      ((newMap c).open_target.mem_nhds hz)
    rw [pinchMap, if_pos hw]

/-- The pinch is continuous. -/
theorem IsPinchFunction.continuous : Continuous (pinchMap c g) :=
  hg.contMDiff.continuous

end FloerAnalysis.Stab
