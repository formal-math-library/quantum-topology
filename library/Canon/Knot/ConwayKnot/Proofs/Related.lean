/-
The chain from the Conway knot to its companion.
-/
import Canon.Knot.ConwayKnot.Proofs.StartKnot
import Canon.Lemmas.Knot.CompanionChain.First
import Canon.Lemmas.Knot.CompanionChain.Fourth
import Canon.Lemmas.Knot.CompanionChain.Second
import Canon.Lemmas.Knot.CompanionChain.Slides
import Canon.Lemmas.Knot.CompanionChain.StartPair
import Canon.Lemmas.Knot.CompanionChain.Third
import Canon.Lemmas.Knot.CompanionChain.ValidFourth
import Canon.Lemmas.Knot.CompanionChain.ValidStarts

/-!
# The chain from the Conway knot to its companion

## Main results

* `Knot.CompanionChain.relatedStates_finish`: the two ends of the chain are related.
* `Knot.CompanionChain.exists_trace_companion`: if the last companion has nonzero Rasmussen
  invariant, every Conway knot has a partner of nonzero invariant with the same 0-trace.
-/

open scoped Manifold ContDiff
open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- **The ends of the chain are related.** -/
theorem relatedStates_finish : RelatedStates 3 firstStart finish := by
  have hc : 0 < chainScale := by decide
  have h1 := RelatedStates.of_isSlide first_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_firstStart) first_run).2.1
    rfl isValid_secondStart
  have h2 := RelatedStates.of_isSlide second_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_secondStart) second_run).2.1
    rfl isValid_thirdStart
  have h3 := RelatedStates.of_isSlide third_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_thirdStart) third_run).2.1
    rfl isValid_fourthStart
  exact (((((h1.left_run_scale hc rfl (embedded_of_isValid rfl isValid_firstStart) first_run)
    |>.right_run_scale hc second_run).trans h2).right_run_scale hc third_run).trans h3
    |>.right_run_scale hc fourth_run).rotate_right rfl isRotated_finish

/-- **The companion**, granted the invariant of its last polygon. -/
theorem exists_trace_companion
    (hK : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsRoundedBy (realLink (stateLists 1 [finish.getD 1 []])) K →
        rasmussenInvariant K.toSphere ≠ 0) :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o' :=
  exists_trace_companion_of_relatedStates relatedStates_finish
    (f := ⟨![(1 : Fin 3), 2], by decide⟩) (k' := ![0, 1]) isMeridians_start isMeridians_finish
    (by decide) (by decide) pair_run isGeneric_pairEnd crossingSum_pairEnd
    (fun _ => isConwayKnot_conway ⟨3, by decide +kernel⟩) hK

end Knot.CompanionChain
