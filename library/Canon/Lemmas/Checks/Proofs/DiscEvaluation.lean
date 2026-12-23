/-
The evaluation map of the diffeomorphism group of the disc.
-/
import Canon.Lemmas.Checks.DiffeoEvaluation
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The evaluation map of the diffeomorphism group of the disc

The case of `Checks.DiffeoEvaluation.exists_equiv_sets` treated by Birman and Brendle: the closed
disc with `n` punctures.

## Main results

* `Checks.DiffeoEvaluation.exists_equiv_sets_disc`: the cosets are the sets of `n` points.
-/

open Surface
open scoped Manifold ContDiff

namespace Checks.DiffeoEvaluation

/-- The cosets of the group of the disc with the punctures
`P` in the group of the disc are the sets of as many points of the open disc. -/
theorem exists_equiv_sets_disc {P : Set (Manifold.ClosedBall 2)} (hP : P.Finite)
    (hPi : ∀ x ∈ P, ‖x.val‖ < 1) :
    ∃ e : diffeoGroup (Manifold.ClosedBall.orientation 2) ∅ ⧸
          (diffeoGroup (Manifold.ClosedBall.orientation 2) P).subgroupOf
            (diffeoGroup (Manifold.ClosedBall.orientation 2) ∅) ≃
        {Q : Set (Manifold.ClosedBall 2) // (∀ x ∈ Q, ‖x.val‖ < 1) ∧ Q.encard = P.encard},
      ∀ h : diffeoGroup (Manifold.ClosedBall.orientation 2) ∅, (e h : Set _) = h.1 '' P := by
  have hI : (𝓡∂ 2).interior (Manifold.ClosedBall 2) = {x | ‖x.val‖ < 1} :=
    Manifold.ClosedBall.interior_eq
  have hc : IsPreconnected ((𝓡∂ 2).interior (Manifold.ClosedBall 2)) := by
    rw [hI, ← Manifold.ClosedBall.isEmbedding_val.isInducing.isPreconnected_image,
      show Manifold.ClosedBall.val '' {x : Manifold.ClosedBall 2 | ‖x.val‖ < 1} =
        Metric.ball 0 1 from ?_]
    · exact (convex_ball 0 1).isPreconnected
    · ext v
      rw [mem_ball_zero_iff]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hv => ⟨Manifold.ClosedBall.mk v hv.le, hv, rfl⟩⟩
  have h := exists_equiv_sets (Manifold.ClosedBall.orientation 2) (by simp) hc hP
    (fun x hx => hI ▸ hPi x hx)
  rw [hI] at h
  exact h

end Checks.DiffeoEvaluation
