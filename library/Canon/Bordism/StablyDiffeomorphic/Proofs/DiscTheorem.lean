/-
The disc theorem in the interior of a connected bordism.
-/
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# The disc theorem in a bordism

In a connected bordism any two positively oriented balls in the interior correspond on their
closed unit balls under an orientation-preserving diffeomorphism which fixes the ends.

## Main results

* `BordismB.IsBall.exists_move_eqOn`: the disc theorem.
* `BordismB.IsPuncture.equiv`: a puncture does not depend on the ball.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- **The disc theorem in a bordism.**  Two balls in a connected bordism correspond on their
closed unit balls under a move. -/
theorem IsBall.exists_move_eqOn [ConnectedSpace W.carrier]
    {i i' : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier} (hi : W.IsBall i) (hi' : W.IsBall i') :
    ∃ g : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier, W.IsMove g ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, g (i v) = i' v := by
  have hint : IsPreconnected ((𝓡∂ (m + 1)).interior W.carrier) := by
    have := Manifold.connectedSpace_interior (J := 𝓡∂ (m + 1)) (F := W.carrier)
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨g, hgo, ⟨K, -, hKW, hgK⟩, hgi⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    W.orientation (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hint (fun x hx => hx)
    hi.1 hi.2.1 hi.2.2 hi.isInteriorPoint hi'.1 hi'.2.1 hi'.2.2 hi'.isInteriorPoint
  exact ⟨g, ⟨hgo _, fun x hx => hgK x fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKW h) hx⟩, hgi⟩

variable {W : BordismB (ClosedOrientedManifold.empty m) N}
  {i i' : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}

/-- **Punctures do not depend on the ball.** -/
theorem IsPuncture.equiv [ConnectedSpace W.carrier]
    {V V' : BordismB (ClosedOrientedManifold.sphere m) N} (h : W.IsPuncture i V)
    (h' : W.IsPuncture i' V') : V.Equiv V' := by
  obtain ⟨g, hg, hgi⟩ := h.1.exists_move_eqOn h'.1
  obtain ⟨-, j, hj, hr, hin, hend⟩ := h.map g hg.1 fun y => hg.2 _ (outEnd_mem_boundary W y)
  obtain ⟨-, j', hj', hr', hin', hend'⟩ := h'
  refine hj.equiv hj' ?_ (fun z => ?_) fun y => (hend y).trans (hend' y).symm
  · rw [hr, hr']
    exact congrArg compl (Set.EqOn.image_eq fun v hv => hgi v (ball_subset_closedBall hv))
  · exact (hin z).trans ((hgi _ (sphere_subset_closedBall z.2)).trans (hin' z).symm)

end BordismB
