/-
The ball without graph as a decorated cobordism from the sphere to the empty surface.
-/
import Canon.Lemmas.CGP.HalfFilling
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The ball, from the sphere to the empty surface

A component of a decorated cobordism that meets the incoming end need not be admissible, even if it
misses the outgoing end.  So the ball without graph is a decorated cobordism from the sphere to the
empty surface, although it is none from the empty surface to the sphere.

## Main results

* `CGP.DecoratedCobordism.exists_cap`: the ball without graph.
-/

open BordismB

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r]

/-- **The ball without graph**, with the zero class and any weight, is a decorated cobordism from a
sphere without marked points and with the zero class to the empty surface. -/
theorem exists_cap {S : DecoratedSurface r} (hS : S.surface = ClosedOrientedManifold.sphere 2)
    (hm : S.marks = ∅) (hω : S.cohomologyClass = 0) (n : ℤ) :
    ∃ M : DecoratedCobordism S (DecoratedSurface.empty r), M.weight = n ∧
      M.graph.diagram.graph.ribbons = 0 ∧ M.cohomologyClass = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : BordismB S.surface (DecoratedSurface.empty r).surface,
      ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (Set.range W.inEnd) := by
    rw [hS]
    obtain ⟨W, j₁, j₂, h, -⟩ := CGP.UnitBall.exists_isGluing_ball
    refine ⟨W, fun x => ?_⟩
    have : ConnectedSpace (BordismB.sphere 2).carrier := Manifold.connectedSpace_sphere 3
    obtain ⟨y, hy⟩ := h.exists_inEnd_mem_connectedComponent x
    exact Set.not_disjoint_iff.2 ⟨_, hy, y, rfl⟩
  exact ⟨.ofVoid hm rfl hω rfl W hW n, rfl, rfl, rfl⟩

end CGP.DecoratedCobordism
