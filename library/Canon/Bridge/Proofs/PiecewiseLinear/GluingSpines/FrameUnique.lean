/-
The frames of the spines of one manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.BallCollapse

/-!
# All frames of a manifold have one interior

With boundary the frame is the manifold.  For a closed manifold it is the manifold without a ball,
and any two balls leave homeomorphic complements.

## Main results

* `Canon.GluingSpines.nonempty_homeomorph_frames`: the interiors of two frames are homeomorphic.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M : SimplicialComplex ℝ E} {T D T' D' Q Q' : Set E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A ball without its sphere taken out, and then the sphere, takes out the ball. -/
theorem sdiff_sdiff_boundary {X : Set E} (B : SimplicialComplex ℝ E) :
    (X \ (B.space \ (B.boundary 3).space)) \ (B.boundary 3).space = X \ B.space := by
  ext x
  simp only [mem_sdiff, not_and, not_not]
  exact ⟨fun h => ⟨h.1.1, fun hx => h.2 (h.1.2 hx)⟩, fun h =>
    ⟨⟨h.1, fun hx => absurd hx h.2⟩, fun hx => h.2 (space_boundary_subset hx)⟩⟩

/-- The frames of two spines of a connected manifold, as `exists_spineFrame` gives them, have
homeomorphic interiors. -/
theorem nonempty_homeomorph_frames (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (hc : IsConnected M.space) (hF : IsSpineFrame M T D) (hQ : IsSpineRelBoundary T D Q)
    (h : (T = M.space ∧ D = (M.boundary 3).space) ∨ ((M.boundary 3).space = ∅ ∧
      ∃ B : SimplicialComplex ℝ E, B.IsCombinatorialBall 3 ∧ B.space ⊆ M.space ∧
        T = M.space \ (B.space \ (B.boundary 3).space) ∧ D = (B.boundary 3).space))
    (hF' : IsSpineFrame M T' D') (hQ' : IsSpineRelBoundary T' D' Q')
    (h' : (T' = M.space ∧ D' = (M.boundary 3).space) ∨ ((M.boundary 3).space = ∅ ∧
      ∃ B : SimplicialComplex ℝ E, B.IsCombinatorialBall 3 ∧ B.space ⊆ M.space ∧
        T' = M.space \ (B.space \ (B.boundary 3).space) ∧ D' = (B.boundary 3).space)) :
    Nonempty (↥(T \ D) ≃ₜ ↥(T' \ D')) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨he, B, hB, hBM, rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨he', B', hB', hB'M, rfl, rfl⟩
  · exact ⟨Homeomorph.refl _⟩
  · exact absurd hF.nonempty_boundary (he' ▸ not_nonempty_empty)
  · exact absurd hF'.nonempty_boundary (he ▸ not_nonempty_empty)
  · obtain ⟨e⟩ := nonempty_homeomorph_offBall hM hc he hB hBM hQ hB' hB'M hQ'
    exact ⟨((Homeomorph.setCongr (sdiff_sdiff_boundary B)).trans e).trans
      (Homeomorph.setCongr (sdiff_sdiff_boundary B').symm)⟩

end Canon.GluingSpines
