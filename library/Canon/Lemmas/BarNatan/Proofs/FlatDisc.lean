/-
Locally flat discs in the ball are tame.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BallDisc
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.Links3.Proofs.Manifold3.ProperSurface
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided

/-!
# Locally flat discs in the ball

A locally flat disc in the ball that meets the sphere in its rim, at right angles, is simply
connected and so it has a collar on both sides.  A disc with such a collar cuts the ball into two
balls and is the flat disc in suitable coordinates.

## Main results

* `FurtherTheory.TameDisc.isTame_of_isProperSubmanifold`: locally flat discs are tame.
-/

open Set Metric Topology TopManifold Canon.DiscInBall

namespace FurtherTheory.TameDisc

/-- **Locally flat discs in the ball are tame**: a proper submanifold of the ball that is a closed
disc is the image of the flat disc under a homeomorphism of the ball. -/
theorem isTame_of_isProperSubmanifold {D : Set Ball} (hD : IsProperSubmanifold 3 2 D)
    (k : D ≃ₜ closedBall (0 : ℂ) 1) : IsTame D := by
  let e : closedBall (0 : Plane) 1 ≃ₜ D := Complex.closedBallHomeomorphEuclidean.symm.trans k.symm
  have hB : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hDc : IsCompact D := isCompact_iff_compactSpace.2 e.compactSpace
  have : ContractibleSpace D := by
    have : ContractibleSpace (closedBall (0 : Plane) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    exact e.symm.contractibleSpace
  obtain ⟨b, hb, hb0⟩ := NormalSurfaces.Haken.Hierarchy.isTwoSided_of_simplyConnected
    Canon.isTopologicalManifoldWithBoundary_closedBall hDc
    (Published3.Links.isProperlyEmbeddedSurface_iff.2 hD)
  obtain ⟨g, hg⟩ : ∃ g : ℝ ≃ₜ Ioo (-1 : ℝ) 1, g 0 = ⟨0, by norm_num⟩ :=
    ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph, Subtype.ext <| by
      simp only [orderIsoIooNegOneOne]
      exact zero_div _⟩
  -- the collar, with the coordinates of the disc
  let c : closedBall (0 : Plane) 1 × ℝ → Ball := b ∘ e.prodCongr g
  have hc : IsOpenEmbedding c := hb.comp (e.prodCongr g).isOpenEmbedding
  have hc0 : ∀ z, c (z, 0) = e z := fun z => by
    change b (e z, g 0) = _
    rw [hg, hb0]
  have hcn : ∀ p, ‖(c p : Space)‖ = 1 ↔ ‖(p.1 : Plane)‖ = 1 := fun p => by
    have : Nonempty (closedBall (0 : Plane) 1 × ℝ) := ⟨p⟩
    exact Canon.mem_manifoldBoundary_closedBall_iff.symm.trans <|
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (hc.toOpenPartialHomeomorph c)
        (mem_univ p)).symm.trans <|
      Canon.isTopologicalManifoldWithBoundary_closedBall.mem_manifoldBoundary_prod_real_iff.trans
        Canon.mem_manifoldBoundary_closedBall_iff
  obtain ⟨h, -, hh⟩ := SkeinStructure.Guts.exists_homeomorph_equator hc hcn
  have hheight : ∀ x : Space, height x = x 2 := fun x => by simp [height, Canon.planeProdLine]
  refine ⟨h.symm, ?_⟩
  rw [h.image_symm]
  ext x
  change (h x : Space) 2 = 0 ↔ _
  rw [← hheight]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have : h x = h (c (⟨flat (h x : Space), mem_closedBall_zero_iff.2
        ((norm_flat_le _).trans (mem_closedBall_zero_iff.1 (h x).2))⟩, 0)) :=
      Subtype.ext (by rw [hh, ← hx, pt_flat_height])
    rw [h.injective this, hc0]
    exact (e _).2
  · have : x = c (e.symm ⟨x, hx⟩, 0) := by rw [hc0, e.apply_symm_apply]
    rw [this, hh, height_pt]

end FurtherTheory.TameDisc
