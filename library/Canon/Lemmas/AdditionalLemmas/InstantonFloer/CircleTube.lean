import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Bundle

/-!
# Tubes round the closed components of the curve of a cobordism

The closed components of the curve of a cobordism of based links have a bundle of discs normal to
the surface, with the real axes in the direction of the normal field.

## Main result

* `AdditionalLemmas.exists_isCircleTube`: the bundle exists, and it misses a given closed set.
-/

open Set Topology Filter InstantonFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- **Every family of closed components has a tube** that misses a given closed set. -/
theorem exists_isCircleTube {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) (A : Set c.W)
    (hA : IsClosed A) (hd : Disjoint c.circles A) :
    ∃ D, Disjoint (range D) A ∧ IsCircleTube c D := by
  obtain ⟨U, V, hU, hCU, hV, hVn⟩ := c.smooth_circleNormal
  have hi : ∀ x ∈ c.circles, (𝓡∂ (3 + 1)).IsInteriorPoint x := by
    intro x hx
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    exact disjoint_left.1 c.disjoint_circles hx (.inr (c.range_incl.symm.subset hb))
  obtain ⟨D, hD0, hD, hδ⟩ := NormalDiscs.exists_discs c.isClosed_circles hi c.isSmooth_circles hU
    hCU hV (fun x hx => by
      rw [hVn ⟨x, hx⟩]
      exact c.isNormal_circleNormal ⟨x, hx⟩) hA hd.symm
  obtain ⟨δ, hδ, hδ0⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  obtain ⟨M, hM, rfl⟩ : ∃ M > 0, M⁻¹ = δ := ⟨δ⁻¹, inv_pos.2 hδ0, inv_inv δ⟩
  have h : NormalDiscs.IsStraightFamily c.surface c.circles D M⁻¹ := fun x hx => (hδ x hx).2
  refine ⟨fun p => D p.1 (radialSqueeze M p.2), ?_, h.isPlaneBundle hM, fun x => ?_, fun x => ?_,
    fun x => ?_, fun x z hz => ?_, h.isStraightTube hM⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩
    exact (hδ p.1 p.1.2).1 _ (norm_radialSqueeze_lt hM _)
  · show D x (radialSqueeze M 0) = x
    rw [radialSqueeze_zero, hD0]
  · ext z
    refine (h.mem_surface_iff x.2 (norm_radialSqueeze_lt hM z)).trans ?_
    exact ⟨fun h => radialSqueeze_injective M (h.trans (radialSqueeze_zero M).symm),
      fun h => (congrArg _ h).trans (radialSqueeze_zero M)⟩
  · obtain ⟨B, hB, hB1⟩ := hD x x.2
    refine (DFunLike.congr_fun (NormalDiscs.hasMFDerivAt_squeeze hB M).mfderiv (1 : ℂ)).trans ?_
    exact hB1.trans (hVn x)
  · obtain ⟨B, hB, -⟩ := hD x x.2
    have h1 := h.isNormalVector hδ0 x.2 (hD0 x) hB hz
    rwa [← (NormalDiscs.hasMFDerivAt_squeeze hB M).mfderiv] at h1

end AdditionalLemmas
