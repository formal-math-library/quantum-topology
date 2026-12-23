/-
Adding the boundary of a disc to a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.Jordan.LocallyFlat

/-!
# Adding a circle to a smoothing

## Main results

* `BarNatan.DiskCob3.exists_addsDisc`: the boundary of a disc off a smoothing may be added to it.
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

variable {B : Set ℂ}

/-- The boundary of a disc off a smoothing may be added to the smoothing. -/
theorem exists_addsDisc (S : DiskCob3 B) (g : ℂ ≃ₜ ℂ) (hg : g '' closedBall 0 1 ⊆ ball 0 1)
    (hS : Disjoint S.curve (g '' closedBall 0 1)) : ∃ T, AddsDisc S T (g '' closedBall 0 1) := by
  have hD : IsClosed (g '' closedBall 0 1) := g.isClosedMap _ isClosed_closedBall
  have hf : frontier (g '' closedBall 0 1) = g '' sphere 0 1 := by
    rw [← g.image_frontier, frontier_closedBall _ one_ne_zero]
  have hfD := hD.frontier_subset
  have hJ : Jordan.IsJordanCurve (g '' sphere 0 1) := (Jordan.isJordanCurve_sphere one_pos).image g
  obtain ⟨r, hr, h⟩ := exists_radial S
  obtain ⟨r', hr', h'⟩ := exists_lt_subset_ball hD hg
  refine ⟨⟨S.curve ∪ frontier (g '' closedBall 0 1), isSmoothing_of_radial S.finite S.subset_sphere
    (S.isCompact.isClosed.union isClosed_frontier)
    (union_subset S.subset_closedBall (hfD.trans (hg.trans ball_subset_closedBall)))
    ⟨max r r', max_lt hr hr', fun z hz hz1 => ?_⟩ fun z hz hz1 => ?_⟩, ⟨g, rfl⟩, hg, hS, rfl⟩
  · rw [max_lt_iff] at hz
    rw [← h z hz.1 hz1]
    exact or_iff_left fun h1 => hz.2.not_gt (mem_ball_zero_iff.1 (h' (hfD h1)))
  · rcases hz with hz | hz
    · refine (S.isFlat z hz hz1).of_inter_eq hD.isOpen_compl (disjoint_left.1 hS hz) ?_
      ext w
      exact and_congr_left fun hw => ⟨Or.inl, fun h1 => h1.resolve_right fun h2 => hw (hfD h2)⟩
    · rw [hf] at hz ⊢
      refine (hJ.hasFlatChartAt hz).of_inter_eq S.isCompact.isClosed.isOpen_compl
        (disjoint_right.1 hS (hfD (hf ▸ hz))) ?_
      ext w
      exact and_congr_left fun hw => ⟨Or.inr, fun h1 => h1.resolve_left hw⟩

end BarNatan.DiskCob3
