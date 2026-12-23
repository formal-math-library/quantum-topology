/-
Small discs about the points of a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.SpanningArc

/-!
# Small windows

Every point of the open disc has arbitrarily small discs about it that miss a given smoothing, if
the point does, and that it cuts in a diameter otherwise.

## Main results

* `BarNatan.DiskCob3.exists_window`
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

/-- **Windows.**  A point of the open disc has small discs about it which miss the smoothing, if the
point is not on it, and which the smoothing meets in the real diameter, if the point is on it. -/
theorem exists_window {B O : Set ℂ} (S : DiskCob3 B) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1)
    (hO : O ∈ 𝓝 x) : ∃ g : ℂ ≃ₜ ℂ, g 0 = x ∧ g '' closedBall 0 1 ⊆ O ∩ ball 0 1 ∧
      (x ∉ S.curve → Disjoint S.curve (g '' closedBall 0 1)) ∧
      (x ∈ S.curve → ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.curve ↔ z.im = 0) := by
  have hU : O ∩ ball 0 1 ∈ 𝓝 x := Filter.inter_mem hO (isOpen_ball.mem_nhds hx)
  by_cases hxS : x ∈ S.curve
  · obtain ⟨ρ, hρ, hρU, hρ0, hρS⟩ := exists_coordinates
      (S.isFlat x hxS (mem_ball_zero_iff.1 hx)) hxS isOpen_interior
      (mem_interior_iff_mem_nhds.2 hU)
    obtain ⟨g, hg⟩ := Jordan.exists_homeomorph_extend_cell (Jordan.isJordanCurve_sphere one_pos)
      hρ.continuous.continuousOn hρ.injective.injOn
    rw [Jordan.cell_sphere one_pos] at hg
    refine ⟨g, (hg (mem_closedBall_self zero_le_one)).trans hρ0, ?_, fun h => absurd hxS h,
      fun _ z hz => by rw [hg hz, hρS]⟩
    rw [hg.image_eq]
    exact (image_subset_range _ _).trans (hρU.trans interior_subset)
  · obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem hU (S.isCompact.isClosed.isOpen_compl.mem_nhds hxS))
    have h1 : (fun z : ℂ => x + r • z) '' closedBall 0 1 = closedBall x r :=
      (image_image _ _ _).symm.trans (affinity_unitClosedBall hr.le x)
    refine ⟨(Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x), ?_, ?_, fun _ => ?_,
      fun h' => absurd h' hxS⟩
    · simp
    · exact h1.subset.trans fun z hz => (h hz).1
    · exact disjoint_left.2 fun z hz hz' => (h (h1.subset hz')).2 hz

end BarNatan.DiskCob3
