/-
A smoothing with one circle determines the disc that the circle bounds.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.Jordan.Eilenberg

/-!
# Smoothings with one circle

## Main results

* `BarNatan.DiskCob3.AddsDisc.eq_of_isCircleFree`: a smoothing arises in at most one way from a
  smoothing without circles by adding the boundary of a disc.
-/

open Set Metric

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S S' T : DiskCob3 B} {D D' : Set ℂ}

/-- Discs with the same boundary are equal. -/
theorem AddsDisc.subset_of_frontier_eq (h : AddsDisc S T D) (h' : AddsDisc S' T D')
    (hf : frontier D = frontier D') : D' ⊆ D := by
  obtain ⟨g, rfl⟩ := h.isDisc
  have h1 : IsPreconnected (g '' closedBall 0 1)ᶜ := by
    rw [← image_compl_eq g.bijective]
    exact (Jordan.isPreconnected_compl_closedBall 0 1).image g g.continuous.continuousOn
  intro z hz
  by_contra hz'
  have h2 : ∀ {D : Set ℂ}, D ⊆ ball 0 1 → (2 : ℂ) ∈ Dᶜ := fun hD h2 => by simpa using hD h2
  obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.1 h1 (closure D') (closure D'ᶜ) isClosed_closure
    isClosed_closure (fun w _ => (em (w ∈ D')).imp (subset_closure ·) (subset_closure ·))
    ⟨z, hz', subset_closure hz⟩ ⟨2, h2 h.subset, subset_closure (h2 h'.subset)⟩
  rw [← frontier_eq_closure_inter_closure, ← hf] at hw'
  exact hw (h.frontier_subset hw')

/-- The added circle is one of the two added circles. -/
theorem AddsDisc.frontier_subset_of_isCircleFree (h : AddsDisc S T D) (h' : AddsDisc S' T D')
    (hS' : S'.IsCircleFree) : frontier D ⊆ frontier D' := by
  have h1 := hS'.disjoint_of_subset_union isClosed_frontier S.isCompact.isClosed
    (h.disjoint.mono_right h.frontier_subset).symm
    (by rw [union_comm, ← h.curve_eq, h'.curve_eq]; exact subset_union_left)
    (h.frontier_subset.trans h.subset)
  intro z hz
  have hz' : z ∈ T.curve := h.curve_eq ▸ Or.inr hz
  rw [h'.curve_eq] at hz'
  exact hz'.resolve_left fun h2 => disjoint_left.1 h1 h2 hz

/-- **A smoothing with one circle determines the disc** that the circle bounds. -/
theorem AddsDisc.eq_of_isCircleFree (h : AddsDisc S T D) (h' : AddsDisc S' T D')
    (hS : S.IsCircleFree) (hS' : S'.IsCircleFree) : S = S' ∧ D = D' := by
  have hf := (h.frontier_subset_of_isCircleFree h' hS').antisymm
    (h'.frontier_subset_of_isCircleFree h hS)
  refine ⟨?_, (h'.subset_of_frontier_eq h hf.symm).antisymm (h.subset_of_frontier_eq h' hf)⟩
  have key : ∀ {S : DiskCob3 B} {D : Set ℂ}, AddsDisc S T D → S.curve = T.curve \ frontier D :=
    fun h => by
      rw [h.curve_eq, union_sdiff_right]
      exact (h.disjoint.mono_right h.frontier_subset).sdiff_eq_left.symm
  have h1 : S.curve = S'.curve := by rw [key h, key h', hf]
  cases S
  cases S'
  obtain rfl : _ = _ := h1
  rfl

end BarNatan.DiskCob3
