/-
Surfaces without a coordinate disc.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints

/-!
# Taking out a coordinate disc and putting it back

A subset of a surface that is a union of open rays in the coordinates of a disc is connected exactly
when the part of it outside a smaller concentric disc is.

## Main results

* `BorderedFloer.isConnected_of_sdiff_disc`: putting the disc back.
* `BorderedFloer.isConnected_sdiff_disc`: taking out the disc.
-/

open Set Metric Topology

noncomputable section

namespace BorderedFloer

variable {X : Type*} [TopologicalSpace X] {e : OpenPartialHomeomorph X ℂ} {O : Set X}

/-- **Putting back a disc.** A set is connected if it is connected outside the disc of radius one
half of a chart and each of its points in this disc is joined in it to the rim by a segment. -/
theorem isConnected_of_sdiff_disc (ht : e.target = ball 0 1)
    (h : IsConnected (O \ e.symm '' ball 0 (1 / 2)))
    (hO : ∀ z ∈ ball (0 : ℂ) (1 / 2), e.symm z ∈ O →
      ∃ w : ℂ, ‖w‖ = 1 / 2 ∧ ∀ v ∈ segment ℝ z w, e.symm v ∈ O) : IsConnected O := by
  obtain ⟨x, hx⟩ := h.nonempty
  refine ⟨⟨x, hx.1⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  by_cases hyD : y ∈ e.symm '' ball 0 (1 / 2)
  · obtain ⟨z, hz, rfl⟩ := hyD
    obtain ⟨w, hw, hv⟩ := hO z hz hy
    have hseg : segment ℝ z w ⊆ e.target := by
      rw [ht]
      exact (convex_ball 0 1).segment_subset (ball_subset_ball (by norm_num) hz)
        (mem_ball_zero_iff.2 (by rw [hw]; norm_num))
    have hwK : e.symm w ∈ O \ e.symm '' ball 0 (1 / 2) := by
      refine ⟨hv w (right_mem_segment ℝ z w), ?_⟩
      rintro ⟨u, hu, huw⟩
      rw [e.symm.injOn (show u ∈ e.target by
        rw [ht]; exact ball_subset_ball (by norm_num) hu) (hseg (right_mem_segment ℝ z w)) huw,
        mem_ball_zero_iff, hw] at hu
      exact lt_irrefl _ hu
    refine ⟨O \ e.symm '' ball 0 (1 / 2) ∪ e.symm '' segment ℝ z w, ?_, Or.inl hx,
      Or.inr ⟨z, left_mem_segment ℝ z w, rfl⟩, ?_⟩
    · rintro v (hv' | ⟨v, hv', rfl⟩)
      exacts [hv'.1, hv v hv']
    · exact h.isPreconnected.union _ hwK ⟨w, right_mem_segment ℝ z w, rfl⟩
        ((convex_segment z w).isPreconnected.image _ (e.continuousOn_symm.mono hseg))
  · exact ⟨_, sdiff_subset, hx, ⟨hy, hyD⟩, h.isPreconnected⟩

/-- The push away from the centre, to the circle of radius one half. -/
def pushOut (z : ℂ) : ℂ := (max 1 (1 / (2 * ‖z‖)) : ℝ) • z

theorem pushOut_of_le {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : pushOut z = z := by
  rw [pushOut, max_eq_left, one_smul]
  rw [div_le_one (by linarith)]
  linarith

theorem norm_pushOut_of_le {z : ℂ} (h0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : ‖pushOut z‖ = 1 / 2 := by
  have h := norm_pos_iff.2 h0
  rw [pushOut, max_eq_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  · field_simp
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem continuousOn_pushOut : ContinuousOn pushOut {0}ᶜ := by
  have h : ContinuousOn (fun z : ℂ => 1 / (2 * ‖z‖)) {0}ᶜ :=
    continuousOn_const.div (by fun_prop) fun z hz => by
      have := norm_pos_iff.2 (show z ≠ 0 from hz)
      positivity
  exact (continuousOn_const.sup h).smul continuousOn_id

variable [T2Space X]

open Classical in
/-- **Taking out a disc.** A connected set stays connected without the disc of radius one half of a
chart if it is open and contains the chart, or if it misses the centre and contains with a point of
the disc the one at the rim on the same ray. -/
theorem isConnected_sdiff_disc (ht : e.target = ball 0 1) (h : IsConnected O)
    (hO : IsOpen O ∧ e.source ⊆ O ∨ e.symm 0 ∉ O ∧
      ∀ z ∈ ball (0 : ℂ) (1 / 2), e.symm z ∈ O → e.symm (pushOut z) ∈ O) :
    IsConnected (O \ e.symm '' ball 0 (1 / 2)) := by
  set D := e.symm '' ball 0 (1 / 2) with hD
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 / 2 → z ∈ e.target := fun hz => by
    rw [ht, mem_ball_zero_iff]
    linarith
  have hDs : D ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hmem (mem_ball_zero_iff.1 hz).le)
  have hDiff : ∀ x ∈ e.source, x ∈ D ↔ ‖e x‖ < 1 / 2 := fun x hx => by
    refine ⟨?_, fun h => ⟨e x, mem_ball_zero_iff.2 h, e.left_inv hx⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [e.right_inv (hmem (mem_ball_zero_iff.1 hz).le)]
    exact mem_ball_zero_iff.1 hz
  have h0D : e.symm 0 ∈ D := ⟨0, mem_ball_self (by norm_num), rfl⟩
  -- without the centre the set is connected
  have h0 : IsConnected (O \ {e.symm 0}) := by
    rcases hO with hO | hO
    · have := FloerAnalysis.Stab.isPreconnected_sdiff_disc e ht le_rfl one_pos hO.1 h.isPreconnected
        hO.2
      rw [closedBall_zero, image_singleton] at this
      have h34 : ((3 / 4 : ℝ) : ℂ) ∈ e.target := by
        rw [ht, mem_ball_zero_iff, Complex.norm_real]
        norm_num
      refine ⟨⟨e.symm ((3 / 4 : ℝ) : ℂ), hO.2 (e.map_target h34), fun h => ?_⟩, this⟩
      have := e.symm.injOn h34 (hmem (by norm_num)) h
      norm_num at this
    · rwa [sdiff_singleton_eq_self hO.1]
  -- push it out of the disc
  let ρ : X → X := fun x => if x ∈ e.source then e.symm (pushOut (e x)) else x
  have hpush : ∀ x ∈ e.source, x ≠ e.symm 0 → e x ≠ 0 ∧ pushOut (e x) ∈ e.target ∧
      1 / 2 ≤ ‖pushOut (e x)‖ := fun x hx hx0 => by
    have hex : e x ≠ 0 := fun h => hx0 (by rw [← h, e.left_inv hx])
    refine ⟨hex, ?_⟩
    rcases le_total (1 / 2) ‖e x‖ with h | h
    · rw [pushOut_of_le h]
      exact ⟨e.map_source hx, h⟩
    · have := norm_pushOut_of_le hex h
      exact ⟨hmem this.le, this.ge⟩
  have hρ : ContinuousOn ρ (O \ {e.symm 0}) := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxs : x ∈ e.source
    · obtain ⟨h1, h2, -⟩ := hpush x hxs hx.2
      have hc : ContinuousAt (fun x => e.symm (pushOut (e x))) x :=
        ContinuousAt.comp (f := fun x => pushOut (e x)) (e.continuousAt_symm h2)
          ((continuousOn_pushOut.continuousAt (isOpen_compl_singleton.mem_nhds h1)).comp
            (e.continuousAt hxs))
      exact hc.congr (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hxs)
        fun y hy => (if_pos hy).symm)
    · have hK : IsClosed (e.symm '' closedBall 0 (1 / 2)) :=
        ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn (e.continuousOn_symm.mono
          fun z hz => hmem (mem_closedBall_zero_iff.1 hz))).isClosed
      refine continuousAt_id.congr (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds ?_)
        fun y hy => ?_)
      · rintro ⟨z, hz, rfl⟩
        exact hxs (e.map_target (hmem (mem_closedBall_zero_iff.1 hz)))
      · by_cases hys : y ∈ e.source
        · simp only [ρ, if_pos hys, id]
          rw [pushOut_of_le, e.left_inv hys]
          by_contra! h
          exact hy ⟨e y, mem_closedBall_zero_iff.2 h.le, e.left_inv hys⟩
        · simp only [ρ, if_neg hys, id]
  convert h0.image ρ hρ
  ext x
  constructor
  · rintro ⟨hx, hxD⟩
    refine ⟨x, ⟨hx, fun h => hxD (h ▸ h0D)⟩, ?_⟩
    by_cases hxs : x ∈ e.source
    · simp only [ρ, if_pos hxs]
      rw [pushOut_of_le (not_lt.1 fun h => hxD ((hDiff x hxs).2 h)), e.left_inv hxs]
    · simp only [ρ, if_neg hxs]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    by_cases hxs : x ∈ e.source
    · obtain ⟨h1, h2, h3⟩ := hpush x hxs hx0
      simp only [ρ, if_pos hxs]
      refine ⟨?_, fun h => ?_⟩
      · rcases hO with hO | hO
        · exact hO.2 (e.map_target h2)
        · by_cases h : ‖e x‖ < 1 / 2
          · exact hO.2 _ (mem_ball_zero_iff.2 h) (by rwa [e.left_inv hxs])
          · rwa [pushOut_of_le (not_lt.1 h), e.left_inv hxs]
      · rw [hDiff _ (e.map_target h2), e.right_inv h2] at h
        exact h3.not_gt h
    · simp only [ρ, if_neg hxs]
      exact ⟨hx, fun h => hxs (hDs h)⟩

end BorderedFloer
