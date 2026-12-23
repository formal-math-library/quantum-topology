/-
Discs bounded by curves that were pushed upwards in a chart at a boundary point.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Chart
import Canon.Lemmas.Skein.HalfDiscSide
import Mathlib.Analysis.Complex.Basic

/-!
# Discs and pushes

A push upwards in a chart at a boundary point leaves out a part of the surface all of whose points
can be joined to the boundary without meeting its image.  So a disc embedded in the surface whose
boundary circle lies in the image of the push lies in the image, and comes from a disc whose
boundary circle is the circle before the push.

## Main results

* `Export.BoundaryPush.IsProfile.range_subset`: the disc lies in the image.
-/

open Set Filter Metric
open scoped Manifold Topology

noncomputable section

namespace Export.BoundaryPush

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The image of the open disc under an embedding of the closed disc is open, and interior. -/
theorem isOpen_image_ball {e : closedBall (0 : ℂ) 1 → S} (he : Continuous e)
    (hi : Function.Injective e) :
    IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) ∧
      ∀ x ∈ e '' {z | ‖(z : ℂ)‖ < 1}, (𝓡∂ 2).IsInteriorPoint x := by
  classical
  let F : ℂ → S := fun u => if h : u ∈ closedBall (0 : ℂ) 1 then e ⟨u, h⟩ else e ⟨0, by simp⟩
  have hF : ∀ u (h : u ∈ closedBall (0 : ℂ) 1), F u = e ⟨u, h⟩ := fun u h => dif_pos h
  have hFc : ContinuousOn F (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (he.comp (continuous_subtype_val.subtype_mk fun u : ball (0 : ℂ) 1 =>
      ball_subset_closedBall u.2)).congr fun u => ?_
    exact (hF u (ball_subset_closedBall u.2)).symm
  have himg : F '' ball 0 1 = e '' {z | ‖(z : ℂ)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, ball_subset_closedBall hu⟩, mem_ball_zero_iff.1 hu,
        (hF u (ball_subset_closedBall hu)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_ball_zero_iff.2 hz, hF z z.2⟩
  have h := HalfDiscSide.isOpen_image_and_subset_interior Complex.finrank_real_complex isOpen_ball
    hFc fun u hu v hv huv => by
      rw [hF u (ball_subset_closedBall hu), hF v (ball_subset_closedBall hv)] at huv
      exact congrArg Subtype.val (hi huv)
  rw [himg] at h
  exact ⟨h.1, fun x hx => h.2 hx⟩

variable {M : Set S} {b : S} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ}

/-- A point left out by the push is in the chart, and so are the points below it, and they are
left out as well. -/
theorem IsProfile.notMem_range_of_below (h : IsProfile M b K χ) (hs : s ∈ Icc (0 : ℝ) 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ K)
    (hr : (extChartAt (𝓡∂ 2) b).symm y ∉ range (push b χ s)) {r : ℝ} (hr1 : r ∈ Icc (0 : ℝ) 1) :
    (extChartAt (𝓡∂ 2) b).symm (y - (r * y 0) • up) ∉ range (push b χ s) := by
  rintro ⟨x, hx⟩
  have hyr : y - (r * y 0) • up ∈ (extChartAt (𝓡∂ 2) b).target :=
    h.subset_target (h.sub_mem y hy r hr1)
  have hxs : x ∈ (extChartAt (𝓡∂ 2) b).source := by
    by_contra hxs
    rw [push_of_notMem hxs] at hx
    exact hxs (hx ▸ (extChartAt (𝓡∂ 2) b).map_target hyr)
  have h1 := h.extChartAt_push hs hxs
  rw [hx, (extChartAt (𝓡∂ 2) b).right_inv hyr] at h1
  set w := extChartAt (𝓡∂ 2) b x with hw
  -- the height of `y` above the point `w`
  set a : ℝ := s * χ w + r * y 0 with ha
  have hya : y = w + a • up := by
    rw [ha, add_smul, ← add_assoc, ← h1, sub_add_cancel]
  have hw0 : 0 ≤ w 0 := (chartAt (EuclideanHalfSpace 2) b x).2
  have hy0 : y 0 = w 0 + a := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hya
    simpa using this
  have hyn : 0 ≤ y 0 := by
    have h2 := h.subset_target hy
    rw [← (extChartAt (𝓡∂ 2) b).right_inv h2]
    exact (chartAt (EuclideanHalfSpace 2) b _).2
  have ha0 : 0 ≤ a := add_nonneg (mul_nonneg hs.1 (h.nonneg _)) (mul_nonneg hr1.1 hyn)
  -- a point between `w` and `y` which is pushed to `y`
  have hcont : ContinuousOn (fun c : ℝ => c + s * χ (w + c • up)) (Icc 0 a) := by
    have := h.continuous_profile
    fun_prop
  obtain ⟨c, hc, hca⟩ := intermediate_value_Icc ha0 hcont (show a ∈ Icc _ _ by
    refine ⟨?_, le_add_of_nonneg_right (mul_nonneg hs.1 (h.nonneg _))⟩
    rw [zero_smul, add_zero, zero_add]
    exact le_add_of_nonneg_right (mul_nonneg hr1.1 hyn))
  have hcK : w + c • up ∈ K := by
    rcases hyn.eq_or_lt with h0 | h0
    · have : c = a := le_antisymm hc.2 (by linarith [hc.1])
      rwa [this, ← hya]
    · have h2 := h.sub_mem y hy ((a - c) / y 0)
        ⟨div_nonneg (by linarith [hc.2]) hyn, (div_le_one h0).2 (by linarith [hc.1])⟩
      rw [div_mul_cancel₀ _ h0.ne'] at h2
      have h3 : y - (a - c) • up = w + c • up := by
        rw [hya]
        module
      rwa [h3] at h2
  refine hr ⟨(extChartAt (𝓡∂ 2) b).symm (w + c • up), ?_⟩
  rw [push_of_mem ((extChartAt (𝓡∂ 2) b).map_target (h.subset_target hcK)),
    (extChartAt (𝓡∂ 2) b).right_inv (h.subset_target hcK), add_assoc, ← add_smul,
    show c + s * χ (w + c • up) = a from hca, ← hya]

/-- **A disc whose boundary circle lies in the image of a push lies in the image.** -/
theorem IsProfile.range_subset [T2Space S] (h : IsProfile M b K χ) (hs : s ∈ Icc (0 : ℝ) 1)
    {e : closedBall (0 : ℂ) 1 → S} (he : Continuous e) (hi : Function.Injective e)
    (hc : e '' {z | ‖(z : ℂ)‖ = 1} ⊆ range (push b χ s)) : range e ⊆ range (push b χ s) := by
  rintro _ ⟨z, rfl⟩
  by_contra hz
  have hz1 : ‖(z : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 =>
    hz (hc (mem_image_of_mem e h1))
  obtain ⟨y, hy, hyz⟩ : e z ∈ (extChartAt (𝓡∂ 2) b).symm '' K := by
    by_contra h1
    exact hz ⟨e z, h.push_of_notMem_image h1⟩
  rw [← hyz] at hz
  obtain ⟨hV, hVi⟩ := isOpen_image_ball he hi
  -- the segment from the point down to the boundary
  set f : ℝ → S := fun r => (extChartAt (𝓡∂ 2) b).symm (y - (r * y 0) • up) with hf
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, y - (r * y 0) • up ∈ (extChartAt (𝓡∂ 2) b).target :=
    fun r hr => h.subset_target (h.sub_mem y hy r hr)
  have hfc : ContinuousOn f (Icc 0 1) :=
    (continuousOn_extChartAt_symm b).comp (by fun_prop) hmem
  have hsub : f '' Icc 0 1 ⊆ e '' {z | ‖(z : ℂ)‖ < 1} ∪ (range e)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    by_cases h1 : f r ∈ range e
    · obtain ⟨w, hw⟩ := h1
      refine Or.inl ⟨w, (mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h2 => ?_, hw⟩
      exact h.notMem_range_of_below hs hy hz hr (hc ⟨w, h2, hw⟩)
    · exact Or.inr h1
  have hdisj : Disjoint (e '' {z | ‖(z : ℂ)‖ < 1}) (range e)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_subset_range _ _)
  have h1 := (isPreconnected_Icc.image f hfc).subset_left_of_subset_union hV
    (isCompact_range he).isClosed.isOpen_compl hdisj hsub
    ⟨f 0, mem_image_of_mem f (left_mem_Icc.2 zero_le_one), z, hz1, by
      show e z = (extChartAt (𝓡∂ 2) b).symm (y - (0 * y 0) • up)
      rw [zero_mul, zero_smul, sub_zero, hyz]⟩
  have h2 := hVi _ (h1 (mem_image_of_mem f (right_mem_Icc.2 zero_le_one)))
  have h3 := (extChartAt (𝓡∂ 2) b).map_target (hmem 1 (right_mem_Icc.2 zero_le_one))
  rw [extChartAt_source] at h3
  have h4 := (Manifold.isInteriorPoint_iff_pos _ h3).1 h2
  have h5 : (extChartAt (𝓡∂ 2) b (f 1)) 0 = 0 := by
    rw [hf, (extChartAt (𝓡∂ 2) b).right_inv (hmem 1 (right_mem_Icc.2 zero_le_one))]
    simp
  exact absurd h5 h4.ne'

end Export.BoundaryPush
