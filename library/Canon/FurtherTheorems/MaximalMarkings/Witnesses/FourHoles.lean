/-
The A-move of a sphere with four holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.StarEdges

/-!
# The A-move of a sphere with four holes

The two cuts which an A-move exchanges in a sphere with four holes separate the boundary circles in
different ways.  So no homeomorphism which fixes the boundary carries one to the other.

## Main results

* `FurtherTheorems.MaximalMarkings.Witnesses.image_circle_ne`
* `FurtherTheorems.MaximalMarkings.Witnesses.exists_isAMove`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings.Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {φ : ℂ → S}

/-- The lowest points of the last two of three holes are joined inside the circle around them. -/
theorem segment_subset : segment ℝ (0 - Complex.I / 2) (2 - Complex.I / 2) ⊆
    holedDisc 4 {-2, 0, 2} ∩ ball 1 2 := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have hre : (s • (0 - Complex.I / 2) + t • (2 - Complex.I / 2) : ℂ).re = 2 * t := by
    simp [mul_comm]
  have him : (s • (0 - Complex.I / 2) + t • (2 - Complex.I / 2) : ℂ).im = -(1 / 2) := by
    simp
    linarith
  generalize (s • (0 - Complex.I / 2) + t • (2 - Complex.I / 2) : ℂ) = z at hre him
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [hre, him, abs_of_nonneg (by linarith)]
    norm_num
    linarith
  · simp only [mem_iUnion, mem_ball, exists_prop, not_exists, not_and, not_lt, dist_eq_norm]
    intro w hw
    have hw' : w.im = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp
    have := Complex.abs_im_le_norm (z - w)
    rw [Complex.sub_im, him, hw'] at this
    norm_num at this
    exact this
  · rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im (z - 1)).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, hre, him, Complex.one_re, Complex.one_im]
    have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    norm_num
    linarith

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- **The two circles separate the boundary in different ways.** -/
theorem image_circle_ne [T2Space S] {B : Set S} (hφ : ContinuousOn φ (holedDisc 4 {-2, 0, 2}))
    (hb : BijOn φ (holedDisc 4 {-2, 0, 2}) univ) (hv : MapsTo φ (vertices 4 {-2, 0, 2}) B)
    (h : Homeomorph.fixing B) : (h : S ≃ₜ S) '' (φ '' sphere (-1) 2) ≠ φ '' sphere 1 2 := by
  intro e
  have hK := BordismPresentation.isCompact_holedDisc 4 {-2, 0, 2}
  have hcl : ∀ F : Set ℂ, IsClosed F → IsClosed (φ '' (holedDisc 4 {-2, 0, 2} ∩ F)) := fun F hF =>
    ((hK.inter_right hF).image_of_continuousOn (hφ.mono inter_subset_left)).isClosed
  have hL := segment_subset
  set L := segment ℝ (0 - Complex.I / 2) (2 - Complex.I / 2)
  have hT : IsPreconnected ((h : S ≃ₜ S).symm '' (φ '' L)) :=
    ((convex_segment _ _).isPreconnected.image φ (hφ.mono fun z hz => (hL hz).1)).image _
      (h : S ≃ₜ S).symm.continuous.continuousOn
  have hend : ∀ z ∈ vertices 4 {-2, 0, 2}, z ∈ L → φ z ∈ (h : S ≃ₜ S).symm '' (φ '' L) :=
    fun z hz hzL => ⟨φ z, mem_image_of_mem φ hzL, (h : S ≃ₜ S).symm_apply_eq.2 (h.2 _ (hv hz)).symm⟩
  have h₀ := left_mem_segment ℝ (0 - Complex.I / 2) (2 - Complex.I / 2)
  have h₁ := right_mem_segment ℝ (0 - Complex.I / 2) (2 - Complex.I / 2)
  have h₂ : (0 - Complex.I / 2 : ℂ) ∈ closedBall (-1) 2 := by
    rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num
  have h₃ : (2 - Complex.I / 2 : ℂ) ∉ ball (-1) 2 := by
    rw [mem_ball, dist_eq_norm, not_lt]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    norm_num
  obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, ⟨w, hw, e₁⟩, w', hw', e₂⟩ := isPreconnected_closed_iff.1 hT _ _
    (hcl _ (isClosed_closedBall (x := -1) (ε := 2)))
    (hcl _ (isOpen_ball (x := -1) (ε := 2)).isClosed_compl) (fun x _ => by
      obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
      by_cases hz' : z ∈ ball (-1) 2
      exacts [Or.inl ⟨z, ⟨hz, ball_subset_closedBall hz'⟩, rfl⟩, Or.inr ⟨z, ⟨hz, hz'⟩, rfl⟩])
    ⟨_, hend _ (by simp [vertices]) h₀, _, ⟨(hL h₀).1, h₂⟩, rfl⟩
    ⟨_, hend _ (by simp [vertices]) h₁, _, ⟨(hL h₁).1, h₃⟩, rfl⟩
  obtain rfl := hb.injOn hw.1 hw'.1 (e₁.trans e₂.symm)
  have hs : w ∈ sphere (-1) 2 := (mem_closedBall.1 hw.2).antisymm (not_lt.1 hw'.2)
  obtain ⟨u, hu, e'⟩ := e.subset (mem_image_of_mem _ (mem_image_of_mem φ hs))
  rw [e₁, Homeomorph.apply_symm_apply] at e'
  have hu' := (isRoundCut_four (b := 1) (Or.inr rfl)).1.subset (by simpa using hu)
  obtain rfl := hb.injOn (BordismPresentation.openHoledDisc_subset 4 _ hu') (hL hz).1 e'
  exact (mem_ball.1 (hL hz).2).ne hu

/-- **In a sphere with four holes an A-move exchanges two cuts**, which no homeomorphism that fixes
the boundary matches. -/
theorem exists_isAMove (X : ESurface I S) (hS : IsOfType S 0 4 0) :
    ∃ (M N : Marking X) (c d : Set S), IsMaximal M ∧ IsMaximal N ∧ M.curves = {c} ∧ N.curves = {d} ∧
      IsAMove M N ∧ ∀ h : Homeomorph.fixing (I.boundary S), (h : S ≃ₜ S) '' c ≠ d := by
  have := X.t2Space
  obtain ⟨φ, M, N, hφ, hb, hM, hN, hMc, hNc, h⟩ := exists_isAMove_fourHoles X hS
  exact ⟨M, N, _, _, hM, hN, hMc, hNc, h,
    image_circle_ne hφ.1 hb fun z hz => X.markedPoints_subset (hφ.2.2.2.2.2 hz)⟩

end FurtherTheorems.MaximalMarkings.Witnesses
