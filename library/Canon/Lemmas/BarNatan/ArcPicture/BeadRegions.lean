/-
The regions beside the closed arcs of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Beaded

/-!
# The regions beside the closed arcs

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_halves`: the two halves of a bead lie in the two regions
  that touch its closed arc.
* `BarNatan.ArcPicture.IsNumbering.exists_region_bead`: corresponding points of the beads of two
  pictures with one record lie in regions with the same number.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k} {L L' : Fin c.toArcDiagram.loops → Set ℂ}
  {R R' : Fin c.regions → Set ℂ} {l : Fin c.toArcDiagram.loops} {e e' : ℂ ≃ₜ ℂ}

/-- The two halves of a bead lie in the two regions that touch its closed arc. -/
theorem IsNumbering.exists_halves (h : P.IsNumbering c L R)
    (he : Jordan.IsBead (L l) (P.room (L l)) e) :
    ∃ r₁ r₂, c.sides l = s(r₁, r₂) ∧ R r₁ ⊆ Jordan.inside (L l) ∧ R r₂ ⊆ Jordan.outside (L l) ∧
      (∀ w, ‖w‖ ≤ 1 → 0 < w.im → e w ∈ R r₁) ∧ ∀ w, ‖w‖ ≤ 1 → w.im < 0 → e w ∈ R r₂ := by
  have hL := h.closed_arcs.mapsTo (mem_univ l)
  have hdisj : ∀ r, Disjoint (R r) (L l) := fun r =>
    disjoint_of_mem_regions (h.regions.mapsTo (mem_univ r)) hL.1
  have hconn : ∀ r, IsPreconnected (R r) := fun r =>
    isPreconnected_of_mem_regions (h.regions.mapsTo (mem_univ r))
  -- a half of the bead
  have key : ∀ (U : Set ℂ) (w₀ : ℂ), Convex ℝ U → w₀ ∈ U → (∀ w ∈ U, ‖w‖ ≤ 1 ∧ w.im ≠ 0) →
      (∀ t : ℝ, 0 < t → t ≤ 1 → (t : ℂ) * w₀ ∈ U) →
      ∃ r, (∀ w ∈ U, e w ∈ R r) ∧ r ∈ c.sides l := by
    intro U w₀ hU hw₀ hU1 hU0
    have hsub : e '' U ⊆ P.surface \ ⋃₀ P.arcs := by
      rintro _ ⟨w, hw, rfl⟩
      refine image_diff_subset_of_isBead he ⟨mem_image_of_mem e
        (mem_closedBall_zero_iff.2 (hU1 w hw).1), fun hwL => (hU1 w hw).2 ?_⟩
      exact (he.mem_iff w (hU1 w hw).1).1 hwL
    obtain ⟨r, -, hr⟩ := h.regions.surjOn ⟨e w₀, hsub (mem_image_of_mem e hw₀), rfl⟩
    have hUr : e '' U ⊆ R r := subset_of_isPreconnected (h.regions.mapsTo (mem_univ r))
      (hU.isPreconnected.image e e.continuous.continuousOn) hsub ⟨e w₀, mem_image_of_mem e hw₀, by
        rw [hr]
        exact mem_connectedComponentIn (hsub (mem_image_of_mem e hw₀))⟩
    refine ⟨r, fun w hw => hUr (mem_image_of_mem e hw), (h.sides l r).2 ⟨e 0, ?_, ?_⟩⟩
    · exact (he.mem_iff 0 (by simp)).2 rfl
    · refine closure_mono hUr (image_closure_subset_closure_image e.continuous
        (mem_image_of_mem e ?_))
      refine mem_closure_of_tendsto (f := fun t : ℝ => (t : ℂ) * w₀) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have : Continuous fun t : ℝ => (t : ℂ) * w₀ := by fun_prop
        exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
        exact hU0 t ht.1 ht.2
  have hscale : ∀ {t : ℝ} {w : ℂ}, 0 < t → t ≤ 1 → ‖w‖ ≤ 1 → ‖(t : ℂ) * w‖ ≤ 1 :=
    fun ht ht1 hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_one₀ ht1 (norm_nonneg _) hw
  have hup : {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im} = closedBall 0 1 ∩ {w | 0 < w.im} := by ext; simp
  have hlo : {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0} = closedBall 0 1 ∩ {w | w.im < 0} := by ext; simp
  obtain ⟨r₁, hr₁, hs₁⟩ := key {w : ℂ | ‖w‖ ≤ 1 ∧ 0 < w.im} Complex.I
    (hup ▸ (convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)) ⟨by simp, by simp⟩
    (fun w hw => ⟨hw.1, hw.2.ne'⟩) fun t ht ht1 => ⟨hscale ht ht1 (by simp), by simpa using ht⟩
  obtain ⟨r₂, hr₂, hs₂⟩ := key {w : ℂ | ‖w‖ ≤ 1 ∧ w.im < 0} (-Complex.I)
    (hlo ▸ (convex_closedBall _ _).inter (convex_halfSpace_im_lt 0)) ⟨by simp, by simp⟩
    (fun w hw => ⟨hw.1, hw.2.ne⟩) fun t ht ht1 => ⟨hscale ht ht1 (by simp), by simpa using ht⟩
  have h₁ : R r₁ ⊆ Jordan.inside (L l) := Jordan.subset_inside_of_isPreconnected (hconn r₁)
    (hdisj r₁) (hr₁ Complex.I ⟨by simp, by simp⟩) (he.mem_inside _ (by simp) (by simp))
  have h₂ : R r₂ ⊆ Jordan.outside (L l) := Jordan.subset_outside_of_isPreconnected (hconn r₂)
    (hdisj r₂) (hr₂ (-Complex.I) ⟨by simp, by simp⟩) (he.mem_outside _ (by simp) (by simp))
  refine ⟨r₁, r₂, (Sym2.mem_and_mem_iff fun h => ?_).1 ⟨hs₁, hs₂⟩, h₁, h₂,
    fun w hw h0 => hr₁ w ⟨hw, h0⟩, fun w hw h0 => hr₂ w ⟨hw, h0⟩⟩
  have hI := hr₁ Complex.I ⟨by simp, by simp⟩
  exact disjoint_left.1 (Jordan.disjoint_inside_outside (L l)) (h₁ hI) (h₂ (h ▸ hI))

/-- **The region of a point of a bead.**  In two pictures with one record, corresponding points of
two beads on a closed arc lie in regions with the same number. -/
theorem IsNumbering.exists_region_bead (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R')
    (he : Jordan.IsBead (L l) (P.room (L l)) e) (he' : Jordan.IsBead (L' l) (P'.room (L' l)) e')
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hw0 : w.im ≠ 0) : ∃ r, e w ∈ R r ∧ e' w ∈ R' r := by
  obtain ⟨r₁, r₂, hs, h₁, h₂, hr₁, hr₂⟩ := h.exists_halves he
  obtain ⟨r₁', r₂', hs', h₁', h₂', hr₁', hr₂'⟩ := h'.exists_halves he'
  have hne : r₁' ≠ r₂ := by
    rintro rfl
    have hI := hr₂ (-Complex.I) (by simp) (by simp)
    exact disjoint_left.1 (Jordan.disjoint_inside_outside (L l))
      ((h.subset_inside_iff h' l _).2 h₁' hI) (h₂ hI)
  rw [hs, Sym2.eq_iff] at hs'
  obtain ⟨rfl, rfl⟩ := hs'.resolve_right fun h => hne h.2.symm
  rcases lt_or_gt_of_ne hw0 with h0 | h0
  · exact ⟨r₂, hr₂ w hw h0, hr₂' w hw h0⟩
  · exact ⟨r₁, hr₁ w hw h0, hr₁' w hw h0⟩

end BarNatan.ArcPicture
