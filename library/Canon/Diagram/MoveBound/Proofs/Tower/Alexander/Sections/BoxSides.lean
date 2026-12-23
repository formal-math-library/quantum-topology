/-
The body of the layering of the sections on the boundary of a box.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.BoxBody
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The sides of the boxes

Outside the open boxes the body is the surface; on the boundary of a box it changes exactly where
the surface meets the boundary.

## Main results

* `LowDimensionalTopology.Tower.IsSectionLayering.frontier_inter_closure`.

This file contains auxiliary lemmas only.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {S : Set Space3} {c : ℂ} {ρ η : ℝ} {N : ℕ}
  {v : Fin N → Space3} {D : Layering}

namespace IsSectionLayering

variable (h : IsSectionLayering T S c ρ η v D) (hR : IsRounding T c ρ η)
  (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3))
  (hv : range v = (vertices T : Set Space3))
  (hflatS : ∀ s, (∀ x ∈ vertices T, x 2 ≠ s) → ∃ F : Set ℂ, F.Finite ∧
    ∀ z ∈ sliceSet S s, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ sliceSet S s) ↔ ∃ r : ℝ, y - z = r • d)

include h hR hU hv hflatS

omit hflatS in
/-- The body has the points of the surface that are in no open box. -/
theorem mem_body_of_mem {x : Space3} (hx : x ∈ S)
    (hout : ∀ i, x ∉ interior (box c ρ η (v i))) : x ∈ D.body D.fullSpan := by
  have hη := hR.height_pos
  obtain ⟨s, z, rfl⟩ := exists_atLevel x
  rw [← mem_sliceSet] at hx
  by_cases hj : ∃ j, |s - v j 2| ≤ η
  · obtain ⟨j, hj⟩ := hj
    rcases hj.eq_or_lt with he | hlt
    · exact (h.atLevel_mem_body_iff hU hv hη hj).2 (.inr ⟨he, .inl hx⟩)
    have hzi : z ∉ interior (window c ρ (v j)) := fun hzi =>
      hout j (mem_interior_box.2 ⟨by rwa [planeProj_atLevel], by rwa [atLevel_apply_two]⟩)
    by_cases hzW : z ∈ window c ρ (v j)
    · exact (h.atLevel_mem_body_iff hU hv hη hj).2
        (.inl (h.box_rim j s (h.mem_Icc_level.2 hj) ⟨hx, subset_closure hzW, hzi⟩).1)
    · exact (h.atLevel_mem_body_iff hU hv hη hj).2
        (.inl ((h.box_off j s (h.mem_Icc_level.2 hj) z hzW).2 hx))
  · push Not at hj
    exact (h.atLevel_mem_body_of_far hU hv hη hj).2 hx

/-- A point of the body is on the surface outside the open boxes or on the boundary of a box. -/
theorem mem_of_mem_body {x : Space3} (hx : x ∈ D.body D.fullSpan) :
    (x ∈ S ∧ ∀ i, x ∉ interior (box c ρ η (v i))) ∨ ∃ i, x ∈ frontier (box c ρ η (v i)) := by
  have hη := hR.height_pos
  refine or_iff_not_imp_right.2 fun hfr => ?_
  push Not at hfr
  obtain ⟨s, z, rfl⟩ := exists_atLevel x
  simp only [mem_frontier_box hR.ne_zero hη, mem_interior_box, planeProj_atLevel,
    atLevel_apply_two] at hfr ⊢
  rw [← mem_sliceSet]
  by_cases hj : ∃ j, |s - v j 2| ≤ η
  · obtain ⟨j, hj⟩ := hj
    have hoff : z ∉ window c ρ (v j) := by
      intro hzW
      have hne : |s - v j 2| ≠ η := fun he => hfr j (.inl ⟨hzW, he⟩)
      have hzi : z ∈ interior (window c ρ (v j)) := by
        by_contra hzi
        exact hfr j (.inr ⟨⟨subset_closure hzW, hzi⟩, hj⟩)
      rcases (h.atLevel_mem_body_iff hU hv hη hj).1 hx with hg | ⟨he, -⟩
      · exact (h.box_interior j s (h.mem_Icc_level.2 hj)).le_bot ⟨hg, hzi⟩
      · exact hne he
    refine ⟨?_, fun i hi => hoff ?_⟩
    · rcases hj.eq_or_lt with he | hlt
      · exact ((h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).1 z hoff).1 hx
      · rcases (h.atLevel_mem_body_iff hU hv hη hj).1 hx with hg | ⟨he, -⟩
        · exact (h.box_off j s (h.mem_Icc_level.2 hj) z hoff).1 hg
        · exact absurd he hlt.ne
    · rw [← h.eq_of_height hi.2.le hj]
      exact interior_subset hi.1
  · push Not at hj
    exact ⟨(h.atLevel_mem_body_of_far hU hv hη hj).1 hx, fun i hi => (hj i).not_gt hi.2⟩

/-- On the boundary of a box the body changes only at the surface, and does change there. -/
theorem frontier_inter_closure (j : Fin N) :
    frontier (box c ρ η (v j)) ∩ D.body D.fullSpan ∩
        closure (frontier (box c ρ η (v j)) \ D.body D.fullSpan) =
      frontier (box c ρ η (v j)) ∩ S := by
  have hη := hR.height_pos
  have hbox := isCompact_box (ρ := ρ) (η := η) (v := v j) hR.ne_zero
  ext x
  obtain ⟨s, z, rfl⟩ := exists_atLevel x
  refine ⟨fun ⟨⟨hxf, hxb⟩, hxc⟩ => ⟨hxf, ?_⟩, fun ⟨hxf, hxS⟩ => ⟨⟨hxf, ?_⟩, ?_⟩⟩
  · -- off the surface the body is a neighbourhood on the boundary
    by_contra hxS
    rw [← mem_sliceSet] at hxS
    have hxbox : atLevel s z ∈ box c ρ η (v j) := hbox.isClosed.frontier_subset hxf
    have hj : |s - v j 2| ≤ η := by simpa [atLevel_apply_two] using hxbox.2
    have hzW : z ∈ window c ρ (v j) := by simpa using hxbox.1
    have hI := h.mem_Icc_level.2 hj
    have hside : ∀ᶠ a in 𝓝 (s, z), |a.1 - v j 2| ≤ η → a.2 ∈ frontier (window c ρ (v j)) →
        a.2 ∈ D.gapUnion (2 * j) a.1 := by
      by_cases hzf : z ∈ frontier (window c ρ (v j))
      · have hzU : z ∈ D.gapUnion (2 * j) s := by
          rcases hj.eq_or_lt with he | hlt
          · exact ((h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).2.2.1
              z hzf hxS).1 hxb
          · exact ((h.atLevel_mem_body_iff hU hv hη hj).1 hxb).resolve_right
              fun h' => hlt.ne h'.1
        exact (h.box_open j s hI z hzf hzU hxS).mono fun a ha h₁ => ha (h.mem_Icc_level.2 h₁)
      · filter_upwards [(continuous_snd.tendsto (s, z)).eventually
          (isClosed_frontier.isOpen_compl.eventually_mem hzf)] with a ha _ ha' using absurd ha' ha
    have hend : ∀ᶠ a in 𝓝 (s, z), |a.1 - v j 2| = η → a.2 ∈ window c ρ (v j) →
        atLevel a.1 a.2 ∈ D.body D.fullSpan := by
      rcases hj.eq_or_lt with he | hlt
      · filter_upwards [(continuous_snd.tendsto (s, z)).eventually
            ((h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).2.1 z hzW hxS hxb),
          (continuous_fst.tendsto (s, z)).eventually (Metric.ball_mem_nhds s hη)]
          with a ha hball hae haW
        rw [show a.1 = s by
          rw [Real.dist_eq, abs_lt] at hball
          rcases (abs_eq hη.le).1 he with h₁ | h₁ <;> rcases (abs_eq hη.le).1 hae with h₂ | h₂ <;>
            linarith [hball.1, hball.2]]
        exact ha haW
      · filter_upwards [(continuous_fst.tendsto (s, z)).eventually
          ((isOpen_lt (by fun_prop : Continuous fun t : ℝ => |t - v j 2|)
            continuous_const).eventually_mem hlt)] with a ha hae using absurd hae (ne_of_lt ha)
    have hmap : Tendsto (fun y : Space3 => (y 2, planeProj y)) (𝓝 (atLevel s z)) (𝓝 (s, z)) := by
      have hcont : Continuous fun y : Space3 => (y 2, planeProj y) :=
        (by fun_prop : Continuous fun y : Space3 => y 2).prodMk
          (LinearMap.continuous_of_finiteDimensional planeProj)
      simpa using hcont.tendsto (atLevel s z)
    refine mem_closure_iff_frequently.1 hxc ((hmap.eventually (hside.and hend)).mono ?_)
    rintro y ⟨h₁, h₂⟩ ⟨hyf, hyb⟩
    refine hyb ?_
    rw [← atLevel_planeProj y]
    rcases (mem_frontier_box hR.ne_zero hη).1 hyf with ⟨hyW, hye⟩ | ⟨hyW, hye⟩
    · exact h₂ hye hyW
    · exact (h.atLevel_mem_body_iff hU hv hη hye).2 (.inl (h₁ hye hyW))
  · refine h.mem_body_of_mem hR hU hv hxS fun i hi => ?_
    have hxbox : atLevel s z ∈ box c ρ η (v j) := hbox.isClosed.frontier_subset hxf
    have h₁ := mem_interior_box.1 hi
    obtain rfl := h.eq_of_height h₁.2.le hxbox.2
    exact hxf.2 hi
  · rw [← mem_sliceSet] at hxS
    have hcases := hxf
    simp only [mem_frontier_box hR.ne_zero hη, planeProj_atLevel, atLevel_apply_two] at hcases
    by_cases hzf : z ∈ frontier (window c ρ (v j))
    · have hj : |s - v j 2| ≤ η := hcases.elim (fun h' => h'.2.le) (·.2)
      have hI := h.mem_Icc_level.2 hj
      refine closure_mono ?_ (image_closure_subset_closure_image (continuous_atLevel_right s)
        (mem_image_of_mem _ (h.box_rim j s hI ⟨hxS, hzf⟩).2))
      rintro _ ⟨y, ⟨hyf, hyU⟩, rfl⟩
      refine ⟨(mem_frontier_box hR.ne_zero hη).2
        (.inr ⟨by rwa [planeProj_atLevel], by rwa [atLevel_apply_two]⟩), fun hyb => ?_⟩
      have hyS : y ∉ sliceSet S s := fun hyS => hyU (h.box_rim j s hI ⟨hyS, hyf⟩).1
      rcases hj.eq_or_lt with he | hlt
      · exact hyU (((h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).2.2.1
          y hyf hyS).1 hyb)
      · exact ((h.atLevel_mem_body_iff hU hv hη hj).1 hyb).elim hyU fun h' => hlt.ne h'.1
    · obtain ⟨hzW, he⟩ := hcases.resolve_right fun h' => hzf h'.1
      have hzi : z ∈ interior (window c ρ (v j)) := by
        by_contra hzi
        exact hzf ⟨subset_closure hzW, hzi⟩
      refine closure_mono ?_ (image_closure_subset_closure_image (continuous_atLevel_right s)
        (mem_image_of_mem _
          ((h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).2.2.2 z hxS hzi).2))
      rintro _ ⟨y, ⟨hyW, hyb⟩, rfl⟩
      exact ⟨(mem_frontier_box hR.ne_zero hη).2
        (.inl ⟨by rwa [planeProj_atLevel], by rwa [atLevel_apply_two]⟩), hyb⟩

/-- The boundary of a box has points of the body off the surface, and points off the body. -/
theorem exists_mem_frontier (hS : IsSurface T)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3)) (j : Fin N) :
    (∃ x ∈ frontier (box c ρ η (v j)), x ∈ D.body D.fullSpan ∧ x ∉ S) ∧
      ∃ x ∈ frontier (box c ρ η (v j)), x ∉ D.body D.fullSpan := by
  classical
  have hη := hR.height_pos
  have hvT : v j ∈ vertices T := Finset.mem_coe.1 (hv ▸ mem_range_self j)
  obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hvT
  obtain ⟨x, hxt, hxv⟩ := (Finset.one_lt_card_iff_nontrivial.1
    (by rw [hS.card_eq t ht]; norm_num : 1 < t.card)).exists_ne (v j)
  have hxT : x ∈ vertices T := mem_vertices.2 ⟨t, ht, hxt⟩
  have hapart := hR.heights _ hvT _ hxT (Ne.symm hxv)
  -- the top or the bottom that the edge crosses
  obtain ⟨s, he, hcr⟩ : ∃ s, |s - v j 2| = η ∧ Crosses s {v j, x} := by
    rcases lt_or_gt_of_ne (fun h' => hxv (hheight hxT hvT h')) with hlt | hlt
    · simp only at hlt
      rw [abs_of_pos (sub_pos.2 hlt)] at hapart
      exact ⟨v j 2 - η, by simp [abs_of_pos hη], ⟨x, by simp, by linarith⟩,
        v j, by simp, by linarith⟩
    · simp only at hlt
      rw [abs_of_neg (sub_neg.2 hlt)] at hapart
      exact ⟨v j 2 + η, by simp [abs_of_pos hη], ⟨v j, by simp, by linarith⟩,
        x, by simp, by linarith⟩
  have h2 : ({v j, x} : Finset Space3).card = 2 := Finset.card_pair (Ne.symm hxv)
  have hsub : ({v j, x} : Finset Space3) ⊆ t := by simp [Finset.insert_subset_iff, hvt, hxt]
  have hzi : labelPos {v j, x} s ∈ interior (window c ρ (v j)) :=
    (mem_interior_window hR.ne_zero).2
      (hR.near _ (mem_edges.2 ⟨h2, t, ht, hsub⟩) _ (by simp) s he.le)
  have hzS : labelPos {v j, x} s ∈ sliceSet S s := by
    rw [mem_sliceSet, hU]
    exact mem_iUnion₂.2 ⟨t, ht,
      convexHull_mono (Finset.coe_subset.2 hsub) (atLevel_labelPos_mem h2 hcr)⟩
  obtain ⟨h₁, h₂⟩ :=
    (h.body_at_end hU hv hR (hflatS s (h.ne_height hv hη he)) he).2.2.2 _ hzS hzi
  obtain ⟨y, hyW, hyS, hyb⟩ := closure_nonempty_iff.1 ⟨_, h₁⟩
  obtain ⟨y', hyW', hyb'⟩ := closure_nonempty_iff.1 ⟨_, h₂⟩
  have hfr : ∀ y ∈ window c ρ (v j), atLevel s y ∈ frontier (box c ρ η (v j)) := fun y hy =>
    (mem_frontier_box hR.ne_zero hη).2
      (.inl ⟨by rwa [planeProj_atLevel], by rwa [atLevel_apply_two]⟩)
  exact ⟨⟨_, hfr y hyW, hyb, fun h' => hyS (mem_sliceSet.2 h')⟩, _, hfr y' hyW', hyb'⟩

end IsSectionLayering

end LowDimensionalTopology.Tower
