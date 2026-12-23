/-
The middle diagram is admissible.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.Stab.MiddleDiagram

/-!
# Admissibility of the middle diagram

A periodic domain of the middle diagram, read in the old piece and continued as a constant over
each half of the disc of the connected sum, is one of the straightened diagram, and each region
of the middle diagram meets the old piece.  So the middle diagram is admissible when the diagram is.

## Main results

* `FloerAnalysis.Stab.MoveData.isAdmissible_middleDiagram`.
-/

open Set Metric Topology Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab.MoveData

variable {D : PointedDiagram} {z : Set D.Surface} (M : MoveData D z)

/-- The lower circles of the middle diagram in the old piece are the old ones. -/
theorem oldMap_mem_middleLower_iff {x : D.Surface} (hx : x ∈ (oldMap M.neck.coords).source) :
    oldMap M.neck.coords x ∈ ⋃ i, range (modelCircles D M.neck.coords D.lower torusLower i) ↔
      x ∈ ⋃ i, range (D.lower i) := by
  rw [iUnion_range_modelCircles]
  constructor
  · rintro (⟨y, hy, he⟩ | h)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact (oldMap M.neck.coords).injOn (M.mem_oldMap_source.1 i t) hx he ▸ hy
    · exact absurd h
        (oldMap_notMem_newMap_image _ hx disjoint_torusCoord_source.1 M.neck.coords_target)
  · exact fun h => Or.inl (mem_image_of_mem _ h)

/-- The point of reference of a side lies off the straightened circles and the lower ones. -/
theorem sidePoint_notMem {s : ℝ} (hs : s = 1 ∨ s = -1) :
    M.neck.sidePoint s ∉ (⋃ i, range (D.lower i)) ∪ M.upperSet := by
  rintro (h | h)
  · refine M.chart_source _ (M.neck.chart.map_target (M.neck.ball_subset_target ?_)) h
    obtain ⟨-, h24, -, -⟩ := M.neck.radius_bounds
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;>
      simp [abs_of_pos (show 0 < 2 / M.neck.scale by have := M.neck.scale_pos; positivity), h24]
  · exact M.bandHalf_subset s (M.neck.sidePoint_spec hs).2.1 h

/-- **The middle diagram of an admissible diagram is admissible.** -/
theorem isAdmissible_middleDiagram (hD : D.IsAdmissible) : M.middleDiagram.IsAdmissible := by
  classical
  have : LocallyConnectedSpace M.middleDiagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ M.middleDiagram.Surface
  intro ψ hψ hpos q hq
  set e := oldMap M.neck.coords
  have hs : IsSplit (Manifold3.circleSet M.middleDiagram.lower)
      (Manifold3.circleSet M.middleDiagram.upper) ψ :=
    isSplit_of_isPeriodicDomain
      (isClosed_iUnion_of_finite fun i => (M.middleDiagram.isClosed_circles i).1)
      (isClosed_iUnion_of_finite fun i => (M.middleDiagram.isClosed_circles i).2)
      (fun _ => M.middleDiagram.exists_isCrossingChart) hψ
  set A' : Set (ModelSurface M.neck.coords) :=
    ⋃ i, range (modelCircles D M.neck.coords D.lower torusLower i)
  set B' : Set (ModelSurface M.neck.coords) := ⋃ i, range (M.middleUpper i)
  have hψc : ContinuousOn ψ (A' ∪ B')ᶜ := hs.continuousOn
  set A : Set D.Surface := ⋃ i, range (D.lower i)
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 → e (M.neck.sidePoint s) ∈ (A' ∪ B')ᶜ := by
    intro s hs
    have hsrc := (M.neck.sidePoint_spec hs).1
    rintro (h | h)
    · exact M.sidePoint_notMem hs (Or.inl ((M.oldMap_mem_middleLower_iff hsrc).1 h))
    · exact M.sidePoint_notMem hs (Or.inr ((M.oldMap_mem_middleUpper_iff hsrc).1 h))
  set φ : D.Surface → ℤ := fun x => if x ∈ e.source then ψ (e x)
    else if 0 < (M.neck.chart x).re then ψ (e (M.neck.sidePoint 1))
      else ψ (e (M.neck.sidePoint (-1))) with hφ
  -- near the centre `φ` is constant on each side
  have hnear : ∀ x ∈ (M.neck.coords.coord 0).source, x ∉ M.upperSet →
      (M.neck.chart x).re ≠ 0 ∧ φ x = if 0 < (M.neck.chart x).re
        then ψ (e (M.neck.sidePoint 1)) else ψ (e (M.neck.sidePoint (-1))) := by
    intro x hx hxB
    obtain ⟨u, hu, rfl⟩ := M.neck.mem_coords_source.1 hx
    obtain ⟨hua, hub⟩ := M.neck.band_cayley hu
    obtain ⟨hr2, h24, h4, -⟩ := M.neck.radius_bounds
    obtain ⟨hr, -⟩ := M.neck.sizes
    have hsub : ball (0 : ℂ) (4 / M.neck.scale) ⊆ M.neck.chart.target := M.neck.ball_subset_target
    rw [M.neck.chart.right_inv (hsub (mem_ball_zero_iff.2 hu))]
    have hre : u.re ≠ 0 := fun h0 => hxB (M.mem_upperSet_iff.2 (Or.inr ⟨cayley u,
      mem_sphere_zero_iff_norm.2
        ((norm_cayley_lt_one_iff (one_add_ne_zero (by linarith))).2.1.2 h0), hub⟩))
    refine ⟨hre, ?_⟩
    simp only [hφ]
    by_cases hsrc : M.neck.chart.symm u ∈ e.source
    swap
    · rw [if_neg hsrc, M.neck.chart.right_inv (hsub (mem_ball_zero_iff.2 hu))]
    rw [if_pos hsrc]
    obtain ⟨s, hs1, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * u.re := by
      rcases hre.lt_or_gt with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hrun : ∀ v ∈ halfBall s (4 / M.neck.scale) ∩ {v : ℂ | M.neck.bandHole < ‖v‖},
        M.neck.chart.symm v ∈ e.source ∧ e (M.neck.chart.symm v) ∈ (A' ∪ B')ᶜ := by
      rintro v ⟨hv, hrv⟩
      obtain ⟨hva, hvb⟩ := M.neck.band_cayley hv.1
      have hne := one_add_ne_zero (show ‖v‖ < 1 by linarith [hv.1])
      have hVs : M.neck.chart.symm v ∈ e.source := hvb ▸ M.neck.band_mem_oldMap_source
        ⟨hva.1, hva.2, by
          rw [← lt_div_iff₀ (norm_pos_iff.2 (cayley_cayley hne).1), ← norm_div,
            show (1 - cayley v) / (1 + cayley v) = v from (cayley_cayley hne).2]
          exact hrv⟩
      refine ⟨hVs, ?_⟩
      rintro (h | h)
      · exact M.chart_source _ (M.neck.chart.map_target (hsub (mem_ball_zero_iff.2 hv.1)))
          ((M.oldMap_mem_middleLower_iff hVs).1 h)
      · exact M.bandHalf_subset s (M.neck.chart_symm_halfBall_subset hs1 ⟨v, hv, rfl⟩)
          ((M.oldMap_mem_middleUpper_iff hVs).1 h)
    have humem : u ∈ halfBall s (4 / M.neck.scale) ∩ {v : ℂ | M.neck.bandHole < ‖v‖} := by
      refine ⟨⟨hu, hsu⟩, show M.neck.bandHole < ‖u‖ from not_le.1 fun hle => ?_⟩
      change M.neck.chart.symm u ∈ (oldMap M.neck.coords).source at hsrc
      rw [← hub] at hsrc
      have h3 := (M.neck.mem_bandSide_of_band_mem hua hsrc).2.2
      have hne := one_add_ne_zero (show ‖u‖ < 1 by linarith)
      rw [← lt_div_iff₀ (norm_pos_iff.2 (cayley_cayley hne).1), ← norm_div,
        show (1 - cayley u) / (1 + cayley u) = u from (cayley_cayley hne).2] at h3
      linarith
    have habs : |s * (2 / M.neck.scale)| = 2 / M.neck.scale := by
      have : 0 < 2 / M.neck.scale := by have := M.neck.scale_pos; positivity
      rcases hs1 with rfl | rfl <;> simp [abs_of_pos this]
    have hpmem : ((s * (2 / M.neck.scale) : ℝ) : ℂ) ∈
        halfBall s (4 / M.neck.scale) ∩ {v : ℂ | M.neck.bandHole < ‖v‖} := by
      refine ⟨⟨by rw [Complex.norm_real, Real.norm_eq_abs, habs]; exact h24, ?_⟩, ?_⟩
      · rw [Complex.ofReal_re]; rcases hs1 with rfl | rfl <;> linarith [hr.trans hr2]
      · show _ < ‖_‖
        rw [Complex.norm_real, Real.norm_eq_abs, habs]; exact hr2
    have hconn := (isPreconnected_halfAnnulus (R := 4 / M.neck.scale) hs1 hr.le).image
      (e ∘ M.neck.chart.symm) (e.continuousOn.comp (M.neck.chart.continuousOn_symm.mono
        fun v hv => hsub (mem_ball_zero_iff.2 hv.1.1)) fun v hv => (hrun v hv).1)
    have heq := eq_of_continuousOn_of_isPreconnected hψc hconn
      (by rintro _ ⟨v, hv, rfl⟩; exact (hrun v hv).2) (mem_image_of_mem _ humem)
      (mem_image_of_mem _ hpmem)
    rw [comp_apply, comp_apply] at heq
    rw [heq]
    rcases hs1 with rfl | rfl
    · rw [if_pos (by linarith)]; rfl
    · rw [if_neg (by linarith)]; rfl
  have hsplit : IsSplit A M.upperSet φ := by
    intro p
    by_cases hp : p ∈ e.source
    · exact exists_split_at e (fun x hx h => (M.oldMap_mem_middleLower_iff hx).1 h)
        (fun x hx h => (M.oldMap_mem_middleUpper_iff hx).1 h) hs
        (fun x hx => by simp only [hφ, if_pos hx]) hp
    · have hpU : p ∈ (M.neck.coords.coord 0).source := by
        by_contra h
        exact hp (by rw [oldMap_source]; exact notMem_small_disc _ h)
      refine ⟨_, (M.neck.coords.coord 0).open_source, hpU, 0, φ, continuousOn_const, ?_,
        fun x _ => by simp⟩
      refine (continuousOn_ite_pos ?_ (fun x hx => (hnear x hx.1 hx.2).1) _ _).congr
        fun x hx => (hnear x hx.1 hx.2).2
      exact Complex.continuous_re.comp_continuousOn (M.neck.chart.continuousOn.mono fun x hx => by
        obtain ⟨u, hu, rfl⟩ := M.neck.mem_coords_source.1 hx.1
        exact M.neck.chart.map_target (M.neck.ball_subset_target (mem_ball_zero_iff.2 hu)))
  -- back to the diagram by the straightening
  set g := M.straighten
  have hgA : ∀ x, g x ∈ A ↔ x ∈ A :=
    M.straighten_mem_iff fun x hx => M.straighten_eq_self x (Or.inl hx)
  have hgB : ∀ x, g x ∈ M.upperSet ↔ x ∈ ⋃ j, range (D.upper j) := fun x => by
    simp only [upperSet, mem_iUnion, mem_range, comp_apply]
    exact exists_congr fun j => exists_congr fun t => g.injective.eq_iff
  have hsplit' : IsSplit A (⋃ j, range (D.upper j)) (φ ∘ g) := fun p =>
    exists_split_at g.toHomeomorph.toOpenPartialHomeomorph (fun x _ h => (hgA x).1 h)
      (fun x _ h => (hgB x).1 h) hsplit (fun x _ => rfl) (mem_univ p)
  have hperiodic := isPeriodicDomain_of_isSplit (b := range D.w) hsplit' (by
    rintro _ ⟨m, rfl⟩
    simp only [hφ, comp_apply]
    rw [M.straighten_w m, if_pos (M.mem_oldMap_source.2.2.1 m)]
    exact hψ.2.1 _ ⟨m, rfl⟩)
  have hzero : ∀ y ∉ A ∪ M.upperSet, φ y = 0 := by
    intro y hy
    have h := hD (φ ∘ g) hperiodic (fun x hx => ?_) (g.symm y) ⟨mem_univ _, fun h => hy ?_⟩
    · rwa [comp_apply, g.apply_symm_apply] at h
    · have hgx : g x ∉ A ∪ M.upperSet := fun h => hx.2 (h.imp (hgA x).1 (hgB x).1)
      simp only [hφ, comp_apply]
      split_ifs with hsrc hside'
      · exact hpos _ ⟨mem_univ _, fun h => hgx (h.imp (M.oldMap_mem_middleLower_iff hsrc).1
          (M.oldMap_mem_middleUpper_iff hsrc).1)⟩
      · exact hpos _ ⟨mem_univ _, hside 1 (Or.inl rfl)⟩
      · exact hpos _ ⟨mem_univ _, hside (-1) (Or.inr rfl)⟩
    · have := h.imp (hgA (g.symm y)).2 (hgB (g.symm y)).2
      rwa [g.apply_symm_apply] at this
  have hqA : q ∉ A' := fun h => hq.2 (Or.inl h)
  have hqB : q ∉ B' := fun h => hq.2 (Or.inr h)
  by_cases ho : q ∈ e.target
  · have hsrc := e.map_target ho
    have h := hzero (e.symm q) fun h => h.elim
      (fun h => hqA (e.right_inv ho ▸ (M.oldMap_mem_middleLower_iff hsrc).2 h))
      fun h => hqB (e.right_inv ho ▸ (M.oldMap_mem_middleUpper_iff hsrc).2 h)
    simp only [hφ, if_pos hsrc, e.right_inv ho] at h
    exact h
  · obtain ⟨s, hs1, -, hslit⟩ := M.neck.exists_torusHalf
      ((mem_oldMap_target_or _ q).resolve_left ho)
      (fun h => hqB (M.mem_middleUpper_iff.2 (Or.inr (Or.inl h))))
      fun h => hqB (M.mem_middleUpper_iff.2 (Or.inr (Or.inr h)))
    have hqslit := hslit fun h => hqA (by
      rw [show A' = _ from iUnion_range_modelCircles _ _ _ _, ← range_comp (newMap M.neck.coords)]
      exact Or.inr h)
    have hsub : M.neck.torusHalf s Complex.slitPlane ⊆ (A' ∪ B')ᶜ := by
      intro p hp
      obtain ⟨-, -, hlow, -, -⟩ := M.neck.torusHalf_notMem hs1 hp
      rintro (h | h)
      · rw [show A' = _ from iUnion_range_modelCircles _ _ _ _] at h
        rcases h with ⟨x, hx, he⟩ | h
        · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
          obtain ⟨V, ⟨-, hVs⟩, rfl⟩ := hp
          exact M.notMem_coords_source.1 i t
            (M.neck.exists_band_of_eq_torusPiece (M.mem_oldMap_source.1 i t) hVs he).1
        · exact hlow subset_rfl (by rw [range_comp (newMap M.neck.coords)]; exact h)
      · exact M.torusHalf_notMem_middleUpper hs1 hp h
    obtain ⟨hsp, -, hspt⟩ := M.neck.sidePoint_spec hs1
    have h0 := hzero _ (M.sidePoint_notMem hs1)
    have hval : φ (M.neck.sidePoint s) = ψ (e (M.neck.sidePoint s)) := by
      simp only [hφ]; exact if_pos hsp
    rw [eq_of_continuousOn_of_isPreconnected hψc
      (M.neck.isOpen_torusHalf hs1 (Or.inr rfl)).2 hsub hqslit hspt, ← hval]
    exact h0

end FloerAnalysis.Stab.MoveData

end
