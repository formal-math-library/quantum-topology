/-
Fusion moves between markings with any distinguished edges.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleRemoval
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnPoints
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# The cuts of a fusion move

A fusion move exchanges the cut around the first two of three holes for the one around the last two.
Without the cut either marking leads to the same marking, in a chart of which both cuts are round.

## Main results

* `FurtherTheorems.MaximalMarkings.IsAMove.isFusionMove`: A-moves are fusion moves.
* `FurtherTheorems.MaximalMarkings.exists_isDrawnCut_of_isFusionMove`: the marking without the cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M M' : Marking X} {φ : ℂ → S}

/-- An A-move is a fusion move of markings with any distinguished edges. -/
theorem IsAMove.isFusionMove (h : IsAMove M M') :
    M.IsFusionMove M' := by
  obtain ⟨φ, hA, h, h'⟩ := h
  have hw : (7 / 2 : ℂ) ∈ openHoledDisc 4 {-2, 0, 2} := by
    refine mem_openHoledDisc_iff.2 ⟨by norm_num, ?_⟩
    simp
    norm_num
  have hq : (-1 - 2 * Complex.I : ℂ) ∈ sphere (-1 : ℂ) 2 := by simp [sub_eq_add_neg, add_comm]
  have hq' : (1 - 2 * Complex.I : ℂ) ∈ sphere (1 : ℂ) 2 := by simp
  have hp := h.mem_points hq hw (by rw [mem_sphere, dist_eq_norm]; norm_num)
  have hp' := h'.mem_points hq' hw (by rw [mem_sphere, dist_eq_norm]; norm_num)
  have hP := h.points_sdiff_image
  have hP' := h'.points_sdiff_image
  obtain ⟨-, hφ, -, hc, he⟩ := h
  obtain ⟨-, -, -, hc', he'⟩ := h'
  rw [image_singleton] at hc hc'
  have hcM := (hc.superset rfl).1
  have hcM' := (hc'.superset rfl).1
  have hsep : ∀ {C : Set (Set S)} {c : Set S},
      {d ∈ C | d ⊆ φ '' openHoledDisc 4 {-2, 0, 2}} = {c} →
        {d ∈ C | ¬ d ⊆ φ '' openHoledDisc 4 {-2, 0, 2}} = C \ {c} := fun h => by
    rw [← h]
    ext d
    simp +contextual
  refine ⟨_, hcM, φ, hsep hc ▸ hφ, rfl, hp, ?_, ?_, hA.2.2.2.2, fun A hA => ?_⟩
  · rw [← hsep hc, hA.2.2.1, hsep hc', insert_sdiff_singleton, insert_eq_of_mem hcM']
  · rw [hP, hA.2.2.2.1, ← hP']
    refine subset_antisymm (fun x hx => ?_) (insert_subset hp' sdiff_subset)
    by_cases hxc : x ∈ φ '' sphere 1 2
    · exact .inl ((M'.existsUnique_point _ hcM').unique ⟨hx, hxc⟩ ⟨hp', mem_image_of_mem φ hq'⟩)
    · exact .inr ⟨hx, hxc⟩
  · rcases hA with ⟨hA | hA, hAU⟩
    · obtain ⟨s, hs, -, e, -⟩ := he A ⟨hA, hAU⟩
      exact ⟨s, hs, e.symm⟩
    · obtain ⟨s, hs, -, e, -⟩ := he' A ⟨hA, hAU⟩
      exact ⟨s, hs, e.symm⟩

/-- The piece of an edge which enters a subsurface made of pieces of the marking lies there. -/
theorem piece_subset_of_edge {R : ℝ} {a : Finset ℂ} {C : Set (Set S)} {V : Set S}
    (hφ : IsPieceChart X C V R a φ) (hC : C ⊆ M.curves) {U A : Set S}
    (hU : IsCutComponent I M.curves U) (hAU : A ∈ seamsIn M.edges U)
    (hA : (A ∩ φ '' openHoledDisc R a).Nonempty) : U ⊆ φ '' openHoledDisc R a := by
  have := X.t2Space
  have hOo : IsOpen (φ '' openHoledDisc R a) := by
    rw [← range_domRestrict]
    exact (Marking.isOpenEmbedding_chart hφ).isOpen_range
  refine (subset_or_disjoint_of_subset hC hφ.2.2.1 hU).resolve_right fun hd => ?_
  obtain ⟨x, hxA, hxO⟩ := hA
  exact disjoint_left.1 (hd.closure_left hOo) (((isPieceStar M hU).edges.2 _ hAU).2 hxA) hxO

/-- An edge in a subsurface made of pieces of a marking is connected there, apart from one end. -/
theorem exists_end_of_edge {R : ℝ} {a : Finset ℂ} {C : Set (Set S)} {V : Set S}
    (hφ : IsPieceChart X C V R a φ) (hC : C ⊆ M.curves) {A : Set S}
    (hA : A ∈ seamsIn M.edges (φ '' openHoledDisc R a)) : ∃ (B : Set S) (p : S),
      IsPreconnected B ∧ B ⊆ φ '' openHoledDisc R a ∧ A = insert p B ∧ p ∈ closure B := by
  obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA.1
  have hUO := piece_subset_of_edge hφ hC hU hAU hA.2
  rcases isPieceStar M hU with ⟨R', a', G, D, ψ, hG, hψ, rfl, he, -⟩ | ⟨-, he, -⟩
  · obtain ⟨ha, -, v, hv, hv', rfl, -⟩ := hG
    obtain ⟨_, ⟨q, hq, rfl⟩, hqs⟩ := he.subset hAU
    have hvq : v ≠ q := fun e => (vertex_bounds ha (half_lt_of_vertex hv hv') hq).2.2
      (e ▸ vertex_mem ha hv hv')
    have hsub := segment_sdiff_subset ha hv hv' hq
    have ho : openSegment ℝ v q ⊆ segment ℝ v q \ {q} := fun z hz =>
      ⟨openSegment_subset_segment ℝ v q hz, fun e => hvq (right_mem_openSegment_iff.1 (e ▸ hz))⟩
    have hqc : q ∈ closure (segment ℝ v q \ {q}) := closure_mono ho
      (segment_subset_closure_openSegment (right_mem_segment ℝ v q))
    have hψc := hψ.1.mono (segment_subset_holedDisc ha hv hv' hq)
    refine ⟨ψ '' (segment ℝ v q \ {q}), ψ q, ?_, (image_mono hsub).trans hUO, ?_, ?_⟩
    · exact ((convex_openSegment v q).isPreconnected.subset_closure ho (sdiff_subset.trans
        segment_subset_closure_openSegment)).image ψ (hψc.mono sdiff_subset)
    · rw [← hqs, ← image_insert_eq, insert_sdiff_singleton,
        insert_eq_of_mem (right_mem_segment ℝ v q)]
    · exact ((hψc q (right_mem_segment ℝ v q)).mono sdiff_subset).mem_closure_image hqc
  · exact (he.subset hAU).elim

/-- **Edges are drawn by connected sets.**  If the chart of a subsurface made of pieces of a marking
draws an edge in the lower half, then a connected set there draws it. -/
theorem exists_isPreconnected_of_edge {R : ℝ} {a : Finset ℂ} {C : Set (Set S)} {V : Set S}
    (hφ : IsPieceChart X C V R a φ) (hC : C ⊆ M.curves) {s : Set ℂ} (hs : s ⊆ lowerHalf R a)
    (hA : φ '' s ∈ seamsIn M.edges (φ '' openHoledDisc R a)) :
    ∃ t ⊆ lowerHalf R a, IsPreconnected t ∧ φ '' t = φ '' s := by
  have := X.t2Space
  have hemb := Marking.isOpenEmbedding_chart hφ
  -- the edge without its end lies in the subsurface and is connected
  obtain ⟨B, p, hB, hBO, hAB, hcl⟩ := exists_end_of_edge hφ hC hA
  set t := openHoledDisc R a ∩ φ ⁻¹' B with ht
  have hts : t ⊆ s := by
    rintro z ⟨hz, hzB⟩
    obtain ⟨w, hw, hwz⟩ := hAB.symm.subset (.inr hzB)
    rwa [← hφ.2.1 (mem_open_of_apply_mem hφ (hs hw).1 (hwz ▸ hBO hzB)) hz hwz]
  have htB : φ '' t = B := by
    rw [ht, image_inter_preimage, inter_eq_right.2 hBO]
  have hc : IsPreconnected t := by
    convert (hB.preimage_of_isOpenMap hemb.injective hemb.isOpenMap (by
      rwa [range_domRestrict])).image _ continuous_subtype_val.continuousOn using 1
    ext z
    simp [ht, and_comm]
  have hl : IsClosed (lowerHalf R a) := (BordismPresentation.isCompact_holedDisc R a).isClosed.inter
    (isClosed_le Complex.continuous_im continuous_const)
  have htl : closure t ⊆ lowerHalf R a := closure_minimal (hts.trans hs) hl
  obtain ⟨w, hw, rfl⟩ : p ∈ φ '' closure t := by
    have hk : IsCompact (closure t) := (BordismPresentation.isCompact_holedDisc R a)
      |>.of_isClosed_subset isClosed_closure fun z hz => (htl hz).1
    refine closure_minimal ?_ (hk.image_of_continuousOn (hφ.1.mono fun z hz => (htl hz).1)).isClosed
      hcl
    exact htB ▸ image_mono subset_closure
  refine ⟨insert w t, insert_subset (htl hw) (hts.trans hs), hc.subset_closure (subset_insert w t)
    (insert_subset hw subset_closure), ?_⟩
  rw [image_insert_eq, htB, hAB]

/-- **Two cuts in a sphere with four holes** are round circles in the chart of one piece of a common
marking. -/
theorem exists_isDrawnCut (hc : φ '' sphere (-1) 2 ∈ M.curves)
    (hφ : IsPieceChart X (M.curves \ {φ '' sphere (-1) 2}) (M.points ∪ X.markedPoints) 4
      {-2, 0, 2} φ)
    (hp : φ (-1 - 2 * Complex.I) ∈ M.points)
    (hc' : M'.curves = insert (φ '' sphere 1 2) (M.curves \ {φ '' sphere (-1) 2}))
    (hp' : M'.points = insert (φ (1 - 2 * Complex.I)) (M.points \ φ '' sphere (-1) 2))
    (hag : M.EdgesAgreeOff (φ '' openHoledDisc 4 {-2, 0, 2}) M')
    (hA : ∀ A ∈ seamsIn (M.edges ∪ M'.edges) (φ '' openHoledDisc 4 {-2, 0, 2}),
      ∃ s ⊆ lowerHalf 4 {-2, 0, 2}, A = φ '' s) :
    ∃ N : Marking X, IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 M N ∧ IsDrawnCut 4 {-2, 0, 2} φ 1 2 M' N := by
  classical
  have := X.t2Space
  set O := φ '' openHoledDisc 4 {-2, 0, 2} with hO
  set C := M.curves \ {φ '' sphere (-1) 2} with hC
  have hr := fun (b : ℝ) hb => (isRoundCut_four (b := b) hb).1
  have hr₁ := hr (-1) (.inl rfl)
  have hr₂ := hr 1 (.inr rfl)
  have hOC := hφ.2.2.1
  have hCs : IsCutSystem I C (M.points \ φ '' sphere (-1) 2) := (isCutSystem M).sdiff_singleton hc
  have hOo := hCs.isOpen_piece Subset.rfl hOC
  have hsub : φ '' sphere (-1) 2 ⊆ O := image_mono (by simpa using hr₁.subset)
  have hφ' : IsPieceChart X C (M.points \ φ '' sphere (-1) 2 ∪ X.markedPoints) 4 {-2, 0, 2} φ :=
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, fun p hp => (hφ.2.2.2.2.2 hp).imp_left
      fun hpM => ⟨hpM, fun hpO => notMem_region_of_mem_vertices hφ (by norm_num) hp
        (subset_region hOC (hsub hpO))⟩⟩
  have hMC : M.curves = insert (φ '' sphere (-1) 2) C := by
    rw [hC, insert_sdiff_singleton, insert_eq_of_mem hc]
  have hsep : {c ∈ M.curves | ¬ c ⊆ O} = C := hMC ▸ (sep_insert hCs hOC hsub).1
  obtain ⟨G, D, hG⟩ := exists_isStandardGraph (R := 4) (by norm_num) hr₁.hole hr₁.disjoint
  obtain ⟨N, hNc, hNp, hN⟩ := exists_marking_of_pieceStars hCs
    (fun U => if U = O then (fun s => φ '' s) '' G else seamsIn M.edges U)
    (fun U => if U = O then (fun s => φ '' s) '' D else seamsIn M.distinguished U) fun U hU => by
      split_ifs with e
      · exact .inl ⟨4, _, G, D, φ, hG, hφ', e.symm, rfl, rfl⟩
      · have hd := (eq_or_disjoint hOC hU).resolve_left e
        refine (isPieceStar M ((isCutComponent_iff_of_disjoint hOC hsep hd).2 hU)).of_disjoint hOo
          hd hU (fun c hcM => ?_) fun p hpM => ?_
        · exact (hMC.subset hcM).symm.imp_right fun e => (show c = φ '' sphere (-1) 2 from e) ▸ hsub
        · exact or_iff_not_imp_right.2 fun h => ⟨hpM, fun hpc => h (hsub hpc)⟩
  have hNl : IsLowerChart N 4 {-2, 0, 2} φ := by
    have := isDrawnBelow_of_star hG (hNc ▸ hNp ▸ hφ') (by simpa using (hN O hOC).1)
      (by simpa using (hN O hOC).2)
    exact ⟨⟨by norm_num, hr₁.hole, hr₁.disjoint⟩, hNc ▸ hNp ▸ hφ', fun A hA =>
      (this.2.2.2.2 A hA).imp fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩
  have hMN : Marking.AgreeOutside O M N := agreeOutside_of_stars hOC hsep
    (by rw [hNc]; exact sep_eq_self_iff_mem_true.2 fun c hc => not_subset_piece hCs hOC hc)
    (by rw [hNp, Set.sdiff_sdiff, union_eq_self_of_subset_left hsub]) fun U hU e => by
      simpa [e] using (hN U hU).imp Eq.symm Eq.symm
  refine ⟨N, ⟨hNl, hr₁, ?_, ?_, hMN.2.2.2.2.1, fun A hAO => ?_⟩,
    ⟨hNl, hr₂, ?_, ?_, hag.1.symm.trans hMN.2.2.2.2.1, fun A hAO => ?_⟩⟩
  · simpa [hNc] using hMC
  · have hq : φ (-1 - 2 * Complex.I) ∈ φ '' sphere (-1) 2 :=
      mem_image_of_mem φ (by simp [sub_eq_add_neg, add_comm])
    suffices M.points = insert (φ (-1 - 2 * Complex.I)) N.points by simpa using this
    rw [hNp]
    refine subset_antisymm (fun x hx => ?_) (insert_subset hp sdiff_subset)
    exact or_iff_not_imp_right.2 fun h => (M.existsUnique_point _ hc).unique
      ⟨hx, by_contra fun hxc => h ⟨hx, hxc⟩⟩ ⟨hp, hq⟩
  · obtain ⟨s, hs, rfl⟩ := hA A ⟨.inl hAO.1, hAO.2⟩
    exact exists_isPreconnected_of_edge hφ sdiff_subset hs hAO
  · simpa [hNc] using hc'
  · simpa [hNp] using hp'
  · obtain ⟨s, hs, rfl⟩ := hA A ⟨.inr hAO.1, hAO.2⟩
    exact exists_isPreconnected_of_edge hφ (hc' ▸ subset_insert _ _) hs hAO

/-- **The cuts which a fusion move exchanges** are round circles in one chart. -/
theorem exists_isDrawnCut_of_isFusionMove (h : M.IsFusionMove M') :
    ∃ (N : Marking X) (φ : ℂ → S), IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 M N ∧
      IsDrawnCut 4 {-2, 0, 2} φ 1 2 M' N := by
  obtain ⟨_, hc, φ, hφ, rfl, hp, hc', hp', hag, hA⟩ := h
  exact (exists_isDrawnCut hc hφ hp hc' hp' hag hA).imp fun N h => ⟨φ, h⟩

end FurtherTheorems.MaximalMarkings
