/-
Maps of moves in a disc on labelled states.
-/
import Canon.Bridge.Proofs.KhRTwo.Arcs
import Canon.Bridge.Proofs.KhRTwo.KeepsOutside
import Canon.Bridge.Proofs.KhRTwo.OutsideEquiv
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.FloerLinks.Window.ArcDots
import Canon.Lemmas.FoamCategories.Lasagna.OuterCrossing

/-!
# The outside of a disc

Two drawn links whose diagrams and placements agree outside a disc have the same crossings and arcs
there.  So the maps of Reidemeister moves and of flat pieces in the disc, carried to the labelled
states of the mirror images, keep what lies off the disc.

## Main results

* `KhRTwo.IsOver.of_isPlain`, `KhRTwo.IsOver.of_crossParam_lt`, `KhRTwo.IsOver.of_lt_crossParam`:
  marked points along an arc.
* `KhRTwo.matches_of_agreeOutside`: what lies off the disc is found again in the second link.
* `KhRTwo.isOutsideEquiv_carry`: the maps of a Reidemeister move.
* `KhRTwo.keepsOutside_carry_of_isFlatMap`: the map of a flat piece.
-/

noncomputable section

open FloerLinks FoamCat FoamCat.DrawingCode GlFoam Set Real
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-! ### Marked points over segments -/

section Segments

variable {X : DrawnLink} {comp : Fin X.diagram.numEdges → Fin X.numComponents}
  {u : Fin X.diagram.numEdges → ℝ → ℝ} (H : IsTracing X.diagram X.link X.chart comp u)
  {q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram} {y : ℝ × ℝ}
  {e f : Fin X.diagram.numEdges} {s t : ℝ}

include H in
/-- A marked point lies over a point of a segment. -/
theorem IsOver.exists_lineMap (hq : IsOver (mirrorDrawn X) q y) :
    ∃ e, ∃ t ∈ Icc (0 : ℝ) 1,
      X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t) = y := by
  obtain ⟨i, s, rfl, -⟩ := hq
  obtain ⟨e, t, ht, he⟩ := H.cover i (2 * π * s)
  exact ⟨e, t, ht, (H.proj e t ht).symm.trans (congrArg planeProj he.symm :)⟩

include H in
/-- This point is no crossing. -/
theorem IsOver.not_isDouble (ht : t ∈ Icc (0 : ℝ) 1) (hq : IsOver (mirrorDrawn X) q
    (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t))) :
    ¬IsDouble X.link (X.link (comp e) (u e t)) := by
  obtain ⟨i, s, hs, hd, -⟩ := hq
  replace hd := (isDoublePoint_iff (X := X) (i := i) (t := s)).not.1 hd
  replace hs := (H.proj e t ht).trans hs.symm
  intro hdd
  by_cases heq : X.link (comp e) (u e t) = X.link i (2 * π * s)
  · exact hd (heq ▸ hdd)
  · exact hd ⟨mem_iUnion.2 ⟨i, _, rfl⟩, _, hdd.1, heq, hs⟩

include H in
/-- The marked point of the arc through a point of a segment lies over it. -/
theorem isOver_pointAt_segment (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ¬IsDouble X.link (X.link (comp e) (u e t))) :
    IsOver (mirrorDrawn X) (pointAt (mirrorDrawn X) (comp e) (u e t / (2 * π)))
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t)) := by
  have h := isOver_pointAt (Z := mirrorDrawn X) (i := comp e) (t := u e t / (2 * π)) (by
    rwa [isDoublePoint_iff, mul_div_cancel₀ _ two_pi_pos.ne'])
  rwa [mirrorDrawn_shadow, mul_div_cancel₀ _ two_pi_pos.ne', H.proj e t ht] at h

include H in
/-- A marked point over one point of a plain segment lies over all of it. -/
theorem IsOver.of_isPlain (he : X.diagram.IsPlain e) (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t))) :
    IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) :=
  (isOver_startMark H he hs).of_samePlace ((isOver_startMark H he ht).samePlace hq)

/-- A marked point over a point of a strand after its crossing lies over the next segment. -/
theorem IsOver.of_crossParam_lt {x : Fin X.diagram.numCrossings × Bool}
    (hf : X.diagram.IsPlain (X.diagram.succEdge (X.diagram.strand x))) (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : H.crossParam x < t) (hs : s ∈ Icc (0 : ℝ) 1) (hq : IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail (X.diagram.strand x))
        (X.diagram.head (X.diagram.strand x)) t))) :
    IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail (X.diagram.succEdge (X.diagram.strand x)))
        (X.diagram.head (X.diagram.succEdge (X.diagram.strand x))) s)) := by
  have h := isOver_pointAt_segment H ht (hq.not_isDouble H ht)
  rw [← pointAt_stretch H _ ht (right_mem_Icc.2 zero_le_one) ht.2 fun r hr hd =>
      (hlt.trans hr.1).ne' (H.eq_crossParam x ⟨ht.1.trans hr.1.le, hr.2⟩ hd),
    ← startMark_succEdge H] at h
  exact (isOver_startMark H hf hs).of_samePlace (h.samePlace hq)

/-- A marked point over a point of a strand before its crossing lies over the segment before. -/
theorem IsOver.of_lt_crossParam {x : Fin X.diagram.numCrossings × Bool} (hf : X.diagram.IsPlain f)
    (hfx : X.diagram.succEdge f = X.diagram.strand x) (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : t < H.crossParam x) (hs : s ∈ Icc (0 : ℝ) 1) (hq : IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail (X.diagram.strand x))
        (X.diagram.head (X.diagram.strand x)) t))) :
    IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail f) (X.diagram.head f) s)) := by
  have h := isOver_pointAt_segment H ht (hq.not_isDouble H ht)
  rw [pointAt_stretch H _ (left_mem_Icc.2 zero_le_one) ht ht.1 fun r hr hd =>
      (hr.2.trans_lt hlt).ne (H.eq_crossParam x ⟨hr.1.le, hr.2.trans ht.2⟩ hd)] at h
  have h' : startMark H (X.diagram.strand x) = startMark H f := by
    rw [← hfx, startMark_succEdge, pointAt_of_isPlain H hf (right_mem_Icc.2 zero_le_one)]
  exact (isOver_startMark H hf hs).of_samePlace ((h' ▸ h : IsOver _ (startMark H f) _).samePlace hq)

end Segments

/-! ### Diagrams that agree outside a disc -/

section Agree

variable {D D' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (hU : AgreeOutside D D' U m)
include hU

/-- A crossing with its point off the disc is outside. -/
theorem lt_of_isCrossPoint {c : Fin D.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) (hpU : p ∉ U) : (c : ℕ) < m := by
  by_contra hc
  obtain ⟨ho, -⟩ := hU.2.2.2.2.2.1.2.2.2 c (not_lt.1 hc)
  exact hpU (hU.1.convex.segment_subset ho.1 ho.2 hp.1)

/-- An outer crossing is one of the other diagram. -/
theorem exists_outer_crossing {c : Fin D.numCrossings} (hc : (c : ℕ) < m) :
    ∃ c' : Fin D'.numCrossings, (c : ℕ) = c' :=
  ⟨⟨c, hc.trans_le hU.2.2.2.2.2.2.1.1⟩, rfl⟩

/-- It has the same sign and the same point. -/
theorem outer_crossing_congr {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hcc : (c : ℕ) = c') (hc : (c : ℕ) < m) : (D.IsPositive c ↔ D'.IsPositive c') ∧
      ∀ p, Placement.IsCrossPoint D c p ↔ Placement.IsCrossPoint D' c' p := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hU.2.2.2.2.2.2.2.2 c c' hcc hc
  simp only [DrawnDiagram.IsPositive, Placement.IsCrossPoint, h₁, h₂, h₃, h₄, implies_true,
    and_self]

/-- The strands of an outer crossing are those of its copy. -/
theorem strand_ends {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} (hcc : (c : ℕ) = c')
    (hc : (c : ℕ) < m) (l : Bool) : D'.tail (D'.strand (c', l)) = D.tail (D.strand (c, l)) ∧
      D'.head (D'.strand (c', l)) = D.head (D.strand (c, l)) := by
  have h := hU.node_eq hcc hc
  cases l
  exacts [⟨congrFun h 1, congrFun h 3⟩, ⟨congrFun h 0, congrFun h 2⟩]

/-- A strand that leaves the disc is one of an outer crossing. -/
theorem lt_of_not_inDisc {x : Fin D.numCrossings × Bool} (hx : ¬InDisc D U (D.strand x)) :
    (x.1 : ℕ) < m := by
  by_contra hc
  obtain ⟨ho, hu⟩ := hU.2.2.2.2.2.1.2.2.2 x.1 (not_lt.1 hc)
  obtain ⟨c, l⟩ := x
  refine hx ?_
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;>
    simp only [DrawnDiagram.strand, hl, hr, cond_true, cond_false] <;> assumption

/-- The pieces at the corners of an outer crossing are outside. -/
theorem corner_mem_discOutside {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hcc : (c : ℕ) = c') (hc : (c : ℕ) < m) {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) :
    (.inr (c, k), .inr (c', k)) ∈ (Window.discOutside D D' U m).pieces := by
  have h := hU.node_eq hcc hc
  exact ⟨fun r => (Sweep.thickness_end hU.2.2.2.1 r c hk).trans_ne one_ne_zero,
    fun r => (Sweep.thickness_end hU.2.2.2.2.1 r c' hk).trans_ne one_ne_zero,
    congrFun h _, congrFun h _,
    hU.2.2.2.2.2.1.pieceTail_notMem_or_pieceHead_notMem hU.1 hc k⟩

end Agree

/-! ### Links placed alike outside a disc -/

section Links

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {m : ℕ} {y : ℝ × ℝ}
  {q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram}
  {q' : MarkedPoint (mirrorDrawn Y).diagram.toUnorientedDiagram}

/-- A point over which a marked point lies off the disc is on a segment of both diagrams. -/
theorem IsOver.exists_common_segment (hU : AgreeOutside X.diagram Y.diagram U m)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (hy : y ∉ X.chart '' U)
    (hq : IsOver (mirrorDrawn X) q y) :
    ∃ e e', ∃ t ∈ Icc (0 : ℝ) 1, ¬InDisc X.diagram U e ∧
      Y.diagram.tail e' = X.diagram.tail e ∧ Y.diagram.head e' = X.diagram.head e ∧
      X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t) = y ∧
      Y.chart (AffineMap.lineMap (Y.diagram.tail e') (Y.diagram.head e') t) = y := by
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨e, t, ht, rfl⟩ := hq.exists_lineMap H
  have hp : AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t ∉ U := fun h =>
    hy (mem_image_of_mem _ h)
  have he : ¬InDisc X.diagram U e := fun h => hp <| hU.1.convex.segment_subset h.1 h.2 <| by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  obtain ⟨e', -, h₁, h₂⟩ := hU.exists_not_inDisc he
  exact ⟨e, e', t, ht, he, h₁.symm, h₂.symm, rfl, by
    rw [← h₁, ← h₂, hch fun h => hp (interior_subset h)]⟩

/-- **Arcs outside are matched.** -/
theorem exists_matched_arc (hU : AgreeOutside X.diagram Y.diagram U m)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (hy : y ∉ X.chart '' U)
    (hq : IsOver (mirrorDrawn X) q y) (hq' : IsOver (mirrorDrawn Y) q' y) :
    ∃ e e', X.diagram.IsPlain e ∧ Y.diagram.IsPlain e' ∧
      (.inl e, .inl e') ∈ ((Window.discOutside X.diagram Y.diagram U m).saturated 2).pieces ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsOver (mirrorDrawn X) q
        (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsOver (mirrorDrawn Y) q'
        (Y.chart (AffineMap.lineMap (Y.diagram.tail e') (Y.diagram.head e') s)) := by
  obtain ⟨e, e', t, ht, he, h₁, h₂, rfl, hy'⟩ := hq.exists_common_segment hU hch hy
  rw [← hy'] at hq'
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨comp', u', H'⟩ := exists_isTracing Y.draws
  have he' : ¬InDisc Y.diagram U e' := by rwa [InDisc, h₁, h₂]
  by_cases hp : X.diagram.IsPlain e
  · have hp' : Y.diagram.IsPlain e' := by
      by_contra hn
      obtain ⟨x, rfl⟩ := Y.diagram.not_isPlain_iff.1 hn
      have hc := lt_of_not_inDisc hU.symm he'
      obtain ⟨c, hxc⟩ := exists_outer_crossing hU.symm hc
      refine X.diagram.not_isPlain_strand (c, x.2) ?_
      rwa [X.diagram.head_injective ((strand_ends hU.symm hxc hc x.2).2.trans h₂)]
    exact ⟨e, e', hp, hp',
      ⟨_, Window.inl_mem_discOutside hp hp' he h₁ h₂, fun _ => rfl, fun _ => rfl⟩,
      fun s hs => hq.of_isPlain H hp ht hs, fun s hs => hq'.of_isPlain H' hp' ht hs⟩
  · obtain ⟨⟨c, l⟩, rfl⟩ := X.diagram.not_isPlain_iff.1 hp
    have hc := lt_of_not_inDisc hU he
    obtain ⟨c', hcc⟩ := exists_outer_crossing hU hc
    obtain ⟨h₃, h₄⟩ := strand_ends hU hcc hc l
    obtain rfl : Y.diagram.strand (c', l) = e' := Y.diagram.head_injective (h₄.trans h₂.symm)
    have hpar : H'.crossParam (c', l) = H.crossParam (c, l) := by
      have k : Placement.IsCrossPoint Y.diagram c' (AffineMap.lineMap
          (X.diagram.tail (X.diagram.strand (c, l))) (X.diagram.head (X.diagram.strand (c, l)))
          (H.crossParam (c, l))) := ((outer_crossing_congr hU hcc hc).2 _).1
        (H.exists_strandPoint (c, l)).choose_spec.2.1
      have k' := (H'.exists_strandPoint (c', l)).choose_spec.2.1
      rw [← h₁, ← h₂] at k
      exact AffineMap.lineMap_injective ℝ (Y.diagram.tail_ne_head _)
        (Placement.crossPoint_unique k' k)
    rcases lt_trichotomy t (H.crossParam (c, l)) with hlt | rfl | hlt
    · obtain ⟨f, hf⟩ := X.diagram.succEdge.surjective (X.diagram.strand (c, l))
      obtain ⟨f', hf'⟩ := Y.diagram.succEdge.surjective (Y.diagram.strand (c', l))
      have hfh : X.diagram.tail (X.diagram.strand (c, l)) = X.diagram.head f := by
        rw [← hf, X.diagram.tail_succEdge]
      have hfh' : Y.diagram.tail (Y.diagram.strand (c', l)) = Y.diagram.head f' := by
        rw [← hf', Y.diagram.tail_succEdge]
      have hfp := (X.apart _ _ hfh).resolve_right hp
      have hfp' := (Y.apart _ _ hfh').resolve_right (Y.diagram.not_isPlain_strand _)
      have hz := corner_mem_discOutside hU hcc hc (k := bif l then 0 else 1) (by cases l <;> simp)
      refine ⟨f, f', hfp, hfp', ⟨_, hz, fun r => ?_, fun r => ?_⟩,
        fun s hs => hq.of_lt_crossParam H hfp hf ht hlt hs,
        fun s hs => hq'.of_lt_crossParam H' hfp' hf' ht (hpar ▸ hlt) hs⟩
      · exact Window.pieceDot_eq_of_meet (Window.pieceThickness_inl_ne_zero hfp r) (hz.1 r) rfl
          ((X.diagram.entryPiece_ends (c, l)).1.trans hfh)
      · exact Window.pieceDot_eq_of_meet (Window.pieceThickness_inl_ne_zero hfp' r) (hz.2.1 r) rfl
          ((Y.diagram.entryPiece_ends (c', l)).1.trans hfh')
    · exact absurd (H.isDouble_strandPoint (c, l)) (hq.not_isDouble H ht)
    · have hfp := (X.apart _ _ (X.diagram.tail_succEdge _)).resolve_left hp
      have hfp' := (Y.apart _ _ (Y.diagram.tail_succEdge _)).resolve_left
        (Y.diagram.not_isPlain_strand (c', l))
      have hz := corner_mem_discOutside hU hcc hc (k := bif l then 6 else 7) (by cases l <;> simp)
      refine ⟨_, _, hfp, hfp', ⟨_, hz, fun r => ?_, fun r => ?_⟩,
        fun s hs => hq.of_crossParam_lt H hfp ht hlt hs,
        fun s hs => hq'.of_crossParam_lt H' hfp' ht (hpar ▸ hlt) hs⟩
      · exact (Window.pieceDot_eq_of_meet (hz.1 r) (Window.pieceThickness_inl_ne_zero hfp r)
          (X.diagram.entryPiece_ends (c, l)).2 (X.diagram.tail_succEdge _)).symm
      · exact (Window.pieceDot_eq_of_meet (hz.2.1 r) (Window.pieceThickness_inl_ne_zero hfp' r)
          (Y.diagram.entryPiece_ends (c', l)).2 (Y.diagram.tail_succEdge _)).symm

/-- **The outside of a disc is matched.** -/
theorem matchesOver_discOutside (hU : AgreeOutside X.diagram Y.diagram U m)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) :
    MatchesOver ((Window.discOutside X.diagram Y.diagram U m).saturated 2) id (X.chart '' U)ᶜ where
  crossing x x' hx hxx := by
    obtain ⟨c, p, hp, hpx⟩ := exists_isAt x
    obtain ⟨d, r, hr, hrx⟩ := exists_isAt x'
    have hpU : p ∉ U := fun h => hx (hpx ▸ mem_image_of_mem _ h)
    have hc := lt_of_isCrossPoint hU hp hpU
    obtain ⟨c', hcc⟩ := exists_outer_crossing hU hc
    obtain ⟨hpos, hcp⟩ := outer_crossing_congr hU hcc hc
    obtain rfl : r = p := Y.chart.injective <| by
      rw [← hrx, hxx, id, hpx, hch fun h => hpU (interior_subset h)]
    obtain rfl := Placement.crossPoint_injective ((hcp r).1 hp) hr
    exact ⟨c, c', ⟨r, hp, hpx⟩, ⟨r, hr, hrx⟩, ⟨hcc, hc⟩, hpos⟩
  arc y hy q q' hq hq' := by
    obtain ⟨e, e', he, he', hee, h, h'⟩ := exists_matched_arc hU hch hy hq hq'
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact ⟨e, e', he, he', hee, ⟨_, hhalf, h _ (Ioo_subset_Icc_self hhalf)⟩, _, hhalf,
      h' _ (Ioo_subset_Icc_self hhalf)⟩

/-- What lies off the disc is found again in the second link. -/
theorem matches_of_agreeOutside (hU : AgreeOutside X.diagram Y.diagram U m)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) :
    Matches (mirrorDrawn X) (mirrorDrawn Y) id (X.chart '' U)ᶜ where
  crossing x hx := by
    obtain ⟨comp', u', H'⟩ := exists_isTracing Y.draws
    obtain ⟨σ, hσ⟩ := exists_crossings H'
    obtain ⟨c, p, hp, hpx⟩ := exists_isAt x
    have hpU : p ∉ U := fun h => hx (hpx ▸ mem_image_of_mem _ h)
    have hc := lt_of_isCrossPoint hU hp hpU
    obtain ⟨c', hcc⟩ := exists_outer_crossing hU hc
    obtain ⟨r, hr, hrx⟩ := (hσ c').1
    refine ⟨σ c', ?_⟩
    rw [hrx, id, hpx, Placement.crossPoint_unique hr (((outer_crossing_congr hU hcc hc).2 p).1 hp),
      hch fun h => hpU (interior_subset h)]
  arc y hy q hq := by
    obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
    obtain ⟨comp', u', H'⟩ := exists_isTracing Y.draws
    obtain ⟨e, e', t, ht, he, h₁, h₂, rfl, hy'⟩ := hq.exists_common_segment hU hch hy
    refine ⟨_, hy' ▸ isOver_pointAt_segment H' ht fun hd => ?_⟩
    obtain ⟨c', -, -, hp'⟩ := H'.exists_crossing_of_isDouble ht hd
    rw [h₁, h₂] at hp'
    have hc := lt_of_isCrossPoint hU.symm hp' fun h => hy (mem_image_of_mem _ h)
    obtain ⟨c, hcc⟩ := exists_outer_crossing hU.symm hc
    obtain ⟨a, ha, b, hb, hab, ea, eb⟩ := Placement.isDouble_crossPoint X.draws
      (((outer_crossing_congr hU.symm hcc hc).2 _).1 hp')
    rw [← H.proj e t ht] at ea eb
    refine hq.not_isDouble H ht ⟨mem_iUnion.2 ⟨_, _, rfl⟩, ?_⟩
    by_cases h : a = X.link (comp e) (u e t)
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm), eb⟩
    · exact ⟨a, ha, h, ea⟩

end Links

/-! ### Carried equivalences -/

section Carry

variable {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
  {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} {U : Set (ℝ × ℝ)}
  {f : GradedChainMap 2 X.diagram Y.diagram 0} {g : GradedChainMap 2 Y.diagram X.diagram 0}

/-- The carried map of a chain map of degree `0` keeps both degrees. -/
theorem keepsDegrees_carry (h : IsComparison X φ) (h' : IsComparison Y φ') :
    KeepsDegrees (mirrorDrawn X) (mirrorDrawn Y) (carry h φ' f.toFun) := fun _ _ hv => by
  simpa using exists_of_carry_apply_ne_zero h h' f.shifts hv

/-- The carried maps of chain maps inverse up to homotopy are inverse on homology. -/
theorem eqOnHomology_carry_comp (h : IsComparison X φ) (h' : IsComparison Y φ')
    (hfg : FoamKom.IsHomotopic (FoamKom.compose f g) (FoamKom.identity 2 X.diagram)) :
    EqOnHomology ℤ (carry h' φ g.toFun ∘ₗ carry h φ' f.toFun) LinearMap.id := by
  have e := eqOnHomology_carry h h hfg
  have e₁ : carry h φ (FoamKom.compose f g).toFun = carry h' φ g.toFun ∘ₗ carry h φ' f.toFun :=
    carry_comp h h' h f.toFun g.toFun
  have e₂ : carry h φ (FoamKom.identity 2 X.diagram).toFun = LinearMap.id := carry_id h
  rwa [e₁, e₂] at e

/-- Maps that are linear over the outside of a disc are carried to maps that keep it. -/
theorem keepsOutside_carry_disc {m : ℕ} {d : ℤ} {f : GradedChainMap 2 X.diagram Y.diagram d}
    (hU : AgreeOutside X.diagram Y.diagram U m) (hch : EqOn X.chart Y.chart (interior U)ᶜ)
    (hf : Window.IsOutsideLinear (Window.discOutside X.diagram Y.diagram U m) f)
    (h : IsComparison X φ) (h' : IsComparison Y φ') :
    KeepsOutside (mirrorDrawn X) (mirrorDrawn Y) id (X.chart '' U)ᶜ (carry h φ' f.toFun) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨σ, hσ⟩ := exists_crossings H
  exact keepsOutside_carry h h' (fun c => ⟨σ c, (hσ c).1⟩) hf.saturated
    (matchesOver_discOutside hU hch)

/-- **Flat pieces keep the outside of the disc.** -/
theorem keepsOutside_carry_of_isFlatMap {T : LocalTerm 2} {d : ℤ}
    {f : GradedChainMap 2 X.diagram Y.diagram d} (hf : IsFlatMap U T f)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (h : IsComparison X φ) (h' : IsComparison Y φ') :
    KeepsOutside (mirrorDrawn X) (mirrorDrawn Y) id (X.chart '' U)ᶜ (carry h φ' f.toFun) :=
  keepsOutside_carry_disc (Window.isOutsideLinear_of_isFlatMap hf).1 hch
    (Window.isOutsideLinear_of_isFlatMap hf).2 h h'

/-- **Reidemeister moves give equivalences that keep the outside of the disc.** -/
theorem isOutsideEquiv_carry (hf : IsReidemeisterMap U f)
    (hch : EqOn X.chart Y.chart (interior U)ᶜ) (h : IsComparison X φ) (h' : IsComparison Y φ') :
    ∃ g : GradedChainMap 2 Y.diagram X.diagram 0,
      IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) (X.chart '' U)ᶜ
        (carry h φ' f.toFun) (carry h' φ g.toFun) := by
  obtain ⟨m, g, hU, hfg, hlf, hlg⟩ := Window.isOutsideLinear_of_isReidemeisterMap hf
  obtain ⟨h₁, h₂⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := ⟨X.diagram⟩)
    (Y := ⟨Y.diagram⟩) hfg
  have himg : Equiv.refl (ℝ × ℝ) '' (X.chart '' U)ᶜ = (Y.chart '' U)ᶜ := by
    rw [Equiv.coe_refl, image_id, ← image_compl_eq X.chart.bijective,
      ← image_compl_eq Y.chart.bijective]
    exact (hch.mono (compl_subset_compl.2 interior_subset)).image_eq
  refine ⟨g, matches_of_agreeOutside hU hch, ?_, khovanovDifferential_comp_carry h h' f,
    khovanovDifferential_comp_carry h' h g, keepsDegrees_carry h h', keepsDegrees_carry h' h,
    keepsOutside_carry_disc hU hch hlf h h', ?_,
    eqOnHomology_carry_comp h h' (FoamKom.homMk_eq_iff (X := ⟨X.diagram⟩) (Y := ⟨X.diagram⟩).1 h₁),
    eqOnHomology_carry_comp h' h (FoamKom.homMk_eq_iff (X := ⟨Y.diagram⟩) (Y := ⟨Y.diagram⟩).1 h₂)⟩
  · rw [himg]
    exact matches_of_agreeOutside hU.symm hch.symm
  · rw [himg]
    exact keepsOutside_carry_disc hU.symm hch.symm hlg h' h

end Carry

end KhRTwo

end
