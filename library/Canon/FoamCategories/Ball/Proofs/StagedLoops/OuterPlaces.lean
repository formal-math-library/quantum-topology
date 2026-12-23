/-
Marks and places outside the disc of a window.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places
import Canon.Lemmas.FloerLinks.Sweep.WindowSteps

/-!
# Places outside a window

Two drawings that agree outside a disc, with charts agreeing there, have one crossing over every
double point outside.  At a free point outside both have a piece that is placed there: the segment
itself if it is plain, else the leg of its crossing, whose inner node lies off the strictly convex
disc even where the leg begins on the rim.  So a tracked point from which a free run leads out of
the disc is at pieces outside.

## Main results

* `FloerLinks.Sweep.exists_outer_crossing`: crossings outside are shared.
* `FloerLinks.Sweep.exists_outer_place`: pieces at points that run out of the disc are shared.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n k : ℕ} {α α' : Type*} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {U : Set (ℝ × ℝ)}

/-- **Crossings outside are shared**, numbers and points included. -/
theorem exists_outer_crossing (hA : AgreeOutside a.diagram b.diagram U k)
    (hχ : EqOn a.chart b.chart (interior U)ᶜ) {c : Fin a.diagram.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint a.diagram c p) (hU : p ∉ U) :
    (c : ℕ) < k ∧ ∃ c' : Fin b.diagram.numCrossings, (c' : ℕ) = c ∧
      Placement.IsCrossPoint b.diagram c' p ∧ b.chart p = a.chart p := by
  obtain ⟨hconv, -, -, -, -, hfit, hfit', -, hcorner⟩ := id hA
  have hc : (c : ℕ) < k := by
    by_contra hk
    obtain ⟨ho, -⟩ := hfit.2.2.2 c (not_lt.1 hk)
    exact hU (hconv.convex.segment_subset ho.1 ho.2 hp.1)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcorner c ⟨c, hc.trans_le hfit'.1⟩ rfl hc
  refine ⟨hc, ⟨c, hc.trans_le hfit'.1⟩, rfl, ⟨?_, ?_⟩, (hχ fun h => hU (interior_subset h)).symm⟩
  · exact h₁ ▸ h₂ ▸ hp.1
  · exact h₃ ▸ h₄ ▸ hp.2

/-- A piece that begins or ends where a plain segment ends or begins is a passage from it. -/
theorem eqvGen_of_adjacent {D : DrawnDiagram} (m : α → Fin D.numCrossings) {q : D.Piece}
    {e : Fin D.numEdges} (hq : IsThinPiece D q) (he : IsThinPiece D (.inl e))
    (h : D.pieceHead q = D.tail e ∨ D.pieceTail q = D.head e) :
    Relation.EqvGen (IsPassage m) q (.inl e) := by
  rcases h with h | h
  · obtain ⟨g, hgt, -⟩ := D.existsUnique_prev e
    exact .rel _ _ (.meet hq he (e := g) (h.trans hgt.symm) hgt.symm)
  · exact .symm _ _ (.rel _ _ (.meet he hq (e := e) rfl h))

/-- Pieces at a free point outside: both are placed there. -/
theorem exists_outer_place_at (hA : AgreeOutside a.diagram b.diagram U k)
    (hχ : EqOn a.chart b.chart (interior U)ᶜ) {w : ℝ × ℝ} (hw : w ∈ freeSupport a.diagram)
    (hU : w ∉ U) (m : α → Fin a.diagram.numCrossings) (m' : α' → Fin b.diagram.numCrossings) :
    ∃ q q', IsPiecePlace a m q (a.chart w) ∧ IsPiecePlace b m' q' (a.chart w) ∧
      IsOuterPair a.diagram b.diagram U q q' := by
  obtain ⟨hconv, -, -, -, -, hfit, hfit', -, hcorner⟩ := id hA
  have hwχ : a.chart w = b.chart w := hχ fun h => hU (interior_subset h)
  obtain ⟨g, hg⟩ := mem_iUnion.1 hw.1
  have hgU : ¬ InDisc a.diagram U g := fun h => hU (hconv.convex.segment_subset h.1 h.2 hg)
  by_cases hpl : a.diagram.IsPlain g
  · obtain ⟨e', he', hpair⟩ := exists_isOuterPair hA hpl (not_and_or.1 hgU)
    obtain ⟨-, -, ht, hh, -⟩ := id hpair
    have hwb : w ∈ segment ℝ (b.diagram.tail e') (b.diagram.head e') :=
      show w ∈ segment ℝ (b.diagram.pieceTail (.inl e')) (b.diagram.pieceHead (.inl e')) by
        rw [ht, hh]
        exact hg
    exact ⟨.inl g, .inl e', ⟨g, hpl, .refl _, w, hg, JoinedIn.refl ⟨w, hw, rfl⟩⟩,
      ⟨e', he', .refl _, w, hwb, hwχ ▸ JoinedIn.refl
        ⟨w, plainSupport_subset_freeSupport (mem_iUnion₂.2 ⟨e', he', hwb⟩), hwχ.symm⟩⟩, hpair⟩
  obtain ⟨⟨c, l⟩, rfl⟩ := a.diagram.not_isPlain_iff.1 hpl
  have hover : ∀ {D : DrawnDiagram} (c : Fin D.numCrossings) (l : Bool),
      D.strand (c, l) = D.overEdge c ∨ D.strand (c, l) = D.underEdge c := fun {D} c l => by
    rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> cases l <;>
      simp [DrawnDiagram.strand, hl, hr]
  have hck : (c : ℕ) < k := by
    by_contra hk
    obtain ⟨ho, hu⟩ := hfit.2.2.2 c (not_lt.1 hk)
    rcases hover c l with e | e
    exacts [hgU (e ▸ ho), hgU (e ▸ hu)]
  set c' : Fin b.diagram.numCrossings := ⟨c, hck.trans_le hfit'.1⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcorner c c' rfl hck
  have hpos : a.diagram.IsPositive c ↔ b.diagram.IsPositive c' := by
    simp only [DrawnDiagram.IsPositive, h₁, h₂, h₃, h₄]
  have hstrand : ∀ l, a.diagram.tail (a.diagram.strand (c, l)) =
      b.diagram.tail (b.diagram.strand (c', l)) ∧
      a.diagram.head (a.diagram.strand (c, l)) = b.diagram.head (b.diagram.strand (c', l)) := by
    intro l
    rcases a.diagram.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩ <;>
      rcases b.diagram.strands c' with ⟨hp', hl', hr'⟩ | ⟨hp', hl', hr'⟩ <;>
      first
        | exact absurd (hpos.1 hp) hp'
        | exact absurd (hpos.2 hp') hp
        | (cases l <;> simp [DrawnDiagram.strand, hl, hr, hl', hr', h₁, h₂, h₃, h₄])
  have hnode : ∀ j, b.diagram.node c' j = a.diagram.node c j := fun j => by
    obtain ⟨e₁, e₂⟩ := hstrand true
    obtain ⟨e₃, e₄⟩ := hstrand false
    simp only [DrawnDiagram.strand, cond_true, cond_false] at e₁ e₂ e₃ e₄
    simp only [DrawnDiagram.node, e₁, e₂, e₃, e₄]
  -- the inner nodes are off the disc
  have hnodeU : ∀ i j, i ≠ j → a.diagram.node c i ∈ U → a.diagram.node c j ∉ U := by
    intro i j hij hi hj
    have hne := fun h => hij (a.diagram.node_injective c h)
    have hmid : midpoint ℝ (a.diagram.node c i) (a.diagram.node c j) ∈
        openSegment ℝ (a.diagram.node c i) (a.diagram.node c j) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [midpoint_eq_smul_add, smul_add]; norm_num⟩
    exact (hfit.2.2.1 c hck).subset ⟨(convex_convexHull ℝ _).segment_subset
      (a.diagram.node_mem_hull c i) (a.diagram.node_mem_hull c j)
      (openSegment_subset_segment ℝ _ _ hmid), hconv.openSegment_subset hi hj hne hmid⟩
  rw [segment_eq_image_lineMap] at hg
  obtain ⟨s, hs, rfl⟩ := hg
  obtain ⟨t, ht⟩ := exists_crossParam a.apart
  obtain ⟨-, ht₀⟩ := ht c _ (hover c l)
  obtain ⟨et, eh⟩ := hstrand l
  have ht₀' : Placement.IsCrossPoint b.diagram c'
      (AffineMap.lineMap (b.diagram.tail (b.diagram.strand (c', l)))
        (b.diagram.head (b.diagram.strand (c', l))) (t (a.diagram.strand (c, l)))) := by
    rw [← et, ← eh]
    exact ⟨h₁ ▸ h₂ ▸ ht₀.1, h₃ ▸ h₄ ▸ ht₀.2⟩
  have thinb := fun {f} (hf : b.diagram.IsPlain f) => isThinPiece_of_isPlain b.uncoloured hf
  have thina := fun {f} (hf : a.diagram.IsPlain f) => isThinPiece_of_isPlain a.uncoloured hf
  have hline : AffineMap.lineMap (a.diagram.tail (a.diagram.strand (c, l)))
      (a.diagram.head (a.diagram.strand (c, l))) s =
      AffineMap.lineMap (b.diagram.tail (b.diagram.strand (c', l)))
        (b.diagram.head (b.diagram.strand (c', l))) s := by rw [et, eh]
  rcases lt_trichotomy s (t (a.diagram.strand (c, l))) with h | h | h
  · obtain ⟨g, hgt, -⟩ := a.diagram.existsUnique_prev (a.diagram.strand (c, l))
    obtain ⟨g', hgt', -⟩ := b.diagram.existsUnique_prev (b.diagram.strand (c', l))
    have hgp := (a.apart g _ hgt.symm).resolve_right (a.diagram.not_isPlain_strand _)
    have hgp' := (b.apart g' _ hgt'.symm).resolve_right (b.diagram.not_isPlain_strand _)
    set j : Fin 8 := bif l then 0 else 1
    have thin : IsThinPiece a.diagram (.inr (c, j)) ∧ IsThinPiece b.diagram (.inr (c', j)) := by
      constructor <;> intro r <;> cases l <;>
        first | exact a.uncoloured _ | exact b.uncoloured _
    refine ⟨.inr (c, j), .inr (c', j), ⟨g, hgp, eqvGen_of_adjacent m thin.1 (thina hgp) (.inr ?_),
      a.diagram.tail (a.diagram.strand (c, l)), hgt ▸ right_mem_segment ℝ _ _,
      ((joinedIn_end a.apart (hover c l) hs ht₀).1 h).map a.chart.continuous⟩,
      ⟨g', hgp', eqvGen_of_adjacent m' thin.2 (thinb hgp') (.inr ?_),
      b.diagram.tail (b.diagram.strand (c', l)), hgt' ▸ right_mem_segment ℝ _ _, ?_⟩,
      thin.1, thin.2, hnode _, hnode _,
      not_and_or.1 fun hj => hnodeU _ _ ?_ hj.1 hj.2⟩
    · rw [hgt]
      cases l <;> rfl
    · rw [hgt']
      cases l <;> rfl
    · have hj := ((joinedIn_end b.apart (hover c' l) hs ht₀').1 h).map b.chart.continuous
      rwa [← hline, ← hwχ] at hj
    · cases l <;> decide
  · exact absurd (h ▸ ht₀) (hw.2 c)
  · obtain ⟨g, hgt, -⟩ := a.diagram.existsUnique_next (a.diagram.strand (c, l))
    obtain ⟨g', hgt', -⟩ := b.diagram.existsUnique_next (b.diagram.strand (c', l))
    have hgp := (a.apart _ g hgt).resolve_left (a.diagram.not_isPlain_strand _)
    have hgp' := (b.apart _ g' hgt').resolve_left (b.diagram.not_isPlain_strand _)
    set j : Fin 8 := bif l then 6 else 7
    have thin : IsThinPiece a.diagram (.inr (c, j)) ∧ IsThinPiece b.diagram (.inr (c', j)) := by
      constructor <;> intro r <;> cases l <;>
        first | exact a.uncoloured _ | exact b.uncoloured _
    refine ⟨.inr (c, j), .inr (c', j), ⟨g, hgp, eqvGen_of_adjacent m thin.1 (thina hgp) (.inl ?_),
      a.diagram.head (a.diagram.strand (c, l)), hgt ▸ left_mem_segment ℝ _ _,
      ((joinedIn_end a.apart (hover c l) hs ht₀).2 h).map a.chart.continuous⟩,
      ⟨g', hgp', eqvGen_of_adjacent m' thin.2 (thinb hgp') (.inl ?_),
      b.diagram.head (b.diagram.strand (c', l)), hgt' ▸ left_mem_segment ℝ _ _, ?_⟩,
      thin.1, thin.2, hnode _, hnode _,
      not_and_or.1 fun hj => hnodeU _ _ ?_ hj.1 hj.2⟩
    · rw [hgt]
      cases l <;> rfl
    · rw [hgt']
      cases l <;> rfl
    · have hj := ((joinedIn_end b.apart (hover c' l) hs ht₀').2 h).map b.chart.continuous
      rwa [← hline, ← hwχ] at hj
    · cases l <;> decide

/-- **Pieces at points that run out of the disc are shared**: a free run of both links over one
curve of the plane leads from the point out of the disc. -/
theorem exists_outer_place (hA : AgreeOutside a.diagram b.diagram U k)
    (hχ : EqOn a.chart b.chart (interior U)ᶜ) {i : Fin n} {s v : ℝ}
    (hv : planeProj (L i v) ∉ a.chart '' U)
    (hrun : ∀ u ∈ uIcc s v, ¬ IsDouble L (L i u) ∧ ¬ IsDouble L' (L' i u) ∧
      planeProj (L' i u) = planeProj (L i u))
    (m : α → Fin a.diagram.numCrossings) (m' : α' → Fin b.diagram.numCrossings) :
    ∃ q q', IsPiecePlace a m q (planeProj (L i s)) ∧
      IsPiecePlace b m' q' (planeProj (L' i s)) ∧ IsOuterPair a.diagram b.diagram U q q' := by
  obtain ⟨w, hw, hwv⟩ := (planeProj_mem_image_freeSupport a).2 (hrun v right_mem_uIcc).1
  obtain ⟨q, q', hq, hq', hpair⟩ :=
    exists_outer_place_at hA hχ hw (fun h => hv ⟨w, h, hwv⟩) m m'
  rw [hwv] at hq hq'
  have hpath : ∀ {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (d : SameLink.Drawing K),
      (∀ u ∈ uIcc s v, ¬ IsDouble K (K i u)) →
      JoinedIn (d.chart '' freeSupport d.diagram) (planeProj (K i v)) (planeProj (K i s)) := by
    intro K d hd
    have hc : Continuous fun u => planeProj (K i u) := by
      have := (K.contMDiff i).continuous
      simp only [planeProj]
      fun_prop
    refine JoinedIn.ofLine (f := fun z => planeProj (K i (AffineMap.lineMap v s z)))
      (hc.comp AffineMap.lineMap_continuous).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine (planeProj_mem_image_freeSupport d).2 (hd _ ?_)
    rw [← segment_eq_uIcc, segment_symm, segment_eq_image_lineMap]
    exact ⟨z, hz, rfl⟩
  refine ⟨q, q', hq.congr (hpath a fun u hu => (hrun u hu).1), ?_, hpair⟩
  rw [← (hrun v right_mem_uIcc).2.2] at hq'
  exact hq'.congr (hpath b fun u hu => (hrun u hu).2.1)

end FloerLinks.Sweep

end
