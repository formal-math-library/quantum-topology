/-
A diagram is drawn wherever a subdivision of it is drawn.
-/
import Canon.Lemmas.FloerLinks.SameLink.Merge
import Canon.Lemmas.FloerLinks.SameLink.Refinement
import Canon.Lemmas.FloerLinks.SmallMove.Subdivision

/-!
# Joining cut segments keeps the link

A diagram whose subdivision is drawn on a link is drawn there by the same placement: its segments
cut at the starts of the pieces are the pieces, and cut segments merge.

## Main results

* `FloerLinks.InnerMoves.draws_of_uncut`: the statement.
-/

open Set AffineMap GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A diagram is drawn by the placement that draws a subdivision. -/
theorem draws_of_uncut (h : IsSegmentSubdivision D D' p σ) (hd : Draws D' L k) :
    Draws D L k := by
  classical
  choose a b ha hab hb hat hbt using h.exists_params
  let S : Fin D.numEdges → Finset ℝ :=
    fun x => insert 1 ((Finset.univ.filter fun e => p e = x).image a)
  have hS_mem : ∀ {x y}, y ∈ S x → y = 1 ∨ ∃ e, p e = x ∧ a e = y := fun hy => by
    simpa [S] using hy
  have hpar : ∀ x {s t : ℝ}, lineMap (D.tail x) (D.head x) s = lineMap (D.tail x) (D.head x) t →
      s = t := fun x _ _ hst => lineMap_injective ℝ (D.tail_ne_head x) hst
  have ha_mem : ∀ e, a e ∈ S (p e) := fun e => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
  -- segments in crossings are whole
  have hwhole : ∀ {e f}, D'.tail e = D.tail (p e) → D'.head e = D.head (p e) → p f = p e →
      f = e ∧ a e = 0 := fun {e f} ht hh hf =>
    ⟨h.eq_of_whole hf ht hh, hpar _ ((hat e).symm.trans (ht.trans (lineMap_apply_zero _ _).symm))⟩
  have hcut : ∀ {x c}, (x = D.overEdge c ∨ x = D.underEdge c) → ∀ {y}, y ∈ S x →
      y = 0 ∨ y = 1 := by
    intro x c hx y hy
    rcases hS_mem hy with rfl | ⟨e, rfl, rfl⟩
    · exact Or.inr rfl
    obtain ⟨ht, hh⟩ := h.whole_of_not_isPlain (e := e) fun hp =>
      hx.elim (fun q => (hp c).1 q.symm) fun q => (hp c).2 q.symm
    exact Or.inl (hwhole ht hh rfl).2
  have hS : IsCuts D S :=
    ⟨fun x => by
      obtain ⟨e, rfl, he⟩ := h.exists_first x
      exact hpar _ ((hat e).symm.trans (he.trans (lineMap_apply_zero _ _).symm)) ▸ ha_mem e,
    fun _ => Finset.mem_insert_self _ _, fun x y hy => by
      rcases hS_mem hy with rfl | ⟨e, -, rfl⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨ha e, (hab e).le.trans (hb e)⟩,
    fun c hc => (hcut (.inl rfl) hc).elim (overParam_mem c).1.ne' (overParam_mem c).2.ne,
    fun c hc => (hcut (.inr rfl) hc).elim (underParam_mem c).1.ne' (underParam_mem c).2.ne⟩
  -- the end of a piece is a cut, and none lies inside a piece
  have hb_mem : ∀ e, b e ∈ S (p e) := fun e => by
    by_cases hl : D'.head e = D.head (p e)
    · rw [hpar _ ((hbt e).symm.trans (hl.trans (lineMap_apply_one _ _).symm))]
      exact hS.one_mem _
    · obtain ⟨f, hf, hef⟩ := h.exists_follows_of_ne hl
      have hfe : D'.tail f = D'.head e := hef
      rw [← hpar (p e) (((hat f).trans (by rw [hf])).symm.trans (hfe.trans (hbt e))), ← hf]
      exact ha_mem f
  have hbet : ∀ e, ∀ y ∈ S (p e), y ≤ a e ∨ b e ≤ y := fun e y hy => by
    rcases hS_mem hy with rfl | ⟨g, hg, rfl⟩
    · exact Or.inr (hb e)
    by_contra! hy'
    have hge : g ≠ e := fun q => hy'.1.ne' (congrArg a q)
    have htg : D'.tail g = lineMap (D.tail (p e)) (D.head (p e)) (a g) := by rw [hat g, hg]
    by_cases hp : D.IsPlain (p e)
    · have hon : D'.tail g ∈ segment ℝ (D'.tail e) (D'.head e) := by
        rw [htg, hat e, hbt e, ← image_segment]
        exact mem_image_of_mem _ (segment_eq_Icc (hab e).le ▸ ⟨hy'.1.le, hy'.2.le⟩)
      rcases (meet_of_isPlain D' hge.symm ((h.isPlain_iff e).2 hp)
        ⟨hon, left_mem_segment ℝ _ _⟩).1 with q | q
      · exact hy'.1.ne' (hpar _ (htg.symm.trans (q.trans (hat e))))
      · exact hy'.2.ne (hpar _ (htg.symm.trans (q.trans (hbt e))))
    · obtain ⟨ht, hh⟩ := h.whole_of_not_isPlain hp
      exact hge (hwhole ht hh hg).1
  have hpiece : ∀ q : Fin (cutPieces D S).card, ∃ e, p e = parent q ∧ a e = start q := fun q => by
    obtain ⟨hm, -, h1, -⟩ := hS.piece_spec q
    exact (hS_mem hm).resolve_left h1.ne
  choose ν hν hνa using hpiece
  have hstop : ∀ q, stop q = b (ν q) := fun q => by
    rw [stop, ← hν q, ← hνa q]
    exact nextCut_eq (hS.one_mem _) (hb_mem _) (hab _) ((hab _).trans_le (hb _)) (hbet _)
  have hν_eq : ∀ q e, parent q = p e → start q = a e → ν q = e := fun q e hp hs =>
    tail_injective D' (by rw [hat (ν q), hat e, hν q, hνa q, hp, hs])
  have htail : ∀ q, (cutDiagram D S hS).tail q = D'.tail (ν q) := fun q => by
    show point D (parent q) (start q) = _
    rw [hat (ν q), hν q, hνa q]
    rfl
  have hhead : ∀ q, (cutDiagram D S hS).head q = D'.head (ν q) := fun q => by
    show point D (parent q) (stop q) = _
    rw [hbt (ν q), hν q, ← hstop q]
    rfl
  refine draws_of_cut hS (IsCarriedInto.draws (E := cutDiagram D S hS) (h := k) (p := ν)
    (φ := fun _ => id) (σ := σ.symm)
    ⟨fun _ => continuousOn_id, fun _ => strictMono_id.strictMonoOn _, fun _ => mapsTo_id _,
      fun q s _ => ?_, fun q q' hq => ?_, fun e s hs => ?_, fun c => ?_, fun c => ?_⟩ hd.1 hd)
  · rw [htail, hhead]
    rfl
  · exact Or.inr ⟨(htail q').symm.trans (hq.trans (hhead q)), rfl, rfl⟩
  · exact ⟨pieceFrom (p e) (a e) (ha_mem e) ((hab e).trans_le (hb e)).ne, s, hs,
      hν_eq _ e (parent_pieceFrom ..) (start_pieceFrom ..), rfl⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    show ν (hS.overPiece (σ.symm (σ c))) = _
    rw [σ.symm_apply_apply]
    obtain ⟨h₁, h₂, h₃⟩ := h.over c
    exact h.eq_of_whole ((hν _).trans ((hS.parent_overPiece c).trans h₁.symm))
      (h₂.trans (by rw [h₁])) (h₃.trans (by rw [h₁]))
  · obtain ⟨c, rfl⟩ := σ.surjective c
    show ν (hS.underPiece (σ.symm (σ c))) = _
    rw [σ.symm_apply_apply]
    obtain ⟨h₁, h₂, h₃⟩ := h.under c
    exact h.eq_of_whole ((hν _).trans ((hS.parent_underPiece c).trans h₁.symm))
      (h₂.trans (by rw [h₁])) (h₃.trans (by rw [h₁]))

end FloerLinks.InnerMoves

end
