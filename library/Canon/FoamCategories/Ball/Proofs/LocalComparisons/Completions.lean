/-
Carriers of diagrams serve their completions.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.CutLifts
import Canon.Lemmas.FloerLinks.SmallMove.InsideMove
import Canon.Lemmas.FloerLinks.SmallMove.Pieces

/-!
# Carriers in other surroundings

A bijection of the plane that fixes what is off the interior of a disc and carries one diagram to
another, numbers of crossings kept, carries every completion of the tangle of the first to the
completion of that of the second with the same outside.

## Main results

* `FloerLinks.InnerMoves.completion_piece_cases`: a piece of a completion is one of the tangle or
  stands off the interior.
* `FloerLinks.InnerMoves.exists_isCarrying_completion`: the completions are carried.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SmallMove

variable {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- A piece of a completion that may occur is such a piece of the tangle, with ends in the disc,
or has no point in the interior. -/
theorem completion_piece_cases (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U m)
    (hE : FitsDisc E U m') (hs : SameInside D E U m m') (x : E.Piece)
    (hx : ∀ e, x = .inl e → E.IsPlain e) :
    (∃ x₀ : D.Piece, (∀ e, x₀ = .inl e → D.IsPlain e) ∧ D.pieceTail x₀ = E.pieceTail x ∧
      D.pieceHead x₀ = E.pieceHead x ∧ E.pieceTail x ∈ U ∧ E.pieceHead x ∈ U) ∨
    ∀ v ∈ segment ℝ (E.pieceTail x) (E.pieceHead x), v ∉ interior U := by
  rcases x with e | ⟨c, k⟩
  · by_cases he : InDisc E U e
    · obtain ⟨e₀, he₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) he
      refine .inl ⟨.inl e₀, fun e' h' => ?_, ht.symm, hh.symm, he.1, he.2⟩
      cases h'
      exact isPlain_of_sameInside hU hint (sameInside_symm hs) hD he₀ ht (hx e rfl)
    · exact .inr fun v hv => notMem_interior_of_not_inDisc hE he hv
  · rcases le_or_gt m' (c : ℕ) with hc | hc
    · obtain ⟨c₀, -, -, a, b, p, q⟩ := exists_crossing_of_sameInside (sameInside_symm hs) hc
      obtain ⟨hnode, -⟩ := node_congr a b p q
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hE.2.2.2 c hc
      have hsub : convexHull ℝ (corners E c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
      refine .inl ⟨.inr (c₀, k), (fun _ h => nomatch h), ?_, ?_,
        hsub (E.node_mem_hull c _), hsub (E.node_mem_hull c _)⟩
      · exact (congrFun hnode _).symm
      · exact (congrFun hnode _).symm
    · exact .inr fun v hv hvU => eq_empty_iff_forall_notMem.1 (hE.2.2.1 c hc) v
        ⟨(convex_convexHull ℝ _).segment_subset (E.node_mem_hull c _) (E.node_mem_hull c _) hv,
          hvU⟩

variable {g : ℝ × ℝ ≃ ℝ × ℝ} {ε : Fin D.numEdges ≃ Fin D'.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- **Completions are carried.** -/
theorem exists_isCarrying_completion (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    (hfix : ∀ x ∉ interior U, g x = x) (h : IsCarrying g ε σ) (hσ : ∀ c, (σ c : ℕ) = c)
    (hline : ∀ x : D.Piece, (∀ e, x = .inl e → D.IsPlain e) → ∀ s ∈ Icc (0 : ℝ) 1,
      g (lineMap (D.pieceTail x) (D.pieceHead x) s) =
        lineMap (g (D.pieceTail x)) (g (D.pieceHead x)) s) :
    ∃ (ε' : Fin E.numEdges ≃ Fin E'.numEdges) (σ' : Fin E.numCrossings ≃ Fin E'.numCrossings),
      IsCarrying g ε' σ' ∧ ∀ c, (σ' c : ℕ) = c := by
  obtain ⟨hU, -, hint, -, -, hD, hD', -, -⟩ := id hA
  obtain ⟨-, -, -, -, -, hE, hE', -, hcross⟩ := id hA'
  have hmem : ∀ v, g v ∈ U ↔ v ∈ U := mem_iff_of_fixes g.injective hfix
  have hfwd : ∀ e, ∃ e', E'.tail e' = g (E.tail e) ∧ E'.head e' = g (E.head e) := fun e => by
    by_cases he : InDisc E U e
    · obtain ⟨e₀, he₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) he
      obtain ⟨e', -, ht', hh'⟩ := exists_inDisc_of_sameInside hs' (e := ε e₀)
        ⟨(h.tail e₀).symm ▸ (hmem _).2 he₀.1, (h.head e₀).symm ▸ (hmem _).2 he₀.2⟩
      exact ⟨e', by rw [← ht', ht, h.tail], by rw [← hh', hh, h.head]⟩
    · obtain ⟨e', -, ht, hh⟩ := hA'.exists_not_inDisc he
      exact ⟨e', by rw [hfix _ (notMem_interior_of_not_inDisc hE he (left_mem_segment ℝ _ _)), ht],
        by rw [hfix _ (notMem_interior_of_not_inDisc hE he (right_mem_segment ℝ _ _)), hh]⟩
  have hback : ∀ e', ∃ e, E'.tail e' = g (E.tail e) := fun e' => by
    by_cases he : InDisc E' U e'
    · obtain ⟨e₁, he₁, ht, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hs') he
      obtain ⟨e₀, rfl⟩ := ε.surjective e₁
      obtain ⟨h₁, h₂⟩ := he₁
      rw [← h.tail, hmem] at h₁
      rw [← h.head, hmem] at h₂
      obtain ⟨e, -, ht', -⟩ := exists_inDisc_of_sameInside hs (e := e₀) ⟨h₁, h₂⟩
      exact ⟨e, by rw [← ht', h.tail, ht]⟩
    · obtain ⟨e, he', ht, -⟩ := hA'.symm.exists_not_inDisc he
      exact ⟨e, by rw [hfix _ (notMem_interior_of_not_inDisc hE he' (left_mem_segment ℝ _ _)), ht]⟩
  choose nx hnx using hfwd
  have hbij : Function.Bijective nx := ⟨fun a b hab => tail_injective E
      (g.injective ((hnx a).1.symm.trans ((congrArg E'.tail hab).trans (hnx b).1))),
    fun e' => (hback e').imp fun e he => tail_injective E' ((hnx e).1.trans he.symm)⟩
  have hn : E.numCrossings = E'.numCrossings := by
    have := hs.2.1
    have := hs'.2.1
    have := Fin.equiv_iff_eq.1 ⟨σ⟩
    omega
  have key : ∀ c : Fin E.numCrossings,
      (E'.tail (E'.overEdge (finCongr hn c)) = g (E.tail (E.overEdge c)) ∧
        E'.tail (E'.underEdge (finCongr hn c)) = g (E.tail (E.underEdge c))) ∧
      (E'.IsPositive (finCongr hn c) ↔ E.IsPositive c) ∧
      (∀ k, g (E.node c k) = E'.node (finCongr hn c) k) ∧
      g (E.ladderMid c) = E'.ladderMid (finCongr hn c) := fun c => by
    rcases le_or_gt m' (c : ℕ) with hc | hc
    · obtain ⟨c₀, hc₀, he, a, b, p, q⟩ := exists_crossing_of_sameInside (sameInside_symm hs) hc
      obtain ⟨a', b', p', q'⟩ := hs'.2.2 (σ c₀) (finCongr hn c) (by rw [hσ]; exact hc₀)
        (by rw [hσ]; exact he.symm)
      obtain ⟨hnode, hpos⟩ := node_congr a b p q
      obtain ⟨hnode', hpos'⟩ := node_congr a' b' p' q'
      refine ⟨⟨?_, ?_⟩, hpos'.symm.trans ((h.positive c₀).trans hpos.symm), fun k => ?_, ?_⟩
      · rw [← a', a, h.tail, h.over]
      · rw [← p', p, h.tail, h.under]
      · rw [hnode, ← hnode', h.node]
      · rw [show E.ladderMid c = D.ladderMid c₀ by simp only [DrawnDiagram.ladderMid, hnode],
          show E'.ladderMid (finCongr hn c) = D'.ladderMid (σ c₀) by
            simp only [DrawnDiagram.ladderMid, hnode'], h.mid]
    · obtain ⟨a, b, p, q⟩ := hcross c (finCongr hn c) rfl hc
      obtain ⟨hnode, hpos⟩ := node_congr a b p q
      have hout : ∀ v ∈ convexHull ℝ (corners E c), g v = v := fun v hv =>
        hfix v fun hvU => eq_empty_iff_forall_notMem.1 (hE.2.2.1 c hc) v ⟨hv, hvU⟩
      refine ⟨⟨?_, ?_⟩, hpos.symm, fun k => ?_, ?_⟩
      · rw [← a, hout _ (subset_convexHull ℝ _ (by simp [corners]))]
      · rw [← p, hout _ (subset_convexHull ℝ _ (by simp [corners]))]
      · rw [hout _ (E.node_mem_hull c k), hnode]
      · rw [hout _ (ladderMid_mem_hull E c)]
        simp only [DrawnDiagram.ladderMid, hnode]
  refine ⟨Equiv.ofBijective nx hbij, finCongr hn,
    ⟨fun c => tail_injective E' ((key c).1.1.trans (hnx _).1.symm),
      fun c => tail_injective E' ((key c).1.2.trans (hnx _).1.symm), fun c => (key c).2.1,
      fun e => (hnx e).1.symm, fun e => (hnx e).2.symm, fun c => (key c).2.2.1,
      fun c => (key c).2.2.2, fun r x hx => ?_⟩, fun c => rfl⟩
  have hhalf : ∀ p q : ℝ × ℝ, (1 / 2 : ℝ) • (p + q) = lineMap p q (1 / 2 : ℝ) := fun p q => by
    simp only [lineMap_apply_module]
    module
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [hhalf, hhalf]
  rcases completion_piece_cases hU.convex hint hD hE hs x
      fun e he => E.isPlain_of_present r (he ▸ hx) with ⟨x₀, hx₀, ht, hh, -, -⟩ | hout
  · rw [← ht, ← hh]
    exact hline x₀ hx₀ _ hI
  · rw [hfix _ (hout _ (left_mem_segment ℝ _ _)), hfix _ (hout _ (right_mem_segment ℝ _ _))]
    refine hfix _ (hout _ ?_)
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hI

end FloerLinks.InnerMoves

end
