/-
The band at the right of the longitude of a rim is connected.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Spine
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Connected

/-!
# The band of the standard rim

The least vertices at the right of the longitude, one for each gap there, lie below all others,
and neighbours on the longitude share them.  Along a column the gap at the right is constant and
along an arc of a row it runs from one column to its mate, so the band of boundary triangles at
the right of the longitude is connected when the rim is one of a knot.

## Main results

* `LowDimensionalTopology.GridJoin.rimEdges_connected`: the band of triangles is connected.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n}

/-- **The band is connected.** A function of edges that agrees on the edges crossed by the rim in
each boundary triangle is constant on them. -/
theorem rimEdges_connected (hR : R.IsRimOf G) (hknot : R.IsKnot)
    (f : Finset (Fin (exterior G).numVertices) → Bool)
    (hf : ∀ F ∈ (exterior G).complex.faces, F.card = 3 →
      (∀ v ∈ F, (vertexPair G v).1.Nonempty) → ∀ e ∈ rimEdges G R, e ⊆ F →
      ∀ e' ∈ rimEdges G R, e' ⊆ F → f e = f e') :
    ∀ e ∈ rimEdges G R, ∀ e' ∈ rimEdges G R, f e = f e' := by
  classical
  have : Nonempty (Fin (exterior G).numVertices) := by
    have h := IsSpine.spec hR (.startRow (0 : Fin n))
    obtain ⟨k, hk⟩ := h.2.2.2.2 _ (mem_singleton_self _)
    obtain ⟨v, -⟩ := exists_halvedPair_eq (L := arcFaces G) (.inr h.1)
      (mem_joinFaces.2 ⟨⟨_, mem_insert_self _ _⟩, _, k, hk⟩) h.2.2.1 h.2.1
    exact ⟨v⟩
  let vx : Finset (Vertex n) × Finset (Vertex n) → Fin (exterior G).numVertices :=
    Function.invFun (vertexPair G)
  -- pairs that are vertices
  let Valid : Finset (Vertex n) × Finset (Vertex n) → Prop := fun p => ∃ v, vertexPair G v = p
  have hvx : ∀ {p}, Valid p → vertexPair G (vx p) = p := fun h => Function.invFun_eq h
  have hsp : ∀ {p C}, IsSpine G R p C → Valid p := fun h => h.exists_vertex hR
  -- the least vertex at the right of a pair in a gap
  let B : Finset (Vertex n) × Finset (Vertex n) → Fin n → Finset (Vertex n) × Finset (Vertex n) :=
    fun p g => (p.1, gapFace g ∪ p.2)
  have hB : ∀ {p C}, IsSpine G R p C → ∀ g ∈ C,
      Valid (B p g) ∧ (B p g).2.toLeft = {g, g + 1} := fun h g hg => h.exists_vertex_gap hR hg
  have hedge : ∀ {v w C}, IsSpine G R (vertexPair G v) C → vertexPair G v ≤ vertexPair G w →
      (vertexPair G w).1 ⊆ (vertexPair G v).2 → IsInGaps C (vertexPair G w).2 →
      ({v, w} : Finset _) ∈ rimEdges G R ∧ v ≠ w ∧ (vertexPair G w).1.Nonempty := fun hv =>
    hv.mem_rimEdges hR
  -- two neighbours one after the other at the right of one pair
  have hfan : ∀ {v a b C}, IsSpine G R (vertexPair G v) C → vertexPair G v ≤ vertexPair G a →
      vertexPair G a ≤ vertexPair G b → (vertexPair G b).1 ⊆ (vertexPair G v).2 →
      IsInGaps C (vertexPair G a).2 → IsInGaps C (vertexPair G b).2 → f {v, a} = f {v, b} := by
    intro v a b C hv hva hab hsub hga hgb
    by_cases e : a = b
    · rw [e]
    obtain ⟨ha, nva, hna⟩ := hedge hv hva (hab.1.trans hsub) hga
    obtain ⟨hb, nvb, hnb⟩ := hedge hv (hva.trans hab) hsub hgb
    refine hf {v, a, b} (mem_faces_of_le hva hab hsub) ?_ ?_ _ ha ?_ _ hb ?_
    · rw [card_insert_of_notMem (by simp [nva, nvb]), card_pair e]
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨(mem_arcFaces.1 (hv.spec hR).1).1, hna, hnb⟩
    · simp [insert_subset_iff]
    · simp [insert_subset_iff]
  -- neighbours on the longitude share their least vertices at the right
  let val : Finset (Vertex n) × Finset (Vertex n) → Fin n → Bool :=
    fun p g => f {vx p, vx (B p g)}
  have hstep : ∀ {p p' C C'}, IsSpine G R p C → IsSpine G R p' C' → p ≤ p' → p'.1 ⊆ p.2 →
      ∀ g ∈ C, g ∈ C' → val p g = val p' g := by
    intro p p' C C' hp hp' hle hsub g hg hg'
    obtain ⟨vB, eB⟩ := hB hp g hg
    obtain ⟨vB', eB'⟩ := hB hp' g hg'
    have hv := hvx (hsp hp)
    have hv' := hvx (hsp hp')
    have hBB : B p g ≤ B p' g := ⟨hle.1, union_subset_union subset_rfl hle.2⟩
    have hgB : IsInGaps C (B p g).2 := .inl ⟨g, hg, eB⟩
    have hgB' : IsInGaps C (B p' g).2 := .inl ⟨g, hg, eB'⟩
    show f {vx p, vx (B p g)} = f {vx p', vx (B p' g)}
    rw [hfan (v := vx p) (b := vx (B p' g)) (hv.symm ▸ hp)
      (by rw [hv, hvx vB]; exact ⟨subset_rfl, subset_union_right⟩) (by rwa [hvx vB, hvx vB'])
      (by rw [hv, hvx vB']; exact hsub) (by rwa [hvx vB]) (by rwa [hvx vB'])]
    by_cases e : p = p'
    · rw [e]
    obtain ⟨h₁, n₁, hn₁⟩ := hedge (v := vx p) (w := vx (B p' g)) (hv.symm ▸ hp)
      (by rw [hv, hvx vB']; exact hle.trans ⟨subset_rfl, subset_union_right⟩)
      (by rw [hv, hvx vB']; exact hsub) (by rwa [hvx vB'])
    obtain ⟨h₂, n₂, -⟩ := hedge (v := vx p') (w := vx (B p' g)) (hv'.symm ▸ hp')
      (by rw [hv', hvx vB']; exact ⟨subset_rfl, subset_union_right⟩)
      (by rw [hv', hvx vB']; exact (hp'.spec hR).2.1)
      (by rw [hvx vB']; exact .inl ⟨g, hg', eB'⟩)
    have n₀ : vx p ≠ vx p' := fun h => e (by rw [← hv, h, hv'])
    refine hf {vx p, vx p', vx (B p' g)} (mem_faces_of_le (by rwa [hv, hv'])
      (by rw [hv', hvx vB']; exact ⟨subset_rfl, subset_union_right⟩)
      (by rw [hv, hvx vB']; exact hsub)) ?_ ?_ _ h₁ ?_ _ h₂ ?_
    · rw [card_insert_of_notMem (by simp [n₀, n₁]), card_pair n₂]
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, hv, hv']
      exact ⟨(mem_arcFaces.1 (hp.spec hR).1).1, (mem_arcFaces.1 (hp'.spec hR).1).1, hn₁⟩
    · simp [insert_subset_iff]
    · simp
  -- the value of a column
  let col : Fin n → Bool := fun s =>
    val ({.inl s}, insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) (sideGap G R s)
  have hslab : ∀ (s : Fin n) (l : ℤ), R.lo s ≤ l → l < R.hi s →
      val ({.inl s}, insert (.inl s) (slabFace (rowOfLevel l))) (sideGap G R s) = col s := by
    intro s l h₁
    induction l, h₁ using Int.leInduction with
    | base => exact fun _ => rfl
    | succ l hl ih =>
      intro h₂
      have hle : ∀ j : Fin n, rowOfLevel (l + 1) = j ∨ rowOfLevel (l + 1) = j + 1 →
          (({.inl s}, {.inl s, .inr (rowOfLevel (l + 1))}) :
            Finset (Vertex n) × Finset (Vertex n)) ≤
              ({.inl s}, insert (.inl s) (slabFace j)) := fun j hj =>
        ⟨subset_rfl, insert_subset_insert _ (singleton_subset_iff.2 (by
          rcases hj with e | e <;> rw [e]
          exacts [(rows_mem_slabFace j).1, (rows_mem_slabFace j).2]))⟩
      have hp := IsSpine.page (G := G) (R := R) s (l + 1) (by omega) h₂
      rw [← ih (by omega), ← hstep hp (.slab s l hl (by omega))
        (hle _ (.inr (rowOfLevel_add_one l))) (by simp) _ (mem_singleton_self _)
        (mem_singleton_self _)]
      exact (hstep hp (.slab s (l + 1) (by omega) h₂) (hle _ (.inl rfl)) (by simp) _
        (mem_singleton_self _) (mem_singleton_self _)).symm
  have hsingle : ∀ {p} {s : Fin n}, IsSpine G R p {sideGap G R s} →
      (∃ (l : ℤ), R.lo s ≤ l ∧ l < R.hi s ∧
        p ≤ ({.inl s}, insert (.inl s) (slabFace (rowOfLevel l))) ∧ .inl s ∈ p.2) →
      val p (sideGap G R s) = col s := by
    intro p s hp ⟨l, h₁, h₂, hle, hs⟩
    rw [hstep hp (.slab s l h₁ h₂) hle (singleton_subset_iff.2 hs) _ (mem_singleton_self _)
      (mem_singleton_self _), hslab s l h₁ h₂]
  have hlast : ∀ s, R.lo s ≤ R.hi s - 1 ∧ R.hi s - 1 < R.hi s := fun s => by
    have := R.lo_lt_hi s
    omega
  have hstartArc : ∀ s, val ({.inl s, .inr (rowOfLevel (R.lo s))},
      insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) (sideGap G R s) = col s := fun s =>
    (hstep (.slab s (R.lo s) le_rfl (R.lo_lt_hi s)) (.startArc s) ⟨by simp, subset_rfl⟩
      (insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.2 (mem_insert_of_mem (rows_mem_slabFace _).1))) _
          (mem_singleton_self _)
      (mem_singleton_self _)).symm
  have hstopMem : ∀ s, (.inr (rowOfLevel (R.hi s)) : Vertex n) ∈
      slabFace (rowOfLevel (R.hi s - 1) : Fin n) := fun s => by
    rw [show R.hi s = R.hi s - 1 + 1 by ring, rowOfLevel_add_one, add_sub_cancel_right]
    exact (rows_mem_slabFace _).2
  have hstopArc : ∀ s, val ({.inl s, .inr (rowOfLevel (R.hi s))},
      insert (.inl s) (slabFace (rowOfLevel (R.hi s - 1)))) (sideGap G R s) = col s := fun s => by
    rw [← hslab s _ (hlast s).1 (hlast s).2]
    exact (hstep (.slab s _ (hlast s).1 (hlast s).2) (.stopArc s) ⟨by simp, subset_rfl⟩
      (insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.2 (mem_insert_of_mem (hstopMem s)))) _ (mem_singleton_self _)
      (mem_singleton_self _)).symm
  have hstartRow : ∀ s, val ({.inr (rowOfLevel (R.lo s))},
      insert (.inl s) (slabFace (rowOfLevel (R.lo s)))) (sideGap G R s) = col s := fun s =>
    (hstep (.startRow s) (.startArc s) ⟨by simp, subset_rfl⟩
      (insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.2 (mem_insert_of_mem (rows_mem_slabFace _).1))) _
          (mem_singleton_self _)
      (mem_singleton_self _)).trans (hstartArc s)
  have hstopRow : ∀ s, val ({.inr (rowOfLevel (R.hi s))},
      insert (.inl s) (slabFace (rowOfLevel (R.hi s - 1)))) (sideGap G R s) = col s := fun s =>
    (hstep (.stopRow s) (.stopArc s) ⟨by simp, subset_rfl⟩
      (insert_subset (mem_insert_self _ _)
        (singleton_subset_iff.2 (mem_insert_of_mem (hstopMem s)))) _ (mem_singleton_self _)
      (mem_singleton_self _)).trans (hstopArc s)
  -- along an arc
  have hmid : ∀ {r k a b : Fin n}, IsSpine G R ({.inr r}, slabFace k) (arcGaps a b) →
      ∀ g ∈ arcGaps a b, val ({.inr r}, slabFace k) g = val ({.inr r}, slabFace k) a := by
    intro r k a b hp
    suffices h : ∀ i : ℕ, ∀ g ∈ arcGaps a b, (g - a).val = i →
        val ({.inr r}, slabFace k) g = val ({.inr r}, slabFace k) a from
      fun g hg => h _ g hg rfl
    intro i
    induction i with
    | zero => exact fun g _ e => by rw [sub_eq_zero.1 (Fin.ext (by simpa using e) : g - a = 0)]
    | succ i ih =>
      intro c hg e
      have h0 : c - a ≠ 0 := fun h => by simp [h] at e
      have he : (c - 1 - a).val = i := by
        rw [sub_right_comm, Fin.val_sub_one_of_ne_zero h0]
        omega
      have hi' : c - 1 ∈ arcGaps a b := by
        simp only [arcGaps, mem_filter, mem_univ, true_and] at hg ⊢
        omega
      rw [← ih _ hi' he]
      -- the vertex at the column between the two gaps
      have hJ : (insert (.inl c) (slabFace k) : Finset (Vertex n)) ∈ joinFaces n :=
        mem_joinFaces.2 ⟨insert_nonempty _ _, c, k, insert_subset
          (subset_union_left (inl_mem_gapFace.2 (.inl rfl))) subset_union_right⟩
      obtain ⟨w, hw⟩ := exists_halvedPair_eq (L := arcFaces G) (p := ({.inr r}, insert (.inl c)
        (slabFace k))) (.inr (singleton_mem_arcFaces G _)) hJ
        (notMem_arcFaces_of_two G (.inr (subset_insert _ _)))
        ((hp.spec hR).2.1.trans (subset_insert _ _))
      change vertexPair G w = _ at hw
      have hv₀ := hvx (hsp hp)
      have hlow : ∀ h ∈ arcGaps a b, c = h ∨ c = h + 1 →
          val ({.inr r}, slabFace k) h = f {vx ({.inr r}, slabFace k), w} := by
        intro h hh hch
        obtain ⟨vB, eB⟩ := hB hp h hh
        refine (hfan (hv₀.symm ▸ hp) ?_ ?_ ?_ ?_ ?_).symm
        · rw [hv₀, hw]
          exact ⟨subset_rfl, subset_insert _ _⟩
        · rw [hw, hvx vB]
          exact ⟨subset_rfl, insert_subset (subset_union_left (inl_mem_gapFace.2 hch))
            subset_union_right⟩
        · rw [hvx vB, hv₀]
          exact (hp.spec hR).2.1
        · rw [hw]
          refine .inr ⟨c, hg, hi', ?_⟩
          ext x
          simp [inl_notMem_slabFace]
        · rw [hvx vB]
          exact .inl ⟨h, hh, eB⟩
      rw [hlow c hg (.inl rfl), hlow _ hi' (.inr (sub_add_cancel c 1).symm)]
  -- the two ends of an arc
  have hloX : ∀ s, rowOfLevel (R.lo s) = G.X s → col s = col (R.loMate s) ∧
      col s = col (R.hiMate s) ∧ val ({.inr (rowOfLevel (R.lo s))},
        slabFace (rowOfLevel (R.lo s))) s = col s ∧ val ({.inr (rowOfLevel (R.hi s))},
        slabFace (rowOfLevel (R.hi s - 1))) s = col s := by
    intro s hs
    have hside : sideGap G R s = s := if_pos hs
    have hhi : rowOfLevel (R.hi s) = G.O s := by
      rcases rows_rim hR s with ⟨e₁, -⟩ | ⟨-, e₂⟩
      exacts [absurd (e₁.symm.trans hs) (G.O_ne_X s), e₂]
    -- the other ends start at their `O`
    have hmate : ∀ t, t ≠ s → rowOfLevel (R.lo t) = G.X s ∨ rowOfLevel (R.hi t) = G.O s →
        sideGap G R t = t - 1 := by
      intro t ht he
      refine if_neg fun e => ?_
      rcases rows_rim hR t with ⟨e₁, -⟩ | ⟨-, e₂⟩
      · exact G.O_ne_X t (e₁.symm.trans e)
      · rcases he with he | he
        · exact ht (G.X.injective (e.symm.trans he))
        · exact ht (G.O.injective (e₂.symm.trans he))
    have hrowlo : (rowOfLevel (R.lo (R.loMate s)) : Fin n) = rowOfLevel (R.lo s) :=
      rowOfLevel_eq_iff.2 (R.lo_loMate s)
    have hrowhi : (rowOfLevel (R.hi (R.hiMate s)) : Fin n) = rowOfLevel (R.hi s) :=
      rowOfLevel_eq_iff.2 (R.hi_hiMate s)
    have hrowhi' : (rowOfLevel (R.hi (R.hiMate s) - 1) : Fin n) = rowOfLevel (R.hi s - 1) := by
      rw [rowOfLevel_eq_iff]
      push_cast
      rw [R.hi_hiMate s]
    have hmate₁ := hmate _ (R.loMate_ne s) (.inl (hrowlo.trans hs))
    have hmate₂ := hmate _ (R.hiMate_ne s) (.inr (hrowhi.trans hhi))
    have p₁ := IsSpine.startMiddle (G := G) (R := R) s hs
    have p₂ := IsSpine.stopMiddle (G := G) (R := R) s hs
    have t₁ := IsSpine.startRow (G := G) (R := R) (R.loMate s)
    have t₂ := IsSpine.stopRow (G := G) (R := R) (R.hiMate s)
    have a₁ := hstep p₁ (.startRow s) ⟨subset_rfl, subset_insert _ _⟩
      (singleton_subset_iff.2 (rows_mem_slabFace _).1) s (self_mem_arcGaps (R.loMate_ne s).symm)
      (by simp [hside])
    have a₂ := hstep p₂ (.stopRow s) ⟨subset_rfl, subset_insert _ _⟩
      (singleton_subset_iff.2 (hstopMem s)) s (self_mem_arcGaps (R.hiMate_ne s).symm)
      (by simp [hside])
    have b₁ := hstep p₁ t₁ ⟨by simp [hrowlo], by rw [hrowlo]; exact subset_insert _ _⟩
      (by simpa [hrowlo] using (rows_mem_slabFace (rowOfLevel (R.lo s) : Fin n)).1) _
      (sub_one_mem_arcGaps G (R.loMate_ne s).symm) (by simp [hmate₁])
    have b₂ := hstep p₂ t₂ ⟨by simp [hrowhi], by rw [hrowhi']; exact subset_insert _ _⟩
      (by simpa [hrowhi] using hstopMem s) _
      (sub_one_mem_arcGaps G (R.hiMate_ne s).symm) (by simp [hmate₂])
    have c₁ := hstartRow s
    have c₂ := hstopRow s
    have d₁ := hstartRow (R.loMate s)
    have d₂ := hstopRow (R.hiMate s)
    rw [hside] at c₁ c₂
    rw [hmate₁] at d₁
    rw [hmate₂] at d₂
    rw [c₁] at a₁
    rw [c₂] at a₂
    rw [d₁, hmid p₁ _ (sub_one_mem_arcGaps G (R.loMate_ne s).symm), a₁] at b₁
    rw [d₂, hmid p₂ _ (sub_one_mem_arcGaps G (R.hiMate_ne s).symm), a₂] at b₂
    exact ⟨b₁, b₂, a₁, a₂⟩
  have hmates : ∀ s, col s = col (R.loMate s) ∧ col s = col (R.hiMate s) := by
    intro s
    rcases rows_rim hR s with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    swap
    · exact ⟨(hloX s h₁).1, (hloX s h₁).2.1⟩
    have key : ∀ t, t ≠ s → rowOfLevel (R.lo t) = G.O s ∨ rowOfLevel (R.hi t) = G.X s →
        rowOfLevel (R.lo t) = G.X t := by
      intro t ht he
      rcases rows_rim hR t with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
      · rcases he with he | he
        · exact absurd (G.O.injective (e₁.symm.trans he)) ht
        · exact absurd (G.X.injective (e₂.symm.trans he)) ht
      · exact e₁
    constructor
    · have := (hloX _ (key _ (R.loMate_ne s)
        (.inl ((rowOfLevel_eq_iff.2 (R.lo_loMate s)).trans h₁)))).1
      rw [R.loMate_loMate] at this
      exact this.symm
    · have := (hloX _ (key _ (R.hiMate_ne s)
        (.inr ((rowOfLevel_eq_iff.2 (R.hi_hiMate s)).trans h₂)))).2.1
      rw [R.hiMate_hiMate] at this
      exact this.symm
  have hcol : ∀ s, col s = col 0 := fun s => by
    induction hknot 0 s with
    | refl => rfl
    | @tail u v _ huv ih =>
      rw [← ih]
      rcases huv with rfl | rfl
      exacts [(hmates u).1.symm, (hmates u).2.symm]
  -- every pair of the longitude
  have hval : ∀ {p C}, IsSpine G R p C → ∀ g ∈ C, val p g = col 0 := by
    intro p C hp g hg
    cases hp with
    | page s l h₁ h₂ =>
      rw [mem_singleton.1 hg, hsingle (.page s l h₁ h₂) ⟨l, h₁.le, h₂, ⟨subset_rfl,
        insert_subset_insert _ (singleton_subset_iff.2 (rows_mem_slabFace _).1)⟩,
        mem_insert_self _ _⟩, hcol]
    | slab s l h₁ h₂ => rw [mem_singleton.1 hg, hslab s l h₁ h₂, hcol]
    | startArc s => rw [mem_singleton.1 hg, hstartArc, hcol]
    | startRow s => rw [mem_singleton.1 hg, hstartRow, hcol]
    | stopArc s => rw [mem_singleton.1 hg, hstopArc, hcol]
    | stopRow s => rw [mem_singleton.1 hg, hstopRow, hcol]
    | startMiddle s hs => rw [hmid (.startMiddle s hs) _ hg, (hloX s hs).2.2.1, hcol]
    | stopMiddle s hs => rw [hmid (.stopMiddle s hs) _ hg, (hloX s hs).2.2.2, hcol]
  -- every edge
  have hall : ∀ e ∈ rimEdges G R, f e = col 0 := by
    intro e he
    obtain ⟨v, w, rfl, -, hvw, -, C, hC, hg⟩ := mem_rimEdges.1 he
    obtain ⟨hle, -, hsub⟩ := le_or_le_of_face hvw
    have hle := hC.le_of_isInGaps hR hg hle
    have hv : vx (vertexPair G v) = v := halvedPair_injective (hvx ⟨v, rfl⟩)
    rcases hg with ⟨g, hgC, hl⟩ | ⟨c, hc, hc', hl⟩
    · obtain ⟨vB, eB⟩ := hB hC g hgC
      rw [← hval hC g hgC]
      show _ = f {vx (vertexPair G v), vx (B (vertexPair G v) g)}
      rw [hv]
      refine (hfan hC ?_ ?_ hsub ?_ (.inl ⟨g, hgC, hl⟩)).symm
      · rw [hvx vB]
        exact ⟨subset_rfl, subset_union_right⟩
      · rw [hvx vB]
        refine ⟨hle.1, union_subset (fun x hx => ?_) hle.2⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_toLeft.1 (hl ▸ hy)
      · rw [hvx vB]
        exact .inl ⟨g, hgC, eB⟩
    · obtain ⟨vB, eB⟩ := hB hC c hc
      rw [← hval hC c hc]
      show _ = f {vx (vertexPair G v), vx (B (vertexPair G v) c)}
      rw [hv]
      -- the union of the two second members, with the first member of the neighbour
      obtain ⟨k, hk⟩ : ∃ k, (vertexPair G w).2 ⊆ gapFace c ∪ slabFace k := by
        obtain ⟨-, hJ, -, -⟩ := halvedPair_spec (J := joinFaces n) (L := arcFaces G) w
        obtain ⟨-, s, k, hk⟩ := mem_joinFaces.1 hJ
        refine ⟨k, fun x hx => ?_⟩
        match x, hx with
        | .inl d, hd =>
          have : d = c := mem_singleton.1 (hl ▸ mem_toLeft.2 hd)
          exact mem_union_left _ (inl_mem_gapFace.2 (.inl this))
        | .inr r, hr =>
          refine mem_union_right _ ((mem_union.1 (hk hr)).resolve_left ?_)
          simp [gapFace]
      obtain ⟨hw₁, -, -, hw₄⟩ := halvedPair_spec (J := joinFaces n) (L := arcFaces G) w
      obtain ⟨u, hu⟩ := exists_halvedPair_eq (J := joinFaces n) (L := arcFaces G)
        (p := ((vertexPair G w).1, gapFace c ∪ (vertexPair G w).2)) hw₁
        (mem_joinFaces.2 ⟨⟨.inl c, mem_union_left _ (inl_mem_gapFace.2 (.inl rfl))⟩, c, k,
          union_subset subset_union_left hk⟩)
        (notMem_arcFaces_of_two G (.inl subset_union_left)) (hw₄.trans subset_union_right)
      change vertexPair G u = _ at hu
      have hgu : IsInGaps C (vertexPair G u).2 := by
        refine .inl ⟨c, hc, ?_⟩
        ext x
        simp only [hu, mem_toLeft, mem_union, inl_mem_gapFace, mem_insert, mem_singleton]
        refine ⟨fun hx => hx.elim id fun hx => ?_, .inl⟩
        exact .inl (mem_singleton.1 (hl ▸ mem_toLeft.2 hx))
      rw [hfan hC hle (b := u) (by rw [hu]; exact ⟨subset_rfl, subset_union_right⟩)
        (by rwa [hu]) (.inr ⟨c, hc, hc', hl⟩) hgu]
      refine (hfan hC ?_ ?_ (by rwa [hu]) ?_ hgu).symm
      · rw [hvx vB]
        exact ⟨subset_rfl, subset_union_right⟩
      · rw [hvx vB, hu]
        exact ⟨hle.1, union_subset_union subset_rfl hle.2⟩
      · rw [hvx vB]
        exact .inl ⟨c, hc, eB⟩
  exact fun e he e' he' => (hall e he).trans (hall e' he').symm

end LowDimensionalTopology.GridJoin
