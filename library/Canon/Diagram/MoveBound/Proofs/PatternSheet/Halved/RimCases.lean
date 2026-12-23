/-
The kinds of edges crossed by the standard rim of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.PatternSheet.Halved.Pos

/-!
# The edges crossed by the standard rim, sorted

An edge crossed by the standard rim is the edge of a point of the rim, or its lesser end has one
vertex as first member and its greater end has two rows.  In the second case there are two
triangles at it in the boundary of that slab, both with this vertex as least first member, so no
path of the sheet ends on it.

## Main results

* `LowDimensionalTopology.GridJoin.rimEdge_cases`: the two kinds.
* `LowDimensionalTopology.GridJoin.exists_cap_of_page`: those in a page are caps.
* `LowDimensionalTopology.GridJoin.exists_two_in_slab`: two triangles at an edge of the second kind.

This file contains auxiliary lemmas only.
-/

open Canon Finset LowDimensionalTopology.Matching

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Rim n}
  {x y : Finset (Vertex n) × Finset (Vertex n)}

/-- A first member inside a face off the arcs, around a given arc edge, is that edge. -/
theorem fst_eq_of_card_two (hy : IsPair G y) {a : Finset (Vertex n)} (ha : a.card = 2)
    (h : a ⊆ y.1) : y.1 = a :=
  (eq_of_subset_of_card_le h (hy.card_fst_le.trans ha.ge)).symm

/-- A vertex of a longitude is below its neighbours at the right. -/
theorem lt_of_right {s : Fin n} (hcol : x.2.toLeft ⊆ {s}) {C : Finset (Fin n)}
    (hC : C.card = 1 ∨ x.2.toLeft = ∅) (hn : 3 ≤ n) (hg : IsInGaps C y.2)
    (hle : x ≤ y ∨ y ≤ x) : x < y := by
  have key : ¬ y.2 ⊆ x.2 := fun hsub => by
    have hs := (toLeft_subset_toLeft hsub).trans hcol
    rcases hg with ⟨g, -, e⟩ | ⟨c, hc, hc', e⟩
    · rw [e, insert_subset_iff, singleton_subset_iff, mem_singleton, mem_singleton] at hs
      exact add_one_ne hn g (hs.2.trans hs.1.symm)
    · rcases hC with hC | hC
      · exact sub_one_ne hn c (card_le_one.1 hC.le _ hc' _ hc)
      · have := toLeft_subset_toLeft hsub
        rw [e, hC] at this
        simp at this
  rcases hle with h | h
  · exact lt_of_le_of_ne h fun e => key (e ▸ subset_rfl)
  · exact absurd h.2 key

/-- **An edge crossed by the rim is the edge of a point of the rim, or it lies in one slab over a
vertex.** -/
theorem rimEdge_cases (hn : 3 ≤ n)
    {e : Finset (Fin (exterior G).numVertices)} (he : e ∈ rimEdges G R) :
    ∃ x y, IsPair G x ∧ IsPair G y ∧ x < y ∧ y.1 ⊆ x.2 ∧ x.1 ≠ ∅ ∧ e = vertexSet G {x, y} ∧
      ((∃ p : Fin n × ℤ, (R.lo p.1 ≤ p.2 ∧ p.2 ≤ R.hi p.1) ∧ x = rimFst R p ∧
          y = rimSnd G R p) ∨
        (x.1.card = 1 ∧ ∃ j, y.2.toRight = {j, j + 1})) := by
  obtain ⟨v, w, rfl, -, hface, -, C, hv, hg⟩ := mem_rimEdges.1 he
  obtain ⟨-, hch, hcr⟩ := mem_faces_exterior.1 hface
  have hpx := isPair_vertexPair G v
  have hpy := isPair_vertexPair G w
  have hcross : (vertexPair G w).1 ⊆ (vertexPair G v).2 := hcr w (by simp) v (by simp)
  have hle := hch.total (Set.mem_image_of_mem _ (by simp : v ∈ ({v, w} : Finset _)))
    (Set.mem_image_of_mem _ (by simp : w ∈ ({v, w} : Finset _)))
  have he' : ({v, w} : Finset _) = vertexSet G {vertexPair G v, vertexPair G w} := by
    rw [← vertexSet_image (G := G) {v, w}]
    simp
  generalize hx : vertexPair G v = x at hv hpx hcross hle he'
  generalize hy : vertexPair G w = y at hg hpy hcross hle he'
  -- two rows give the slab
  have slab : ∀ j : Fin n, slabFace j ⊆ y.2 → ∃ i, y.2.toRight = {i, i + 1} := fun j hj => by
    obtain ⟨t, i, -, hR'⟩ := exists_subset_of_mem_joinFaces hpy.2.1
    refine ⟨i, eq_of_subset_of_card_le hR' (le_trans card_le_two ?_)⟩
    rw [← card_pair (add_one_ne hn j).symm]
    exact card_le_card fun r hr => mem_toRight.2 (hj (by simpa [slabFace] using hr))
  -- the cases of the second kind, and those at the ends of a column
  have one : ∀ (a : Vertex n) (u : Finset (Vertex n)) (j : Fin n), x = ({a}, u) →
      slabFace j ⊆ u → x < y → ∃ i, y.2.toRight = {i, i + 1} ∧ x.1.card = 1 := fun a u j e hj h =>
    by
      obtain ⟨i, hi⟩ := slab j (hj.trans ((congrArg Prod.snd e).ge.trans h.le.2))
      exact ⟨i, hi, by simp [e]⟩
  have anchor : ∀ (s : Fin n) (l : ℤ), x = rimFst R (s, l) → x.1.card = 2 →
      y.2.toLeft = {sideGap G R s, sideGap G R s + 1} → x < y →
      (∃ j, x.2 = insert (.inl s) (slabFace j)) → y = rimSnd G R (s, l) := by
    rintro s l e hc hl h ⟨j, hj⟩
    refine Prod.ext ((fst_eq_of_card_two hpy hc h.le.1).trans
      (congrArg Prod.fst e : x.1 = (rimFst R (s, l)).1)) ?_
    show y.2 = gapFace (sideGap G R s) ∪ (rimFst R (s, l)).2
    rw [← e, hj]
    refine (eq_of_subset_of_card_le (union_subset (fun a ha => ?_) (hj ▸ h.le.2)) ?_).symm
    · rcases mem_gapFace.1 ha with rfl | rfl <;> exact mem_toLeft.1 (by rw [hl]; simp)
    · refine (card_le_four_of_mem_joinFaces hpy.2.1).trans ?_
      refine le_trans ?_ (card_le_card (union_subset_union_right (subset_insert _ _)))
      rw [card_union_of_disjoint (disjoint_left.2 fun a h₁ h₂ => by
        rcases mem_gapFace.1 h₁ with rfl | rfl <;> simp at h₂)]
      simp [gapFace, slabFace, (add_one_ne hn _).symm]
  have sub_insert : ∀ (s : Fin n) (j : Fin n),
      (insert (.inl s : Vertex n) (slabFace j)).toLeft ⊆ {s} := fun s j c hc => by
    simpa using hc
  have gaps : ∀ s : Fin n, IsInGaps {sideGap G R s} y.2 →
      y.2.toLeft = {sideGap G R s, sideGap G R s + 1} := by
    rintro s (⟨g, hg, e⟩ | ⟨c, hc, hc', -⟩)
    · rwa [mem_singleton.1 hg] at e
    · rw [mem_singleton] at hc hc'
      exact absurd (hc'.trans hc.symm) (sub_one_ne hn c)
  cases hv with
  | page s l h₁ h₂ =>
    have hlt := lt_of_right (s := s) (by intro c hc; simpa using hc) (.inl (card_singleton _)) hn
      hg hle
    refine ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', ?_⟩
    have hr : (.inr (rowOfLevel l) : Vertex n) ∈ y.2 := hlt.le.2 (by simp)
    by_cases hrow : y.2.toRight ⊆ {(rowOfLevel l : Fin n)}
    · refine .inl ⟨(s, l), ⟨h₁.le, h₂.le⟩, ?_, ?_⟩
      · simp [rimFst, h₁.ne', h₂.ne, rowOfLevel_eq]
      · have hnot : ({.inl s, .inr (rowOfLevel l)} : Finset (Vertex n)) ∉ arcFaces G := hpx.2.2.1
        refine Prod.ext ?_ ?_
        · simp only [rimSnd, rimFst, if_neg h₁.ne', if_neg h₂.ne]
          refine (eq_of_subset_of_card_le hlt.le.1 ?_).symm
          by_contra hc
          have h2 : y.1 = {.inl s, .inr (rowOfLevel l)} := eq_of_subset_of_card_le hcross <| by
            rw [card_pair (by simp)]
            simp at hc
            omega
          exact hnot (h2 ▸ hpy.1.resolve_left (by simp [h2]))
        · simp only [rimSnd, rimFst, if_neg h₁.ne', if_neg h₂.ne, ← rowOfLevel_eq]
          ext a
          cases a with
          | inl c =>
            have hs := mem_gapFace_sideGap G R s
            rw [← mem_toLeft, gaps s hg]
            simp only [mem_gapFace, Sum.inl.injEq] at hs
            simp
            rintro rfl
            exact hs
          | inr c =>
            simp only [mem_union, mem_gapFace, reduceCtorEq, or_self, false_or, mem_insert,
              mem_singleton, Sum.inr.injEq]
            exact ⟨fun hc => by simpa using hrow (mem_toRight.2 hc), fun hc => hc ▸ hr⟩
    · obtain ⟨t, i, -, hR'⟩ := exists_subset_of_mem_joinFaces hpy.2.1
      refine .inr ⟨card_singleton _, i, eq_of_subset_of_card_le hR' (le_trans card_le_two ?_)⟩
      by_contra hc
      exact hrow fun b hb =>
        mem_singleton.2 (card_le_one.1 (by omega) b hb _ (mem_toRight.2 hr))
  | slab s l h₁ h₂ =>
    have hlt := lt_of_right (sub_insert _ _) (.inl (card_singleton _)) hn hg hle
    obtain ⟨i, hi, hc⟩ := one _ _ _ rfl (subset_insert _ _) hlt
    exact ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', .inr ⟨hc, i, hi⟩⟩
  | startArc s =>
    have hlt := lt_of_right (sub_insert _ _) (.inl (card_singleton _)) hn hg hle
    refine ⟨_, y, hpx, hpy, hlt, hcross, by simp, he',
      .inl ⟨(s, R.lo s), ⟨le_rfl, (R.lo_lt_hi s).le⟩, ?_, ?_⟩⟩
    · simp [rimFst, rowOfLevel_eq]
    · exact anchor s _ (by simp [rimFst, rowOfLevel_eq]) (card_pair (by simp)) (gaps s hg) hlt
        ⟨_, rfl⟩
  | startRow s =>
    have hlt := lt_of_right (sub_insert _ _) (.inl (card_singleton _)) hn hg hle
    obtain ⟨i, hi, hc⟩ := one _ _ _ rfl (subset_insert _ _) hlt
    exact ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', .inr ⟨hc, i, hi⟩⟩
  | stopArc s =>
    have hlt := lt_of_right (sub_insert _ _) (.inl (card_singleton _)) hn hg hle
    refine ⟨_, y, hpx, hpy, hlt, hcross, by simp, he',
      .inl ⟨(s, R.hi s), ⟨(R.lo_lt_hi s).le, le_rfl⟩, ?_, ?_⟩⟩
    · simp [rimFst, (R.lo_lt_hi s).ne', rowOfLevel_eq]
    · exact anchor s _ (by simp [rimFst, (R.lo_lt_hi s).ne', rowOfLevel_eq])
        (card_pair (by simp)) (gaps s hg) hlt ⟨_, rfl⟩
  | stopRow s =>
    have hlt := lt_of_right (sub_insert _ _) (.inl (card_singleton _)) hn hg hle
    obtain ⟨i, hi, hc⟩ := one _ _ _ rfl (subset_insert _ _) hlt
    exact ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', .inr ⟨hc, i, hi⟩⟩
  | startMiddle s hs =>
    have hcol : ∀ j : Fin n, (slabFace j).toLeft = (∅ : Finset (Fin n)) := fun j => by ext c; simp
    have hlt := lt_of_right (s := s) (hcol _ ▸ empty_subset _) (.inr (hcol _)) hn hg hle
    obtain ⟨i, hi, hc⟩ := one _ _ _ rfl subset_rfl hlt
    exact ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', .inr ⟨hc, i, hi⟩⟩
  | stopMiddle s hs =>
    have hcol : ∀ j : Fin n, (slabFace j).toLeft = (∅ : Finset (Fin n)) := fun j => by ext c; simp
    have hlt := lt_of_right (s := s) (hcol _ ▸ empty_subset _) (.inr (hcol _)) hn hg hle
    obtain ⟨i, hi, hc⟩ := one _ _ _ rfl subset_rfl hlt
    exact ⟨_, y, hpx, hpy, hlt, hcross, by simp, he', .inr ⟨hc, i, hi⟩⟩

/-- The rows of the edge of a point of the rim are those of one level only at a cap. -/
theorem eq_of_rows_rimSnd (hn : 3 ≤ n) {p : Fin n × ℤ} {r : Fin n}
    (h : (rimSnd G R p).2.toRight ⊆ {r}) :
    p.2 ≠ R.lo p.1 ∧ p.2 ≠ R.hi p.1 ∧ rowOf (p.2 : ZMod n) = r := by
  have two : ∀ j : Fin n, slabFace j ⊆ (rimSnd G R p).2 → False := fun j hj => by
    have h₁ := h (mem_toRight.2 (hj (mem_slabFace.2 (.inl rfl))))
    have h₂ := h (mem_toRight.2 (hj (mem_slabFace.2 (.inr rfl))))
    rw [mem_singleton] at h₁ h₂
    exact add_one_ne hn j (h₂.trans h₁.symm)
  unfold rimSnd rimFst at two h
  split_ifs at two h with e₁ e₂
  · exact absurd ((subset_insert _ _).trans subset_union_right) (two _)
  · exact absurd ((subset_insert _ _).trans subset_union_right) (two _)
  · exact ⟨e₁, e₂, mem_singleton.1 (h (mem_toRight.2 (by simp)))⟩

/-- **An edge of a page crossed by the rim is a cap at that level.** -/
theorem exists_cap_of_page (hn : 3 ≤ n) {k : ZMod n}
    {e : Finset (Fin (exterior G).numVertices)} (he : e ∈ rimEdges G R)
    (hk : ∀ v ∈ e, (vertexPair G v).2.toRight ⊆ {rowOf k}) :
    ∃ s l, R.lo s < l ∧ l < R.hi s ∧ (l : ZMod n) = k ∧
      e = vertexSet G {rimFst R (s, l), rimSnd G R (s, l)} := by
  obtain ⟨x, y, hx, hy, -, -, -, rfl, hp⟩ := rimEdge_cases hn he
  obtain ⟨w, hw⟩ := exists_vertexPair_eq hy
  have hyk : y.2.toRight ⊆ {rowOf k} := hw ▸ hk w (by simp [hw])
  rcases hp with ⟨⟨s, l⟩, ⟨h₁, h₂⟩, rfl, rfl⟩ | ⟨-, j, hj⟩
  · obtain ⟨e₁, e₂, e₃⟩ := eq_of_rows_rimSnd hn hyk
    exact ⟨s, l, lt_of_le_of_ne h₁ (Ne.symm e₁), lt_of_le_of_ne h₂ e₂, rowOf_injective e₃, rfl⟩
  · rw [hj, insert_subset_iff, singleton_subset_iff, mem_singleton, mem_singleton] at hyk
    exact absurd (hyk.2.trans hyk.1.symm) (add_one_ne hn j)

/-- **Two triangles at an edge over a vertex in a slab**, both with that vertex least. -/
theorem exists_two_in_slab (hn : 3 ≤ n) (hx : IsPair G x) (hy : IsPair G y) (hlt : x < y)
    (hcr : y.1 ⊆ x.2) (hc : x.1.card = 1) {j : Fin n} (hj : y.2.toRight = {j, j + 1}) :
    ∃ z₁ z₂, z₁ ≠ z₂ ∧ ∀ z ∈ ({z₁, z₂} : Finset _), z ≠ x ∧ z ≠ y ∧
      IsThird G j x y z ∧ x.1 ⊆ z.1 := by
  have hxj : x.2.toRight ⊆ {j, j + 1} := (toRight_subset_toRight hlt.le.2).trans hj.le
  have hne : x.1 ≠ ∅ := fun e => by simp [e] at hc
  have b₂ := hy.card_fst_le
  have b₃ := hx.card_snd
  have b₄ := hy.card_snd
  have c := hx.three_le_of_card_fst hy hcr
  have hd := pairDims_lt hlt
  have hm₁ := card_le_card hlt.le.1
  have hm₂ := card_le_card hlt.le.2
  -- the three positions of a third pair
  have between : ∀ z, IsPair G z → x < z → z < y → z ≠ x ∧ z ≠ y ∧ IsThird G j x y z ∧
      x.1 ⊆ z.1 := fun z hz h₁ h₂ => ⟨h₁.ne', h₂.ne,
    .inr (.inl ⟨hx, hz, hy, h₁, h₂, hcr, .inr ⟨hne, hj.le⟩⟩), h₁.le.1⟩
  have above : ∀ z, IsPair G z → y < z → z.1 ⊆ x.2 → z.2.toRight ⊆ {j, j + 1} →
      z ≠ x ∧ z ≠ y ∧ IsThird G j x y z ∧ x.1 ⊆ z.1 := fun z hz h₁ h₂ h₃ =>
    ⟨(hlt.trans h₁).ne', h₁.ne', .inr (.inr ⟨hx, hy, hz, hlt, h₁, h₂, .inr ⟨hne, h₃⟩⟩),
      (hlt.trans h₁).le.1⟩
  have below : ∀ z, IsPair G z → z < x → z.1 = x.1 → y.1 ⊆ z.2 → z ≠ x ∧ z ≠ y ∧
      IsThird G j x y z ∧ x.1 ⊆ z.1 := fun z hz h₁ h₂ h₃ =>
    ⟨h₁.ne, (h₁.trans hlt).ne, .inl ⟨hz, hx, hy, h₁, hlt, h₃, .inr ⟨h₂ ▸ hne, hj.le⟩⟩, h₂.ge⟩
  have pairOf : ∀ (a u : Finset (Vertex n)), a ∈ arcFaces G → a ⊆ u → 3 ≤ u.card →
      u ⊆ y.2 → IsPair G (a, u) := fun a u ha hau hu hsub => by
    obtain ⟨-, t, i, hti⟩ := mem_joinFaces.1 hy.2.1
    exact ⟨.inr ha, mem_joinFaces.2 ⟨card_pos.1 (show 0 < u.card by omega), t, i, hsub.trans hti⟩,
      fun h => absurd (card_le_two_of_mem_arcFaces (σ := u) h) (by omega), hau⟩
  have hxa : x.1 ∈ arcFaces G := hx.1.resolve_left hne
  have hya : y.1 ∈ arcFaces G := hy.1.resolve_left fun e => hne (subset_empty.1 (e ▸ hlt.le.1))
  obtain ⟨v, hv⟩ := card_eq_one.1 hc
  by_cases hy3 : y.2.card = 3
  · -- one above for each neighbouring column
    obtain ⟨t, i, hti⟩ := exists_subset_of_mem_joinFaces hy.2.1
    have hsum := card_toLeft_add_card_toRight (u := y.2)
    rw [hj, card_pair (add_one_ne hn j).symm] at hsum
    obtain ⟨d, hd'⟩ := card_eq_one.1 (show y.2.toLeft.card = 1 by omega)
    have mk : ∀ d' : Fin n, (d' = d + 1 ∨ d' = d - 1) → IsPair G (y.1, insert (.inl d') y.2) ∧
        y < (y.1, insert (.inl d') y.2) := fun d' hd'' => by
      have hne' : d' ≠ d := by
        rcases hd'' with rfl | rfl
        exacts [add_one_ne hn d, sub_one_ne hn d]
      have hnot : (.inl d' : Vertex n) ∉ y.2 := fun h => hne' (by simpa [hd'] using mem_toLeft.2 h)
      refine ⟨⟨.inr hya, mem_joinFaces.2 ⟨insert_nonempty _ _,
        (if d' = d + 1 then d else d - 1), j, insert_subset ?_ ?_⟩,
        fun h => ?_, hy.2.2.2.trans (subset_insert _ _)⟩, ?_⟩
      · refine mem_union_left _ ?_
        split_ifs with e
        · simp [e]
        · simp [hd''.resolve_left e]
      · intro a ha
        cases a with
        | inl a =>
          obtain rfl : a = d := by simpa [hd'] using mem_toLeft.2 ha
          refine mem_union_left _ ?_
          split_ifs <;> simp
        | inr a =>
          have := mem_toRight.2 ha
          rw [hj] at this
          exact mem_union_right _ (by simpa using this)
      · have := card_le_two_of_mem_arcFaces h
        rw [card_insert_of_notMem hnot] at this
        omega
      · exact lt_of_le_of_ne ⟨subset_rfl, subset_insert _ _⟩ fun e => hnot <| by
          rw [show y.2 = insert (.inl d') y.2 from congrArg Prod.snd e]
          exact mem_insert_self _ _
    refine ⟨(y.1, insert (.inl (d + 1)) y.2), (y.1, insert (.inl (d - 1)) y.2), fun e => ?_,
      fun z hz => ?_⟩
    · have e' : insert (Sum.inl (d + 1) : Vertex n) y.2 = insert (Sum.inl (d - 1)) y.2 :=
        (Prod.ext_iff.1 e).2
      have h' : (Sum.inl (d + 1) : Vertex n) ∈ insert (Sum.inl (d - 1)) y.2 :=
        e' ▸ mem_insert_self _ _
      rcases mem_insert.1 h' with h | h
      · exact add_one_add_one_ne hn (d - 1) (by rw [sub_add_cancel]; exact Sum.inl.inj h)
      · exact add_one_ne hn d (by simpa [hd'] using mem_toLeft.2 h)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact above _ (mk _ (.inl rfl)).1 (mk _ (.inl rfl)).2 hcr (by simp [hj])
      · exact above _ (mk _ (.inr rfl)).1 (mk _ (.inr rfl)).2 hcr (by simp [hj])
  have hy4 : y.2.card = 4 := by
    by_contra
    have : x.2 = y.2 := eq_of_subset_of_card_le hlt.le.2 (by omega)
    have h2 : x.1.card = 2 := by
      by_contra
      omega
    omega
  rcases (show x.2.card = 2 ∧ y.1.card = 1 ∨ x.2.card = 3 ∧ y.1.card = 2 ∨
      x.2.card = 3 ∧ y.1.card = 1 ∨ x.2.card = 4 ∧ y.1.card = 2 by omega) with h | h | h | h
  · -- two middles
    have h2 : (y.2 \ x.2).card = 2 := by rw [card_sdiff_of_subset hlt.le.2]; omega
    obtain ⟨e₁, e₂, hne', he⟩ := card_eq_two.1 h2
    have mk : ∀ e ∈ y.2 \ x.2, (x.1, insert e x.2) ≠ x ∧ (x.1, insert e x.2) ≠ y ∧
        IsThird G j x y (x.1, insert e x.2) ∧ x.1 ⊆ (x.1, insert e x.2).1 := fun e he => by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.1 he
      have hc3 : (insert e x.2).card = 3 := by rw [card_insert_of_notMem h₂]; omega
      refine between _ (pairOf _ _ hxa (hx.2.2.2.trans (subset_insert _ _)) hc3.ge
        (insert_subset h₁ hlt.le.2)) (lt_of_le_of_ne ⟨subset_rfl, subset_insert _ _⟩ fun e' => ?_)
        (lt_of_le_of_ne ⟨hlt.le.1, insert_subset h₁ hlt.le.2⟩ fun e' => ?_)
      · exact h₂ ((congrArg Prod.snd e' : x.2 = insert e x.2) ▸ mem_insert_self _ _)
      · have := congrArg (fun q => Finset.card (Prod.snd q)) e'
        simp only [hc3] at this
        omega
    refine ⟨(x.1, insert e₁ x.2), (x.1, insert e₂ x.2), fun e => ?_, fun z hz => ?_⟩
    · have e' : insert e₁ x.2 = insert e₂ x.2 := (Prod.ext_iff.1 e).2
      have h' : e₁ ∈ insert e₂ x.2 := e' ▸ mem_insert_self _ _
      have : e₁ ∈ y.2 \ x.2 := he ▸ by simp
      exact hne' ((mem_insert.1 h').resolve_right (mem_sdiff.1 this).2)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mk _ (he ▸ by simp)
  · -- the two corners of the square
    have hlt₁ : x.1 ≠ y.1 := fun e => by rw [e] at hc; omega
    have hlt₂ : x.2 ≠ y.2 := fun e => by rw [e] at h; omega
    refine ⟨(x.1, y.2), (y.1, x.2), fun e => hlt₁ (Prod.ext_iff.1 e).1, fun z hz => ?_⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact between _ (pairOf _ _ hxa (hx.2.2.2.trans hlt.le.2) (by omega) subset_rfl)
        (lt_of_le_of_ne ⟨subset_rfl, hlt.le.2⟩ fun e => hlt₂ (Prod.ext_iff.1 e).2)
        (lt_of_le_of_ne ⟨hlt.le.1, subset_rfl⟩ fun e => hlt₁ (Prod.ext_iff.1 e).1)
    · exact between _ (pairOf _ _ hya hcr (by omega) hlt.le.2)
        (lt_of_le_of_ne ⟨hlt.le.1, subset_rfl⟩ fun e => hlt₁ (Prod.ext_iff.1 e).1)
        (lt_of_le_of_ne ⟨subset_rfl, hlt.le.2⟩ fun e => hlt₂ (Prod.ext_iff.1 e).2)
  · -- one for each other vertex of the lesser face
    have hyx : y.1 = x.1 := (eq_of_subset_of_card_le hlt.le.1 (by omega)).symm
    have hvx : v ∈ x.2 := hx.2.2.2 (hv ▸ mem_singleton_self v)
    have h2 : (x.2.erase v).card = 2 := by rw [card_erase_of_mem hvx]; omega
    obtain ⟨e₁, e₂, hne', he⟩ := card_eq_two.1 h2
    let zOf : Vertex n → Finset (Vertex n) × Finset (Vertex n) := fun w =>
      if ({v, w} : Finset (Vertex n)) ∈ arcFaces G then ({v, w}, y.2) else (x.1, {v, w})
    have mk : ∀ w ∈ x.2.erase v, zOf w ≠ x ∧ zOf w ≠ y ∧ IsThird G j x y (zOf w) ∧
        x.1 ⊆ (zOf w).1 := fun w hw => by
      obtain ⟨hwv, hwx⟩ := mem_erase.1 hw
      have hsub : ({v, w} : Finset (Vertex n)) ⊆ x.2 :=
        insert_subset hvx (singleton_subset_iff.2 hwx)
      simp only [zOf]
      split_ifs with ha
      · refine above _ (pairOf _ _ ha (hsub.trans hlt.le.2) (by omega) subset_rfl)
          (lt_of_le_of_ne ⟨?_, subset_rfl⟩ fun e => ?_) hsub hj.le
        · rw [hyx, hv]
          simp
        · have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [card_pair hwv.symm] at this
          omega
      · refine below _ ⟨hx.1, ?_, ha, hv ▸ singleton_subset_iff.2 (mem_insert_self _ _)⟩
          (lt_of_le_of_ne ⟨subset_rfl, hsub⟩ fun e => ?_) rfl ?_
        · obtain ⟨-, t, i, hti⟩ := mem_joinFaces.1 hx.2.1
          exact mem_joinFaces.2 ⟨insert_nonempty _ _, t, i, hsub.trans hti⟩
        · have := congrArg (fun q => Finset.card (Prod.snd q)) e
          simp only [card_pair hwv.symm] at this
          omega
        · rw [hyx, hv]
          simp
    refine ⟨zOf e₁, zOf e₂, fun e => ?_, fun z hz => ?_⟩
    · have h₁ : e₁ ∈ x.2.erase v := he ▸ by simp
      have h₂ : e₂ ∈ x.2.erase v := he ▸ by simp
      have key : ({v, e₁} : Finset (Vertex n)) = {v, e₂} := by
        simp only [zOf] at e
        split_ifs at e with a₁ a₂ a₂
        · exact congrArg Prod.fst e
        · have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [card_pair (mem_erase.1 h₁).1.symm] at this
          omega
        · have := congrArg (fun q => Finset.card (Prod.fst q)) e
          simp only [card_pair (mem_erase.1 h₂).1.symm] at this
          omega
        · exact congrArg Prod.snd e
      have := key ▸ mem_insert_of_mem (b := v) (mem_singleton_self e₁)
      simp only [mem_insert, mem_singleton] at this
      exact hne' (this.resolve_left (mem_erase.1 h₁).1)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mk _ (he ▸ by simp)
  · -- one for each vertex of the greatest face off the arc
    have hxy : x.2 = y.2 := eq_of_subset_of_card_le hlt.le.2 (by omega)
    have h2 : (x.2 \ y.1).card = 2 := by rw [card_sdiff_of_subset hcr]; omega
    obtain ⟨e₁, e₂, hne', he⟩ := card_eq_two.1 h2
    have mk : ∀ w ∈ x.2 \ y.1, (x.1, insert w y.1) ≠ x ∧ (x.1, insert w y.1) ≠ y ∧
        IsThird G j x y (x.1, insert w y.1) ∧ x.1 ⊆ (x.1, insert w y.1).1 := fun w hw => by
      obtain ⟨h₁, h₂⟩ := mem_sdiff.1 hw
      have hc3 : (insert w y.1).card = 3 := by rw [card_insert_of_notMem h₂]; omega
      refine below _ (pairOf _ _ hxa (hlt.le.1.trans (subset_insert _ _)) hc3.ge
        (insert_subset (hxy ▸ h₁) hy.2.2.2))
        (lt_of_le_of_ne ⟨subset_rfl, insert_subset h₁ hcr⟩ fun e => ?_) rfl (subset_insert _ _)
      have := congrArg (fun q => Finset.card (Prod.snd q)) e
      simp only [hc3] at this
      omega
    refine ⟨(x.1, insert e₁ y.1), (x.1, insert e₂ y.1), fun e => ?_, fun z hz => ?_⟩
    · have e' : insert e₁ y.1 = insert e₂ y.1 := (Prod.ext_iff.1 e).2
      have h' : e₁ ∈ insert e₂ y.1 := e' ▸ mem_insert_self _ _
      have : e₁ ∈ x.2 \ y.1 := he ▸ by simp
      exact hne' ((mem_insert.1 h').resolve_right (mem_sdiff.1 this).2)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mk _ (he ▸ by simp)

end LowDimensionalTopology.GridJoin
