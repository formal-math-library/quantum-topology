/-
The boundary of a composite before the closed boundaries are glued, and composites as series of
gluings.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleStates
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.State
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary

/-!
# The start of the Leibniz rule for closed gluing

The closed boundaries of a composite of surfaces may be glued reading each circle and its room in
the list at hand: gluing keeps the corners of the other circles and whether their components have
room.  And splitting an item of the pair with its open boundaries joined is splitting an item of
either cell, that of the first with the sign of the degree of the second.

## Main results

* `ChainFactorization.CellList.signedSum_glueTerms_eq_glueValue`
* `ChainFactorization.CellList.signedSum_splitList_joinOpen`
-/

universe u v w

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M]
  {α β γ : OpenClosedBoundary L}

/-- Gluing depends on the list it reads only through the slot of the boundary, its corners and
the room at them. -/
theorem glueClosed_congr (d : ℤ) {g₁ g₂ : List (PairItem α β γ)} (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ)) {s : ℕ}
    (h₁ : (g₁.filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (h₂ : (g₂.filterMap CellItem.closedInIndex).lookup (.inr c) = some s)
    (hC : circleCorners g₁ s = circleCorners g₂ s)
    (hR : ∀ x ∈ circleCorners g₁ s, (g₁.any fun y => y.isStable && y.word.any fun z => z.1 = x) =
      g₂.any fun y => y.isStable && y.word.any fun z => z.1 = x) :
    glueClosed d g₁ c t = glueClosed d g₂ c t := by
  unfold glueClosed
  simp only [h₁, h₂]
  split
  · rename_i s' c' first rest post e₁ e₂
    obtain rfl := Option.some.inj e₁
    simp only [← hC, List.map_congr_left hR]
  · rfl

variable {l : CellList α β} {r : CellList β γ}

/-- The corners of the circles `cs` of a pair that have no room there have none in the state
`g`. -/
def KeepsNarrow (l : CellList α β) (r : CellList β γ) (cs : List (Fin β.numClosed))
    (g : List (PairItem α β γ)) : Prop :=
  ∀ c ∈ cs, ∀ s, ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
    ∀ x ∈ circleCorners (pairList l r) s,
      ((pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = x) = false →
        ∀ y ∈ g, x ∈ y.word.map Prod.fst → y.isStable = false

/-- The joined pair has no more room than the pair. -/
theorem keepsNarrow_joinOpen (cs : List (Fin β.numClosed)) :
    KeepsNarrow l r cs (joinOpen (pairList l r)) := by
  intro c _ s _ x _ hx y hy hxy
  simp only [List.any_eq_false, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    not_and, not_exists] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
  rcases mem_joinOpen hy with ⟨hy', -⟩ | ⟨o, a, b, rfl, -⟩
  · exact Bool.eq_false_iff.2 fun h => hx y hy' h z hz rfl
  · simp [CellItem.word] at hz

/-- A list in which the next boundary may be glued. -/
theorem IsGlueState.isGlueReady (hr : r.IsNodal) {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)}
    (h : IsGlueState l r (c :: cs) g) (hcs : (c :: cs).Nodup) :
    IsGlueReady c g ∧ ∃ s,
      ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
        (g.filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
          circleCorners g s = circleCorners (pairList l r) s := by
  have hnd : ∀ n : ℕ, ((List.finRange n).map Sum.inl ++ (c :: cs).map Sum.inr :
      List (Fin n ⊕ Fin β.numClosed)).Nodup := fun n =>
    List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
      (hcs.map Sum.inr_injective) fun x hx hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, -, e⟩ := List.mem_map.1 hy
        simp at e
  obtain ⟨p, hp, hpc⟩ := List.mem_map.1 (h.closedIn_perm.mem_iff.2
    (List.mem_append_right _ (List.mem_map_of_mem (f := Sum.inr) (List.mem_cons_self (a := c)))))
  obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 hp
  obtain ⟨c', s⟩ := p
  simp only at hpc
  subst hpc
  cases y <;> simp [CellItem.closedInIndex] at hyp
  obtain ⟨rfl, rfl⟩ := hyp
  rename_i s
  have hs := lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hy)
  have hnk := h.closedIn_perm.nodup_iff.2 (hnd _)
  have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
  have hs' : (g.filterMap CellItem.closedInIndex).lookup (Sum.inr c) = some s :=
    lookup_eq_some_of_mem hnk hp
  have hC : circleCorners g s = circleCorners (pairList l r) s :=
    (isCircleList_circleCorners h.wellFormed
      (h.wellFormed.end_mem_slots hy List.mem_cons_self)).eq
        (h.circle c List.mem_cons_self s hs)
  refine ⟨⟨h.wellFormed.nodup_slots, h.wellFormed.ends_perm,
    h.annulus_perm.nodup_iff.2 (hnd _), hnk, fun s' w hs'' hw x hx hxw => ?_⟩, s, hs, hs', hC⟩
  obtain rfl := Option.some.inj (hs'.symm.trans hs'')
  rw [hC] at hx
  exact Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs hx)
    (even_of_annulus_pairList (h.annulus_mem _ _ hw) hxw)

/-- **Gluing the next boundary may read the list at hand.** -/
theorem IsGlueState.glueClosed_eq_selfGlue (hr : r.IsNodal) (d : ℤ) {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)}
    (h : IsGlueState l r (c :: cs) g) (hcs : (c :: cs).Nodup)
    (hn : KeepsNarrow l r (c :: cs) g) :
    glueClosed d (pairList l r) c (0, g) = selfGlue d c g := by
  obtain ⟨hready, s, hs, hs', hC⟩ := h.isGlueReady hr hcs
  rw [selfGlue, if_pos hready]
  refine glueClosed_congr d c _ hs hs' hC.symm fun x hx => ?_
  cases hb : (pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = x with
  | true =>
    obtain ⟨⟨y, hy, hxy⟩, hall⟩ := h.stable c List.mem_cons_self s hs x hx hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
    symm
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨y, hy, hall y hy hxy, z, hz, rfl⟩
  | false =>
    symm
    simp only [List.any_eq_false, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, not_and,
      not_exists]
    intro y hy hst z hz he
    have := hn c List.mem_cons_self s hs x hx hb y hy (he ▸ List.mem_map_of_mem hz)
    simp [this] at hst

/-- **Gluing keeps narrow corners narrow.** -/
theorem KeepsNarrow.of_mem_glueClosed (hr : r.IsNodal) {d : ℤ} {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)}
    (hn : KeepsNarrow l r (c :: cs) g) (h : IsGlueState l r (c :: cs) g) (hcs : (c :: cs).Nodup)
    {t : ℤ × List (PairItem α β γ)} (ht : t ∈ glueClosed d (pairList l r) c (0, g)) :
    KeepsNarrow l r cs t.2 := by
  obtain ⟨hready, s, hs, -, -⟩ := h.isGlueReady hr hcs
  obtain ⟨pre, x, post, rfl, hxc, hpp⟩ := exists_split_index CellItem.annulusIndex
    hready.nodup_annulus (v := Sum.inr c)
    (h.annulus_perm.mem_iff.2 (List.mem_append_right _ (by simp)))
  obtain ⟨w, rfl⟩ : ∃ w, CellItem.annulus (.inr c) w = x := by
    cases x <;> simp [CellItem.annulusIndex] at hxc
    exact ⟨_, by rw [hxc]⟩
  have hann : CellItem.annulus (.inr c) w ∈ pre ++ CellItem.annulus (.inr c) w :: post := by simp
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, w = first :: rest :=
    List.exists_cons_of_ne_nil (h.wellFormed.annulus_ne_nil _ _ hann)
  have heven : ∀ a ∈ (first :: rest).map Prod.fst, Even a :=
    fun a ha => even_of_annulus_pairList (h.annulus_mem _ _ hann) ha
  have hcirc := h.circle c List.mem_cons_self s hs
  have hnR : (itemSlots (pre ++ post)).Nodup := by
    refine List.Nodup.sublist ?_ h.wellFormed.nodup_slots
    exact (((List.Sublist.append (List.Sublist.refl pre)
      (List.sublist_cons_self _ post)).flatMap _).map _)
  have hmem := List.mem_map_of_mem (f := Prod.snd) ht
  rw [map_snd_glueClosed d hs (fun y hy => hpp y (List.mem_append_left _ hy)) hcirc.nodup
    (fun x hx hm => Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs hx)
      (heven x (List.mem_cons_of_mem _ hm))) hnR] at hmem
  obtain ⟨pieces, hp, hterm⟩ := List.mem_map.1 hmem
  obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
  have hlen : pieces.length = (circleCorners (pairList l r) s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  intro c' hc' s' hs' x hx hroom y hy hxy
  rw [← hterm, insertCircle] at hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hig : i ∈ pre ++ CellItem.annulus (.inr c) (first :: rest) :: post := by
    rcases List.mem_append.1 (List.mem_filter.1 hi).1 with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hodd : Odd x := odd_of_mem_circleCorners hs' hx
  have hxi : x ∈ i.word.map Prod.fst := by
    rw [word_modifyWord_flatMap, List.map_flatMap, List.mem_flatMap] at hxy
    obtain ⟨z, hz, hxz⟩ := hxy
    rw [expandSlot, List.map_cons, List.mem_cons] at hxz
    rcases hxz with rfl | hxz
    · unfold cornerRelabel at hodd ⊢
      split at hodd <;> rename_i hlk
      · split at hodd <;> rename_i hzs
        · exact absurd (heven _ (List.mem_cons_self)) (Nat.not_even_iff_odd.2 hodd)
        · rw [if_neg hzs]
          exact List.mem_map.2 ⟨z, hz, rfl⟩
      · exact List.mem_map.2 ⟨z, hz, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxz
      have ha' := mem_flatMap_of_mem_blockAt ha
      rw [List.flatMap, List.map_snd_zip hlen.le, hflat] at ha'
      exact absurd (heven a.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem ha')))
        (Nat.not_even_iff_odd.2 hodd)
  have hst := hn c' (List.mem_cons_of_mem _ hc') s' hs' x hx hroom i hig hxi
  -- nothing is inserted into a component without room
  have hempty : ∀ z ∈ i.word,
      blockAt ((circleCorners (pairList l r) s).zip pieces) z.1 = [] := by
    intro z hz
    unfold blockAt
    cases hl : ((circleCorners (pairList l r) s).zip pieces).lookup z.1 with
    | none => rfl
    | some B =>
      obtain ⟨A₁, A₂, hb, -⟩ := List.lookup_eq_some_iff.1 hl
      have hzB : (z.1, B) ∈ (circleCorners (pairList l r) s).zip pieces := by simp [hb]
      have hzC := (List.of_mem_zip hzB).1
      cases hb' : (pairList l r).any fun y => y.isStable && y.word.any fun v => v.1 = z.1 with
      | true =>
        have := (h.stable c List.mem_cons_self s hs z.1 hzC hb').2 i hig (List.mem_map_of_mem hz)
        simp [hst] at this
      | false =>
        refine List.forall₂_zip hfit (a := (pairList l r).any fun y => y.isStable &&
          y.word.any fun v => v.1 = z.1) ?_ hb'
        rw [List.zip_map_left]
        exact List.mem_map.2 ⟨(z.1, B), hzB, rfl⟩
  cases i with
  | disc v =>
    have hv : ∀ u : List (ℕ × Option L), (∀ z ∈ u,
        blockAt ((circleCorners (pairList l r) s).zip pieces) z.1 = []) →
        (u.flatMap (expandSlot s first ((circleCorners (pairList l r) s).zip pieces))).length =
          u.length := fun u hu => by
      induction u with
      | nil => rfl
      | cons a u ih =>
        simp [expandSlot, hu a List.mem_cons_self, ih fun z hz => hu z (List.mem_cons_of_mem _ hz)]
    simpa [CellItem.isStable, CellItem.modifyWord, hv v hempty] using hst
  | annulus c₁ v => simp [CellItem.isStable] at hst
  | _ => simp [CellItem.word] at hxi

variable (hl : l.IsNodal) (hr : r.IsNodal)
include hl hr

/-- **A composite is a series of gluings, each read in the list at hand.** -/
theorem signedSum_glueTerms_eq_glueValue (d : ℤ) (f : CellList α γ → M) :
    signedSum K f (glueTerms d l r) =
      glueValue K d (fun g => f (g.filterMap lowerItem)) (List.finRange β.numClosed)
        (joinOpen (pairList l r)) := by
  have key := signedSum_foldl_glueClosed (K := K) d (pairList l r)
    (fun g => f (g.filterMap lowerItem))
    (fun cs g => cs.Nodup ∧ IsGlueState l r cs g ∧ KeepsNarrow l r cs g)
    (fun c cs g ⟨hcs, h, hn⟩ => by
      have e := h.glueClosed_eq_selfGlue hr d hcs hn
      exact ⟨e, fun t ht => ⟨(List.nodup_cons.1 hcs).2,
        (IsGlueState.of_mem_glueClosed hr (t := (0, g)) h hcs (e ▸ ht)).1,
        hn.of_mem_glueClosed hr h hcs (e ▸ ht)⟩⟩)
    (List.finRange β.numClosed) [(0, joinOpen (pairList l r))] (by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨List.nodup_finRange _, isGlueState_joinOpen hl hr, keepsNarrow_joinOpen _⟩)
  rw [glueTerms]
  refine Eq.trans ?_ (key.trans (by simp))
  simp [signedSum, Function.comp_def]

omit hl hr in
/-- Joining keeps the degree of the second cell. -/
theorem sum_degree_joinRightItem (d : ℤ) (r : CellList β γ) :
    ((r.filterMap (joinRightItem (α := α))).map (CellItem.degree d)).sum = r.degree d := by
  rw [degree]
  induction r with
  | nil => rfl
  | cons x r ih =>
    cases x <;>
      simp [List.filterMap_cons, joinRightItem, CellItem.degree, cellDim, detCount, mapSlots,
        mapIndex] <;>
      simpa [CellItem.degree, cellDim, detCount] using ih

omit hl hr in
/-- **Splitting the joined pair is splitting either cell.** -/
theorem signedSum_splitList_joinOpen {d : ℤ} {F : List (PairItem α β γ) → M}
    (hF : IsGlueInvariant (K := K) d F) :
    signedSum K F (splitList d ((joinOpen (pairList l r)).map (mapSlots (· + 2)))) =
      signedSum K (fun r' => F (joinOpen (pairList l r'))) (r.boundaryTerms d) +
        CellItem.sign K (r.degree d) •
          signedSum K (fun l' => F (joinOpen (pairList l' r))) (l.boundaryTerms d) := by
  obtain ⟨f, g, f0, f2, fl, fr, g1, g3, gr, gl⟩ := exists_perm_shift
  let FR := fun x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen)
    (Fin γ.numOpen) => (joinRightItem (α := α) x).map (mapSlots g)
  let FL := fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen) => some ((pairLeftItem (γ := γ) (inSlot r) x).mapSlots f)
  have eR : (r.map (mapSlots (· + 2))).filterMap FR =
      (r.filterMap (joinRightItem (α := α))).map (mapSlots (· + 2)) := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x <;> simp [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map, gr]
  have eL : (l.map (mapSlots (· + 2))).filterMap FL =
      (l.map (pairLeftItem (γ := γ) (inSlot r))).map (mapSlots (· + 2)) := by
    rw [List.filterMap_map, List.map_map, ← List.filterMap_eq_map']
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | openOut o b =>
      cases h : inSlot r o <;> simp [FL, pairLeftItem, h, mapSlots, fl, fr]
    | _ => simp [FL, pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map, fl]
  have sR : splitList d ((r.map (mapSlots (· + 2))).filterMap FR) =
      (boundaryTerms d r).map (Prod.map id (List.filterMap FR)) := by
    refine splitList_filterMap d FR _ fun x _ => ?_
    have nat := splitTerms_natural (W' := Fin γ.numClosed ⊕ Fin β.numClosed)
      (CI' := Fin α.numClosed ⊕ Fin β.numClosed) (OI' := Fin α.numOpen ⊕ Fin β.numOpen)
      (OO' := Fin γ.numOpen ⊕ Fin β.numOpen) d (g := fun a => g (2 * a + 1))
      (by simpa using g1) (by simpa using g3) FR
      (fun w => by simp [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map])
      (fun a b => by simp [FR, joinRightItem, mapSlots, mapIndex])
    cases x with
    | disc w =>
      refine ⟨fun y hy => ?_, fun hn => by simp [FR, joinRightItem] at hn⟩
      obtain rfl : disc (w.map (Prod.map (fun a => g (2 * a + 1)) id)) = y := by
        simpa [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map] using hy
      exact ⟨by simp [CellItem.degree, cellDim, detCount], (nat w).1⟩
    | annulus c w =>
      refine ⟨fun y hy => ?_, fun hn => by simp [FR, joinRightItem] at hn⟩
      obtain rfl : annulus (.inl c) (w.map (Prod.map (fun a => g (2 * a + 1)) id)) = y := by
        simpa [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map] using hy
      exact ⟨by simp [CellItem.degree, cellDim, detCount],
        (nat w).2 c (.inl c) fun v => by
          simp [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map]⟩
    | openIn o a =>
      exact ⟨fun y hy => by simp [FR, joinRightItem] at hy,
        fun _ => ⟨by simp [CellItem.degree, cellDim, detCount], rfl⟩⟩
    | _ =>
      exact ⟨fun y hy => by cases Option.some.inj hy; exact ⟨rfl, rfl⟩, fun hn => nomatch hn⟩
  have sL : splitList d ((l.map (mapSlots (· + 2))).filterMap FL) =
      (boundaryTerms d l).map (Prod.map id (List.filterMap FL)) := by
    refine splitList_filterMap d FL _ fun x _ => ?_
    have nat := splitTerms_natural (W := Fin β.numClosed)
      (W' := Fin γ.numClosed ⊕ Fin β.numClosed) (CI' := Fin α.numClosed ⊕ Fin β.numClosed)
      (OI' := Fin α.numOpen ⊕ Fin β.numOpen) (OO' := Fin γ.numOpen ⊕ Fin β.numOpen) d
      (g := fun a => f (2 * a)) (by simpa using f0) (by simpa using f2) FL
      (fun w => by simp [FL, pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map])
      (fun a b => by simp [FL, pairLeftItem, mapSlots, mapIndex])
    refine ⟨fun y hy => ?_, fun hn => by simp [FL] at hn⟩
    obtain rfl : (pairLeftItem (γ := γ) (inSlot r) x).mapSlots f = y := by simpa [FL] using hy
    refine ⟨(degree_rename d _ _).trans (degree_pairLeftItem d _ x), ?_⟩
    cases x with
    | disc w =>
      simpa [pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map] using (nat w).1
    | annulus c w =>
      simpa [pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map] using
        (nat w).2 c (.inr c) fun v => by
          simp [FL, pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map]
    | openOut o b => cases h : inSlot r o <;> simp [pairLeftItem, h, mapSlots, splitTerms]
    | _ => rfl
  have deg : (((r.filterMap (joinRightItem (α := α))).map (mapSlots (· + 2))).map
      (CellItem.degree d)).sum = r.degree d := by
    rw [List.map_map, List.map_congr_left fun x _ => degree_rename d (· + 2) x]
    exact sum_degree_joinRightItem d r
  rw [joinOpen_pairList, joinOpen_pairList_nil, List.map_append, splitList_append, deg,
    signedSum_append, signedSum_map_add F (r.degree d)]
  rw [← eR, ← eL, sR, sL]
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · simp only [signedSum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have hs : inSlot t.2 = fun o => (inSlot r o).map (· + 2) := by
      funext o
      rw [← inSlot_map r (mapSlots (· + 2)) (· + 2) fun x => by cases x <;> rfl, inSlot, inSlot,
        openInIndex_splitList d _ t ht]
    simp only [Function.comp_apply, Prod.map, id_eq]
    rw [← hF.renameAll g (joinOpen (pairList l t.2)), joinOpen_pairList, joinOpen_pairList_nil,
      hs, List.map_append, List.map_filterMap, List.filterMap_map, List.map_map,
      ← List.filterMap_eq_map']
    refine congrArg (fun z => _ • F (_ ++ z)) (List.filterMap_congr fun x _ => ?_)
    cases x with
    | openOut o b =>
      cases h : inSlot r o <;> simp [FL, pairLeftItem, h, mapSlots, fl, fr, gl, gr]
    | _ => simp [FL, pairLeftItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map, fl, gl]
  · simp only [signedSum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, Prod.map, id_eq]
    rw [← hF.renameAll f (joinOpen (pairList t.2 r)), joinOpen_pairList, joinOpen_pairList_nil,
      List.map_append, List.map_filterMap, List.filterMap_map, List.map_map,
      ← List.filterMap_eq_map']
    refine congrArg (fun z => _ • F (z ++ _)) (List.filterMap_congr fun x _ => ?_)
    cases x <;> simp [FR, joinRightItem, mapSlots, mapIndex, Function.comp_def, Prod.map_map, fr,
      gr]

end ChainFactorization.CellList
