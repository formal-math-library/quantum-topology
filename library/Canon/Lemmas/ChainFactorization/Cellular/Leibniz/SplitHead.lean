/-
The node that takes the first slot of a disc along.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.SplitInserted

/-!
# The node that takes the first slot of a disc along

On a disc the node that takes the first slot along is a degeneration with a small component in
front.  Exchanging the names of the new slots and the places of the two discs brings it to the
form of the nodes that take another slot along, with the same value.

* `ChainFactorization.openSum_head`: the statement.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {s : ℕ} {first : ℕ × Option L}

/-- A renaming of the slots that fixes the mark and the inserted slots commutes with inserting. -/
theorem expandSlot_map {f : ℕ → ℕ} (hf : Function.Injective f) (hs : f s = s)
    (hfirst : f first.1 = first.1) {bl : List (ℕ × List (ℕ × Option L))}
    (hb : ∀ p ∈ bl, ∀ z ∈ p.2, f z.1 = z.1) (z : ℕ × Option L) :
    expandSlot s first (bl.map (Prod.map f id)) (f z.1, z.2) =
      (expandSlot s first bl z).map (Prod.map f id) := by
  have hl : ∀ (bl : List (ℕ × List (ℕ × Option L))) (cur : Option L),
      (cornerLabels cur (bl.map (Prod.map f id))).lookup (f z.1) =
        (cornerLabels cur bl).lookup z.1 := fun bl => by
    induction bl with
    | nil => simp [cornerLabels]
    | cons p bl ih =>
      obtain ⟨x, B⟩ := p
      intro cur
      simp only [List.map_cons, Prod.map_apply, id_eq, cornerLabels]
      by_cases h : z.1 = x
      · simp [h]
      · simp [List.lookup_cons, beq_false_of_ne h, beq_false_of_ne (hf.ne h), ih]
  have hblk : blockAt (bl.map (Prod.map f id)) (f z.1) = blockAt bl z.1 := by
    clear hl hb
    induction bl with
    | nil => simp [blockAt]
    | cons p bl ih =>
      obtain ⟨x, B⟩ := p
      simp only [blockAt, List.map_cons, Prod.map_apply, id_eq] at ih ⊢
      by_cases h : z.1 = x
      · simp [h]
      · simp [List.lookup_cons, beq_false_of_ne h, beq_false_of_ne (hf.ne h), ih]
  have hfix : (blockAt bl z.1).map (Prod.map f id) = blockAt bl z.1 := by
    refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
    obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.1 (mem_flatMap_of_mem_blockAt hv)
    exact Prod.ext (hb p hp v hvp) rfl
  simp only [expandSlot, List.map_cons, hblk, hfix]
  refine congrArg₂ List.cons ?_ rfl
  simp only [cornerRelabel, hl]
  cases (cornerLabels first.2 bl).lookup z.1 with
  | none => rfl
  | some l =>
    have hsz : f z.1 = s ↔ z.1 = s := by
      conv_lhs => rw [← hs]
      exact hf.eq_iff
    by_cases h : z.1 = s
    · simp [h, hs, hfirst]
    · simp [h, hsz]

/-- Inserting commutes with such a renaming. -/
theorem insertCircle_map {f : ℕ → ℕ} (hf : Function.Injective f) (hs : f s = s)
    (hfirst : f first.1 = first.1) {bl : List (ℕ × List (ℕ × Option L))}
    (hb : ∀ p ∈ bl, ∀ z ∈ p.2, f z.1 = z.1) (X : List (CellItem L W CI OI OO)) :
    insertCircle s first (bl.map (Prod.map f id)) (X.map (mapSlots f)) =
      (insertCircle s first bl X).map (mapSlots f) := by
  simp only [insertCircle, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have e : ∀ w : List (ℕ × Option L),
      (w.map (Prod.map f id)).flatMap (expandSlot s first (bl.map (Prod.map f id))) =
        (w.flatMap (expandSlot s first bl)).map (Prod.map f id) := fun w => by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun z _ => expandSlot_map hf hs hfirst hb z
  cases x <;> simp [CellItem.modifyWord, mapSlots, e]

/-- The entries of opened blocks are entries of the blocks. -/
theorem mem_entries_openBlocks {k n : ℕ} {a b : List (ℕ × Option L)}
    {bl : List (ℕ × List (ℕ × Option L))} (hab : a ++ b = blockAt bl k)
    {z : ℕ × Option L} (hz : z ∈ (openBlocks k n a b bl).flatMap Prod.snd) :
    z ∈ bl.flatMap Prod.snd := by
  obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz
  obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
  split at hqp
  · refine mem_flatMap_of_mem_blockAt (x := k) (hab ▸ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
    rcases hqp with rfl | rfl
    · exact List.mem_append_left _ hzq
    · exact List.mem_append_right _ hzq
  · rw [List.mem_singleton] at hqp
    exact List.mem_flatMap.2 ⟨p, hp, hqp ▸ hzq⟩

variable {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M] {d : ℤ}
  {F : List (CellItem L W CI OI OO) → M} {bl : List (ℕ × List (ℕ × Option L))}

/-- **The node that takes the first slot of a disc along.** -/
theorem openSum_head (hF : IsLocalInvariant (K := K) d F)
    (hren : ∀ (f : Equiv.Perm ℕ) (l), F (l.map (mapSlots f)) = F l)
    {pre post : List (CellItem L W CI OI OO)} {h : ℕ × Option L} {B : List (ℕ × Option L)}
    (hB : 2 ≤ B.length) (hn : (itemSlots (pre ++ .disc (h :: B) :: post)).Nodup)
    (h2 : ∀ a ∈ itemSlots (pre ++ .disc (h :: B) :: post), 2 ≤ a)
    (hn' : (itemSlots (insertCircle s first bl (pre ++ .disc (h :: B) :: post))).Nodup)
    (h2' : ∀ a ∈ itemSlots (insertCircle s first bl (pre ++ .disc (h :: B) :: post)), 2 ≤ a)
    (hends : ∀ x ∈ pre ++ post, ∀ e ∈ x.ends, 2 ≤ e)
    (hd : (bl.map Prod.fst).Nodup) (hk : ∀ x ∈ bl.map Prod.fst, 2 ≤ x) (hs : 2 ≤ s)
    (hfirst : 2 ≤ first.1) (hent : ∀ z ∈ bl.flatMap Prod.snd, 2 ≤ z.1) :
    openSum h.1 1 (openSum (lastSlot B) 0 fun bl₂ =>
        if 3 ≤ ([h, (0, lastBrane B)].flatMap (expandSlot s first bl₂)).length then
          normalValue K d F (insertCircle s first bl₂
            (splitAtEnd pre post (cutItems disc 0 1 [h] B []))) else 0) bl =
      openSum (lastSlot B) 1 (openSum h.1 0
        (classValue K d F s first [h, (1, lastBrane B)]
          (pre ++ .disc ((0, h.2) :: B) :: post ++
            [.disc [h, (1, lastBrane B)], .edge 0 1]))) bl := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ℕ, σ = Equiv.swap 0 1 := ⟨_, rfl⟩
  obtain ⟨hσ0, hσ1, hσ2⟩ : σ 0 = 1 ∧ σ 1 = 0 ∧ ∀ n, 2 ≤ n → σ n = n := by
    subst hσ
    exact ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
      fun n hn => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  have hw : (h :: B).map Prod.fst ⊆ itemSlots (pre ++ .disc (h :: B) :: post) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact mem_itemSlots.2 ⟨.disc (h :: B), by simp, List.mem_map_of_mem hz⟩
  have hwn : ((h :: B).map Prod.fst).Nodup := by
    rw [itemSlots, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append,
      List.nodup_append, List.nodup_append] at hn
    exact hn.2.1.1
  obtain ⟨B', q, rfl⟩ : ∃ B' q, B = B' ++ [q] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have hq : q.1 ≠ h.1 := fun e => by
    rw [List.map_cons, List.nodup_cons] at hwn
    exact hwn.1 (e ▸ by simp)
  have hq2 : 2 ≤ q.1 := h2 _ (hw (by simp))
  have hh2 : 2 ≤ h.1 := h2 _ (hw (by simp))
  rw [lastSlot_append_singleton]
  -- the two values agree up to the renaming of the new slots
  have hval : ∀ u v, u ++ v = blockOf bl h.1 → ∀ u' v',
      u' ++ v' = blockOf (openBlocks h.1 1 u v bl) q.1 →
      (if 3 ≤ ([h, (0, lastBrane (B' ++ [q]))].flatMap (expandSlot s first
          (openBlocks q.1 0 u' v' (openBlocks h.1 1 u v bl)))).length then
        normalValue K d F (insertCircle s first (openBlocks q.1 0 u' v' (openBlocks h.1 1 u v bl))
          (splitAtEnd pre post (cutItems disc 0 1 [h] (B' ++ [q]) []))) else 0) =
      classValue K d F s first [h, (1, lastBrane (B' ++ [q]))]
          (pre ++ .disc ((0, h.2) :: (B' ++ [q])) :: post ++
            [.disc [h, (1, lastBrane (B' ++ [q]))], .edge 0 1])
        ((openBlocks q.1 0 u' v' (openBlocks h.1 1 u v bl)).map (Prod.map σ id)) := by
    intro u v huv u' v' huv'
    set bl₂ := openBlocks q.1 0 u' v' (openBlocks h.1 1 u v bl) with hbl₂
    have hfix : ∀ p ∈ bl₂, ∀ z ∈ p.2, σ z.1 = z.1 := fun p hp z hz => hσ2 _ (hent z
      (mem_entries_openBlocks huv (mem_entries_openBlocks huv'
        (List.mem_flatMap.2 ⟨p, hp, hz⟩))))
    have hot : OpenedTwice bl bl₂ 1 0 s [h] (B' ++ [q]) [] := by
      refine ⟨hd, ⟨fun e => absurd (hk 1 e) (by omega), fun e => absurd (hk 0 e) (by omega)⟩,
        ⟨by omega, by omega⟩, one_ne_zero, by simpa using hwn,
        ⟨fun e => absurd (h2 1 (hw (by simpa using e))) (by omega),
          fun e => absurd (h2 0 (hw (by simpa using e))) (by omega)⟩, by simp,
        u, v, u', v', by simpa [lastSlot, blockAt_eq_blockOf] using huv, ?_, ?_⟩
      · rw [← List.cons_append, lastSlot_append_singleton]
        simpa [lastSlot, blockAt_eq_blockOf] using huv'
      · rw [← List.cons_append, lastSlot_append_singleton, hbl₂]
        simp [lastSlot]
    have hlab : lastBrane ((1, lastBrane [h]) :: (B' ++ [q])) = lastBrane (B' ++ [q]) := by
      simp [lastBrane, List.getLast?_cons, List.getLast?_append]
    have hD : ([h, (1, lastBrane (B' ++ [q]))].flatMap
        (expandSlot s first (bl₂.map (Prod.map σ id)))).length =
          ([h, (0, lastBrane (B' ++ [q]))].flatMap (expandSlot s first bl₂)).length := by
      have e : ([h, (1, lastBrane (B' ++ [q]))] : List (ℕ × Option L)) =
          [h, (0, lastBrane (B' ++ [q]))].map (Prod.map σ id) := by
        simp [hσ0, show Prod.map σ id h = h from Prod.ext (hσ2 _ hh2) rfl]
      rw [e, List.flatMap_map]
      simp only [List.length_flatMap, Prod.map, id_eq,
        expandSlot_map σ.injective (hσ2 s hs) (hσ2 _ hfirst) hfix, List.length_map]
    rw [classValue, hD]
    refine ite_congr rfl (fun hlen => ?_) fun _ => rfl
    have hL : (pre ++ .disc ((0, h.2) :: (B' ++ [q])) :: post ++
        [.disc [h, (1, lastBrane (B' ++ [q]))], .edge 0 1] : List (CellItem L W CI OI OO)) =
        (pre ++ .disc ((1, h.2) :: (B' ++ [q])) :: post ++
          [.disc [h, (0, lastBrane (B' ++ [q]))], .edge 1 0] :
            List (CellItem L W CI OI OO)).map (mapSlots σ) := by
      have hfixA : ∀ A : List (CellItem L W CI OI OO),
          (∀ x ∈ itemSlots A, 2 ≤ x) → (∀ x ∈ A, ∀ e ∈ x.ends, 2 ≤ e) →
            A.map (mapSlots σ) = A := by
        intro A hA hA'
        refine (List.map_congr_left fun x hx => ?_).trans (List.map_id A)
        rw [mapSlots_eq_of_eq x (g := id) (fun z hz => hσ2 _ (hA _ (mem_itemSlots.2
          ⟨x, hx, List.mem_map_of_mem hz⟩))) fun e he => hσ2 _ (hA' x hx e he)]
        cases x <;> simp [mapSlots]
      have hBfix : (B' ++ [q]).map (Prod.map σ id) = B' ++ [q] :=
        (List.map_congr_left (f := Prod.map σ id) (g := id) fun z hz => Prod.ext
          (hσ2 _ (h2 _ (hw (List.mem_cons_of_mem _ (List.mem_map_of_mem hz))))) rfl).trans
            (List.map_id _)
      simp only [List.map_append, List.map_cons, List.map_nil, mapSlots,
        hfixA pre (fun x hx => (clear_of_split hn h2 (.inl hx)).2)
          (fun x hx => hends x (List.mem_append_left _ hx)),
        hfixA post (fun x hx => (clear_of_split hn h2 (.inr hx)).2)
          (fun x hx => hends x (List.mem_append_right _ hx)),
        Prod.map_apply, id_eq, hσ0, hσ1,
        show Prod.map σ id h = h from Prod.ext (hσ2 _ hh2) rfl] at hBfix ⊢
      rw [hBfix]
    rw [hL, insertCircle_map σ.injective (hσ2 s hs) (hσ2 _ hfirst) hfix]
    have hbig : 2 ≤ (((1, lastBrane [h]) :: (B' ++ [q])).flatMap
        (expandSlot s first bl₂)).tail.length := by
      rw [List.flatMap_cons, expandSlot, List.cons_append, List.tail_cons, List.length_append,
        List.length_flatMap]
      have : (B' ++ [q]).length ≤
          ((B' ++ [q]).map fun z => (expandSlot s first bl₂ z).length).sum := by
        have := List.card_nsmul_le_sum ((B' ++ [q]).map fun z =>
          (expandSlot s first bl₂ z).length) 1 (by
            intro x hx
            obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
            simp [expandSlot])
        simpa using this
      omega
    rw [normalValue_plain hF hn h2 hn' h2' (fun _ _ => rfl) (fun _ => rfl) (by simp) hot
      (.inl (by simp)) hbig]
    obtain ⟨e₁, e₂⟩ := insertCircle_around (first := first) hn h2 (by omega) hot
      (by simp [CellItem.word])
    obtain ⟨h₁, h₀⟩ := hot.heads (first := first)
    have hmid := hot.lastBrane_mid (first := first) (List.ne_nil_of_length_pos (by omega))
    have hh : lastBrane [h] = h.2 := by simp [lastBrane]
    rw [hh] at h₁ h₀ hbig hmid hlab ⊢
    rw [hlab] at h₀
    -- the list before the renaming
    set A := insertCircle s first bl pre with hA
    set Z := insertCircle s first bl post with hZ
    set P₁ := [h].flatMap (expandSlot s first bl₂) with hP₁
    set Q₁ := (((1, h.2) :: (B' ++ [q])).flatMap (expandSlot s first bl₂)).tail with hQ₁
    set R₁ := (((0, lastBrane ((1, h.2) :: (B' ++ [q]))) :: ([] : List (ℕ × Option L))).flatMap
      (expandSlot s first bl₂)).tail with hR₁
    set S₁ := P₁ ++ (0, lastBrane Q₁) :: R₁ with hS₁
    have hX : insertCircle s first bl₂ (pre ++ .disc ((1, h.2) :: (B' ++ [q])) :: post ++
        [.disc [h, (0, lastBrane (B' ++ [q]))], .edge 1 0] : List (CellItem L W CI OI OO)) =
          A ++ .disc ((1, lastBrane P₁) :: Q₁) :: Z ++ [.disc S₁, .edge 1 0] := by
      rw [← e₁, ← e₂]
      rw [hS₁, ← hmid, hQ₁, hR₁, hlab]
      simp [insertCircle, CellItem.modifyWord, h₁, h₀, hP₁, List.flatMap_append]
    rw [hX]
    have hins : insertCircle s first bl (pre ++ .disc (h :: (B' ++ [q])) :: post) =
        A ++ .disc ((h :: (B' ++ [q])).flatMap (expandSlot s first bl)) :: Z := by
      simp [hA, hZ, insertCircle, CellItem.modifyWord]
    rw [hins] at hn' h2'
    have hperm : (S₁.map Prod.fst ++ ((1, lastBrane P₁) :: Q₁).map Prod.fst).Perm
        (0 :: 1 :: ((h :: (B' ++ [q])).flatMap (expandSlot s first bl)).map Prod.fst) := by
      have hw' := hot.flatMap_word (first := first)
      rw [hh] at hw'
      simp only [List.singleton_append, List.append_nil] at hw'
      rw [hw', List.perm_iff_count]
      intro a
      simp [hS₁, hP₁, hQ₁, hR₁, List.count_append, List.count_cons]
      omega
    have hnT := nodup_itemSlots_split (stay := .disc S₁) (D := Q₁ ++ [(1, lastBrane P₁)]) hn' h2'
      (((List.perm_append_singleton _ _).map _).append_left _ |>.trans hperm)
    have hnX : (itemSlots (A ++ .disc ((1, lastBrane P₁) :: Q₁) :: Z ++
        [.disc S₁, .edge 1 0] : List (CellItem L W CI OI OO))).Nodup := by
      refine (List.Perm.nodup_iff ?_).2 hnT
      rw [List.perm_iff_count]
      intro a
      simp [itemSlots, CellItem.word, List.count_append, List.count_cons]
      omega
    have h3 : 3 ≤ S₁.length := by
      refine le_of_le_of_eq hlen ?_
      simp [hS₁, hP₁, hR₁, expandSlot]
    have hk₀ : ∀ w : List (ℕ × Option L), 3 ≤ w.length →
        (CellItem.disc w : CellItem L W CI OI OO).degree d -
          ((CellItem.disc w : CellItem L W CI OI OO).word.length : ℕ) = d - 3 := fun w hw => by
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount, CellItem.word]
      omega
    rw [hσ, normalValue_rename hren hnX Nat.zero_ne_one (by simp [itemSlots, CellItem.word, hS₁])
      (by simp [itemSlots, CellItem.word])]
    have t₁ := normalValue_swap hF A Z [.edge 0 1] (.disc S₁)
      (.disc (Q₁ ++ [(1, lastBrane P₁)])) (k := d - 3) (hk₀ _ h3) (hk₀ _ (by simp; omega))
      (by simpa [List.append_assoc] using hnT)
    have t₂ := normalValue_rotate hF A (Z ++ [.disc S₁, .edge 0 1]) Q₁ [(1, lastBrane P₁)] (by
      refine (List.Perm.nodup_iff ?_).2 hnT
      rw [List.perm_iff_count]
      intro a
      simp [itemSlots, CellItem.word, List.count_append, List.count_cons]
      omega) (by simp; omega)
    have t₃ := normalValue_reverse hF (A ++ .disc ((1, lastBrane P₁) :: Q₁) :: Z ++ [.disc S₁])
      [] 0 1
    simp only [splitAtEnd, cutItems, List.cons_append, List.nil_append, List.append_assoc]
      at t₁ t₂ t₃ ⊢
    rw [t₁, t₂, t₃, smul_smul, ← sign_add, ← neg_one_smul K (normalValue K d F _)]
    congr 1
    rw [show d - 3 + d = 2 * (d - 2) + 1 by ring]
    simp [sign]
  -- commute the openings
  have hbl : bl.map (Prod.map σ id) = bl :=
    (List.map_congr_left (f := Prod.map σ id) (g := id) fun p hp => Prod.ext
      (hσ2 _ (hk _ (List.mem_map_of_mem hp))) rfl).trans
      (List.map_id _)
  set G₂ := classValue K d F s first [h, (1, lastBrane (B' ++ [q]))]
    (pre ++ .disc ((0, h.2) :: (B' ++ [q])) :: post ++
      [.disc [h, (1, lastBrane (B' ++ [q]))], .edge 0 1])
  calc _ = openSum h.1 1 (openSum q.1 0 fun Q => G₂ (Q.map (Prod.map σ id))) bl :=
        openSum_congr fun u v huv => openSum_congr fun u' v' huv' => hval u v huv u' v' huv'
    _ = openSum h.1 1 (fun Q => openSum q.1 1 G₂ (Q.map (Prod.map σ id))) bl :=
        openSum_congr fun u v _ => by rw [openSum_map σ.injective, hσ0, hσ2 _ hq2]
    _ = _ := by
      rw [openSum_map σ.injective, hσ1, hσ2 _ hh2, hbl,
        openSum_comm hq.symm (by omega) (by omega)]

end ChainFactorization
