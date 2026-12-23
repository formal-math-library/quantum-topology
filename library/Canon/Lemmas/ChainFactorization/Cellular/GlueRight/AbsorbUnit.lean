/-
Forgetting a unit in the second cell of a composite.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Absorption
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.AbsorbUnitCorners
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface

/-!
# Forgetting a unit in the second cell

A term in which no block is put on the disc with the unit still has that disc, and forgetting the
unit turns it into the matching term of the smaller cell.  A block on the disc makes it longer, and
then the unit kills the term.

* `ChainFactorization.CellList.glueSum_absorbUnit`: a unit at a disc with three slots.
* `ChainFactorization.CellList.glueSum_absorbUnitPair`: two units at one edge.
-/

universe w u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- An insertion adds at most the occurrences in its block. -/
theorem count_insertAfter_le (d : ℤ) {x : ℕ} {B : List (ℕ × Option L)} {n : ℕ}
    (hn : n ∉ B.map Prod.fst) (g : List (CellItem L W CI OI OO)) :
    ((insertAfter d x B g).2.flatMap fun y => y.word.map Prod.fst).count n ≤
      (g.flatMap fun y => y.word.map Prod.fst).count n := by
  by_cases hx : ∃ y ∈ g, x ∈ y.word.map Prod.fst
  · rw [(slots_insertAfter_of_mem d B hx).count_eq, List.count_append,
      List.count_eq_zero.2 hn, Nat.zero_add]
  · have h := insertAfter_append_right (g' := ([] : List (CellItem L W CI OI OO))) d B
      fun y hy hy' => hx ⟨y, hy, hy'⟩
    simp only [List.append_nil, insertAfter] at h
    rw [h]

/-- A family of insertions with a nonempty block after a slot of a disc makes that disc longer,
if the slots they go after occur once and are not in the blocks. -/
theorem exists_longer_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} {w : List (ℕ × Option L)} (hw : CellItem.disc w ∈ g)
    (hone : ∀ b ∈ blocks, (g.flatMap fun y => y.word.map Prod.fst).count b.1 ≤ 1 ∧
      b.1 ∉ (blocks.flatMap Prod.snd).map Prod.fst)
    (hb : ∃ b ∈ blocks, b.2 ≠ [] ∧ b.1 ∈ w.map Prod.fst) :
    ∃ w', w.Sublist w' ∧ w.length < w'.length ∧
      CellItem.disc w' ∈ (blocks.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (e, g)).2 := by
  have hcount : ∀ bs : List (ℕ × List (ℕ × Option L)), (∀ b ∈ bs, b ∈ blocks) → ∀ b ∈ blocks,
      ((bs.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (e, g)).2.flatMap fun y => y.word.map Prod.fst).count b.1 ≤ 1 := by
    intro bs hbs b hb
    induction bs with
    | nil => exact (hone b hb).1
    | cons a bs ih =>
      rw [List.foldr_cons]
      refine (count_insertAfter_le d (fun h => (hone b hb).2 ?_) _).trans
        (ih fun c hc => hbs c (List.mem_cons_of_mem _ hc))
      obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      exact e ▸ List.mem_map_of_mem (List.mem_flatMap.2 ⟨a, hbs a List.mem_cons_self, hz⟩)
  suffices key : ∀ bs : List (ℕ × List (ℕ × Option L)), (∀ b ∈ bs, b ∈ blocks) →
      (∃ b ∈ bs, b.2 ≠ [] ∧ b.1 ∈ w.map Prod.fst) →
      ∃ w', w.Sublist w' ∧ w.length < w'.length ∧ CellItem.disc w' ∈ (bs.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (e, g)).2 from
    key blocks (fun _ h => h) hb
  intro bs hbs hb
  induction bs with
  | nil => simp at hb
  | cons a bs ih =>
    have hbs' := fun c hc => hbs c (List.mem_cons_of_mem _ hc)
    rw [List.foldr_cons]
    by_cases hrest : ∃ b ∈ bs, b.2 ≠ [] ∧ b.1 ∈ w.map Prod.fst
    · obtain ⟨w', hsub, hlen, hw'⟩ := ih hbs' hrest
      obtain ⟨v, hv, -, -, hv'⟩ := exists_item_insertAfter d a.1 a.2 hw'
      exact ⟨v, hsub.trans hv, hlen.trans_le hv.length_le, hv'⟩
    obtain ⟨b, hb, hb0, hbw⟩ := hb
    obtain rfl : b = a := (List.mem_cons.1 hb).resolve_right fun h => hrest ⟨b, h, hb0, hbw⟩
    obtain ⟨v, hsub, -, -, hv⟩ := exists_item_foldr_insertAfter d bs e hw
    have hgrow : ∀ u : List (ℕ × Option L),
        u.Sublist (u.flatMap fun z => if z.1 = b.1 then z :: b.2 else [z]) := fun u => by
      clear hsub hv
      induction u with
      | nil => exact List.Sublist.refl _
      | cons z u ih =>
        rw [List.flatMap_cons]
        split
        · exact (List.Sublist.cons_cons z (ih.trans (List.sublist_append_right _ _)))
        · exact List.Sublist.cons_cons z ih
    refine ⟨v.flatMap fun z => if z.1 = b.1 then z :: b.2 else [z], hsub.trans (hgrow v), ?_, ?_⟩
    · obtain ⟨z, hz, hzb⟩ := List.mem_map.1 ((hsub.map Prod.fst).subset hbw)
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hz
      have := hsub.length_le
      have hp := (hgrow p).length_le
      have hq := (hgrow q).length_le
      simp only [CellItem.word] at this
      have := List.length_pos_of_ne_nil hb0
      simp only [List.flatMap_append, List.flatMap_cons, hzb, if_true, List.length_append,
        List.length_cons] at *
      omega
    · simp only
      rw [insertAfter_snd d _ (by
        have := hcount bs hbs' b (hbs b List.mem_cons_self)
        rw [CellItem.itemSlots, List.map_flatMap]
        exact this)]
      exact List.mem_map_of_mem (f := CellItem.modifyWord fun w =>
        w.flatMap fun z => if z.1 = b.1 then z :: b.2 else [z]) hv

namespace CellList

open CellItem

variable {α β γ : OpenClosedBoundary L}

section Replace

variable {pre post A A' : CellList β γ}

/-- The slots of the second cell in its side of a pair are odd. -/
theorem exists_slot_of_mem_joinRightItem {l : CellList β γ} {y : PairItem α β γ}
    (hy : y ∈ l.filterMap joinRightItem) {z : ℕ × Option L} (hz : z ∈ y.word) :
    ∃ n ∈ l.slots, z.1 = 2 * n + 1 := by
  obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 hy
  cases x <;> simp [joinRightItem] at hxy <;> subst hxy <;>
    simp [word, mapSlots, mapIndex] at hz <;> obtain ⟨p, q, hp, rfl⟩ := hz <;>
    exact ⟨p, List.mem_map.2 ⟨(p, q), List.mem_flatMap.2 ⟨_, hx, hp⟩, rfl⟩, rfl⟩

/-- Replacing items keeps the rooms at slots of no stable one of them. -/
theorem hasCornerRoom_replace {n : ℕ}
    (hA : ∀ x ∈ A, x.isStable = true → n ∉ x.word.map Prod.fst)
    (hA' : ∀ x ∈ A', x.isStable = true → n ∉ x.word.map Prod.fst) :
    hasCornerRoom (α := α) (pre ++ A' ++ post) (2 * n + 1) =
      hasCornerRoom (α := α) (pre ++ A ++ post) (2 * n + 1) := by
  have h0 : ∀ B : CellList β γ, (∀ x ∈ B, x.isStable = true → n ∉ x.word.map Prod.fst) →
      hasCornerRoom (α := α) B (2 * n + 1) = false := fun B hB => by
    simp only [hasCornerRoom, pairList, List.map_nil, List.append_nil, List.any_map,
      List.any_eq_false,
      Function.comp_apply, Bool.and_eq_true, not_and, List.any_eq_true, decide_eq_true_eq,
      not_exists]
    intro x hx hst z hz hzn
    refine hB x hx ?_ ?_
    · cases x <;> simp [isStable, mapSlots, mapIndex] at hst ⊢
      exact hst
    · cases x <;> simp [word, mapSlots, mapIndex] at hz <;> obtain ⟨p, q, hp, rfl⟩ := hz <;>
        simp at hzn <;> subst hzn <;> exact List.mem_map.2 ⟨(p, q), hp, rfl⟩
  have happ : ∀ B C : CellList β γ, hasCornerRoom (α := α) (B ++ C) (2 * n + 1) =
      (hasCornerRoom (α := α) B (2 * n + 1) || hasCornerRoom (α := α) C (2 * n + 1)) :=
    fun B C => by
    simp [hasCornerRoom, pairList, List.any_append]
  rw [happ, happ, happ, happ, h0 A hA, h0 A' hA']

end Replace

/-- A slot of a component without room has no room. -/
theorem hasCornerRoom_eq_false {r : CellList β γ} (hr : r.IsNodal)
    {y : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)}
    (hy : y ∈ r) (hst : y.isStable = false) {n : ℕ} (hn : n ∈ y.word.map Prod.fst) :
    hasCornerRoom (α := α) r (2 * n + 1) = false := by
  by_contra hroom
  simp only [hasCornerRoom, pairList, List.map_nil, List.append_nil, List.any_map,
    Bool.not_eq_false,
    List.any_eq_true, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at hroom
  obtain ⟨x, hx, hst', z, hz, hzn⟩ := hroom
  have hnx : n ∈ x.word.map Prod.fst := by
    cases x <;> simp [word, mapSlots, mapIndex] at hz <;> obtain ⟨p, p', hp, rfl⟩ := hz <;>
      simp at hzn <;> subst hzn <;> exact List.mem_map.2 ⟨(p, p'), hp, rfl⟩
  obtain rfl := eq_of_mem_word (L := L) (by simpa [slots, List.map_flatMap] using hr.nodup_slots)
    hx hy hnx hn
  cases x <;> simp [isStable, mapSlots, mapIndex] at hst hst'
  omega

/-- A step away from some items, and the same step with those items replaced by others. -/
theorem glueBlocks_replace {d : ℤ} {c : Fin β.numClosed} {s : ℕ} {first : ℕ × Option L}
    {keep : ℕ → Bool} {ok : ℕ → Prop} (hkeep : ∀ n, ok n → keep n = true)
    {P D D' Q : List (PairItem α β γ)}
    (hD : itemsDegree d D' = itemsDegree d D) (hDc : ∀ y ∈ D ++ D', y.closedInIndex = none)
    (hPQ : ∀ y ∈ P ++ Q, ∀ z ∈ y.word, ok z.1)
    (hD' : ∀ y ∈ D', ∀ z ∈ y.word, keep z.1 = true)
    {blocks : List (ℕ × List (ℕ × Option L))}
    (hblock : ∀ z ∈ blocks.flatMap Prod.snd, ok z.1) (hfirst : ok first.1)
    (hb : ∀ b ∈ blocks, b.2 ≠ [] → keep b.1 = true ∧ (∃ y ∈ P ++ Q, b.1 ∈ y.word.map Prod.fst) ∧
      (∀ y ∈ D, b.1 ∉ y.word.map Prod.fst) ∧ ∀ y ∈ D', b.1 ∉ y.word.map Prod.fst)
    (hempty : ∀ b ∈ blocks, keep b.1 = false → b.2 = []) :
    ∃ e P' Q', ∃ f : ℕ × Option L → ℕ × Option L,
      (∀ z, z.1 ≠ s → (f z).1 = z.1) ∧ (∀ z, (f z).1 = z.1 ∨ (f z).1 = first.1) ∧
      (∀ z, z.1 ∉ blocks.map Prod.fst → f z = z) ∧
      glueBlocks d c s first blocks (P ++ D ++ Q) =
        (e, P' ++ D.map (modifyWord (List.map f)) ++ Q') ∧
      glueBlocks d c s first ((blocks.filter fun b => keep b.1).map (Prod.map id id))
          (P ++ D' ++ Q) = (e, P' ++ D'.map (modifyWord (List.map f)) ++ Q') ∧
      ∀ y ∈ P' ++ Q', ∀ z ∈ y.word, ok z.1 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ × Option L → ℕ × Option L, ∀ z : ℕ × Option L,
      f z = match (cornerLabels first.2 blocks).lookup z.1 with
        | some l => (if z.1 = s then first.1 else z.1, l)
        | none => z := ⟨_, fun _ => rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℕ × Option L → ℕ × Option L, ∀ z : ℕ × Option L,
      f' z = match (cornerLabels first.2
          ((blocks.filter fun b => keep b.1).map (Prod.map id id))).lookup z.1 with
        | some l => (if z.1 = s then first.1 else z.1, l)
        | none => z := ⟨_, fun _ => rfl⟩
  have hok : ∀ z : ℕ × Option L, keep z.1 = true → f' z = f z := fun z hz => by
    have e := lookup_cornerLabels_filter (L := L) (keep := keep) (ρ := id) first.2 hempty hz
      fun b _ _ e => e
    rw [hf, hf']
    rw [id] at e
    rw [e]
  have hokf : ∀ z : ℕ × Option L, ok z.1 → ok (f z).1 := fun z hz => by
    rw [hf]
    split
    · show ok (if z.1 = s then first.1 else z.1)
      split <;> assumption
    · exact hz
  have hid : ∀ g : List (PairItem α β γ), g.map (modifyWord (List.map (Prod.map id id))) = g :=
    fun g => (List.map_congr_left fun y _ => by cases y <;> simp [modifyWord]).trans (List.map_id g)
  obtain ⟨e, P', Q', e₁, e₂, h⟩ := glueBlocks_absorb (σ := id) (σ' := id) (ρ := id) (c := c) hD hDc
    (ok := ok) (ok' := ok) hPQ
    (fun z hz => ⟨hblock z hz, rfl⟩)
    (fun b hb' h0 => ⟨(hb b hb' h0).1, rfl, (hb b hb' h0).2.1, (hb b hb' h0).2.2.1,
      (hb b hb' h0).2.2.2, fun n _ e => e⟩)
    hf hf' fun z hz => ⟨by simpa using hok z (hkeep _ hz), hokf z hz⟩
  simp only [hid] at e₂
  refine ⟨e, P', Q', f, fun z hz => ?_, fun z => ?_, fun z hz => ?_, e₁, ?_, h⟩
  · rw [hf]
    split <;> simp [hz]
  · rw [hf]
    split
    · by_cases hzs : z.1 = s
      · exact .inr (if_pos hzs)
      · exact .inl (if_neg hzs)
    · exact .inl rfl
  · rw [hf, cornerLabels_lookup_eq_none hz]
  · rw [e₂]
    refine congrArg (fun X => (e, P' ++ X ++ Q')) (List.map_congr_left fun y hy => ?_)
    have := fun z hz => hok z (hD' y hy z hz)
    cases y <;> simp only [modifyWord] <;> congr 1 <;> exact List.map_congr_left this

/-- A slot in a list that is on none of the middle items is on one of the others. -/
theorem exists_mem_word_of_notMem {P D Q : List (PairItem α β γ)} {x : ℕ}
    (h : ∃ y ∈ P ++ D ++ Q, x ∈ y.word.map Prod.fst) (hD : ∀ y ∈ D, x ∉ y.word.map Prod.fst) :
    ∃ y ∈ P ++ Q, x ∈ y.word.map Prod.fst := by
  obtain ⟨y, hy, hx⟩ := h
  refine ⟨y, ?_, hx⟩
  simp only [List.mem_append] at hy ⊢
  rcases hy with (hy | hy) | hy
  exacts [.inl hy, absurd hx (hD y hy), .inr hy]

variable {K : Type w} [CommRing K] {d : ℤ}

/-- The relation in a term: a unit at a disc with three slots is forgotten. -/
theorem chainClass_lower_absorbUnit {P Q : List (PairItem α β γ)} {a b : ℕ} {la lb : Option L}
    {u v : ℕ × Option L} {O : CellList α γ}
    (h : CellList.IsNodal ((P ++ ([.disc [(b, lb)], .edge a b, .disc [(a, la), u, v]] :
      List (PairItem α β γ)) ++ Q).filterMap lowerItem ++ O : CellList α γ)) :
    chainClass K d ((P ++ ([.disc [(b, lb)], .edge a b, .disc [(a, la), u, v]] :
        List (PairItem α β γ)) ++ Q).filterMap lowerItem ++ O : CellList α γ) =
      chainClass K d ((P ++ ([.disc [u, v]] : List (PairItem α β γ)) ++ Q).filterMap lowerItem ++
        O : CellList α γ) := by
  simp only [List.filterMap_append, List.filterMap_cons, lowerItem,
    List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  have e := chainClass_eq_of_relation K d h
    (have ht := h.unit_labels (v := []) (a := a) (la := la) (lb := lb) (b := b) (w := [u, v])
      (x := .disc [(a, la), u, v]) (by simp) (by simp) (by simp) rfl (by simp)
     CellRelation.absorbUnit (d := d) (P.filterMap lowerItem : CellList α γ)
      (Q.filterMap lowerItem ++ O) a b la lb u v ht.1 (by simpa using ht.2))
  rw [Int.cast_one] at e
  exact e.trans (one_smul K (α := SurfaceChains K d α γ) _)

variable (K) in
/-- **Forgetting a unit at a disc with three slots** does not change the composite. -/
theorem glueSum_absorbUnit {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {a b : ℕ} {la lb : Option L} {q q₁ : ℕ × Option L}
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post : CellList β γ))
    (hr' : CellList.IsNodal (pre ++ .disc [q, q₁] :: post : CellList β γ)) :
    glueSum K d l
        (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post : CellList β γ) =
      glueSum K d l (pre ++ .disc [q, q₁] :: post : CellList β γ) := by
  set A : CellList β γ := [.disc [(b, lb)], .edge a b, .disc [(a, la), q, q₁]] with hA
  set A' : CellList β γ := [.disc [q, q₁]] with hA'
  rw [show pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post =
    pre ++ A ++ post by simp [hA]] at hr ⊢
  rw [show pre ++ .disc [q, q₁] :: post = pre ++ A' ++ post by simp [hA']] at hr' ⊢
  set r : CellList β γ := pre ++ A ++ post with hrdef
  set r' : CellList β γ := pre ++ A' ++ post with hr'def
  have hedge : CellItem.edge a b ∈ r := by simp [hrdef, hA]
  have hdisc : CellItem.disc [(b, lb)] ∈ r := by simp [hrdef, hA]
  have hn : (b :: a :: q.1 :: [q₁.1]).Nodup ∧
      ∀ n ∈ (pre ++ post : CellList β γ).slots, (n ≠ a ∧ n ≠ b) ∧ n ≠ q.1 ∧ n ≠ q₁.1 := by
    have hslots : r.slots.Perm
        ((b :: a :: q.1 :: [q₁.1]) ++ (pre ++ post : CellList β γ).slots) := by
      simp only [hrdef, hA, slots, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, word,
        List.append_nil, List.map_append, List.map_cons, List.map_nil]
      exact (List.perm_append_comm.append_right _).trans (by simp)
    obtain ⟨h₁, -, h₂⟩ := List.nodup_append.1 (hslots.nodup_iff.1 hr.nodup_slots)
    exact ⟨h₁, fun n hn => ⟨⟨fun e => h₂ a (by simp) n hn e.symm,
      fun e => h₂ b (by simp) n hn e.symm⟩, fun e => h₂ q.1 (by simp) n hn e.symm,
      fun e => h₂ q₁.1 (by simp) n hn e.symm⟩⟩
  obtain ⟨hn, hout'⟩ := hn
  have hout : ∀ n ∈ (pre ++ post : CellList β γ).slots, n ≠ a ∧ n ≠ b := fun n hn => (hout' n hn).1
  have hq : ∀ n ∈ (pre ++ post : CellList β γ).slots, n ≠ q.1 ∧ n ≠ q₁.1 :=
    fun n hn => (hout' n hn).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨hba, hbq, hbq₁⟩, ⟨haq, haq₁⟩, hqq₁, -⟩ := hn
  have hroomb : hasCornerRoom (α := α) r (2 * b + 1) = false :=
    hasCornerRoom_eq_false hr hdisc rfl (by simp [word])
  set keep : ℕ → Bool := fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1) with hkeep
  have hroom : ∀ n, n ≠ a → n ≠ b → n ≠ q.1 → n ≠ q₁.1 →
      hasCornerRoom (α := α) r' (2 * n + 1) = hasCornerRoom (α := α) r (2 * n + 1) :=
    fun n h₁ h₂ h₃ h₄ =>
    hasCornerRoom_replace (fun x hx _ => by simp [hA] at hx; rcases hx with rfl | rfl | rfl <;>
        simp [word, h₁, h₂, h₃, h₄])
      (fun x hx _ => by simp [hA'] at hx; subst hx; simp [word, h₃, h₄])
  have hnoroom : ∀ n, n = q.1 ∨ n = q₁.1 → hasCornerRoom (α := α) r' (2 * n + 1) = false :=
    fun n hn =>
    hasCornerRoom_eq_false hr' (y := .disc [q, q₁]) (by simp [hr'def, hA']) rfl
      (by rcases hn with rfl | rfl <;> simp [word])
  -- the closed and open boundaries are those of `r`
  have hclosed : r'.filterMap closedInIndex = r.filterMap closedInIndex := by
    simp [hrdef, hr'def, hA, hA', List.filterMap_cons, closedInIndex]
  have hlookup : ∀ c, ((pairList ([] : CellList α β) r').filterMap closedInIndex).lookup (.inr c) =
      ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) := fun c => by
    rw [lookup_closedInIndex_pairList, lookup_closedInIndex_pairList, hclosed]
  have hslot : inSlot r' = inSlot r := funext fun o => by
    simp [inSlot, hrdef, hr'def, hA, hA', List.filterMap_cons, openInIndex]
  -- the states of the two cells
  let ok : ℕ → Prop := fun n =>
    n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1 ∧ n ≠ 2 * q.1 + 1 ∧ n ≠ 2 * q₁.1 + 1
  let Pair : List (Fin β.numClosed) → List (PairItem α β γ) → List (PairItem α β γ) → Prop :=
    fun cs g g' => IsRightState r cs g ∧ ∃ P Q la lb, ∃ u v : ℕ × Option L,
      g = P ++ [.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
        .disc [(2 * a + 1, la), u, v]] ++ Q ∧
      g' = P ++ [.disc [u, v]] ++ Q ∧ (∀ y ∈ P ++ Q, ∀ z ∈ y.word, ok z.1) ∧
      (u.1 = 2 * q.1 + 1 ∨ Even u.1) ∧ (v.1 = 2 * q₁.1 + 1 ∨ Even v.1)
  have heven : ∀ {n}, Even n → keep n = true := fun {n} hn => by
    obtain ⟨k, rfl⟩ := hn
    simp [hkeep]
    omega
  have hevenok : ∀ {n}, Even n → ok n := fun {n} hn => by
    obtain ⟨k, rfl⟩ := hn
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hV : ∀ c, ∀ z ∈ pairWord l c, Even z.1 := fun c z hz => even_of_mem_pairWord hz
  have hmatch : Matched (fun t t' => t.1 = t'.1 ∧ Pair [] t.2 t'.2)
      (fun t => HasUnit t.2 (2 * a + 1) (2 * b + 1))
      (glueRight (α := α) d r (pairWord l) (List.finRange β.numClosed))
      (glueRight (α := α) d r' (pairWord l) (List.finRange β.numClosed)) := by
    refine matched_glueRight (Pair := Pair) (Kill := fun g => HasUnit g (2 * a + 1) (2 * b + 1))
      ?_ ?_ (fun c g hg u hu => hasUnit_of_mem_insertAnnulus
        (fun s hs => hr.lookup_ne_edge hedge hs)
        (by
          show ¬ hasCornerRoom (α := α) r (2 * b + 1) = true
          simp [hroomb]) hg hu)
      (List.nodup_finRange _) ?_
    · rintro cs g g' ⟨-, P, Q, la, lb, u, v, rfl, rfl, -⟩
      simp [itemsDegree, CellItem.degree, cellDim, detCount]
    · rintro c cs g g' hc ⟨hst, P, Q, la, lb, u, v, hg, hg', hPQ, hu, hv⟩
      cases hl' : pairWord l c with
      | nil =>
        simp only [insertAnnulus]
        cases ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) <;>
          cases ((pairList ([] : CellList α β) r').filterMap closedInIndex).lookup (.inr c) <;>
            exact Matched.nil
      | cons first rest =>
        cases hs : ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) with
        | none =>
          simp only [insertAnnulus, hs, (hlookup c).trans hs]
          exact Matched.nil
        | some s =>
          obtain ⟨s₀, hs₀, hmem⟩ := exists_of_lookup_closedInIndex _ r hs
          have hC : circleCorners (pairList ([] : CellList α β) r') s =
              ((circleCorners (pairList ([] : CellList α β) r) s).filter keep).map id := by
            rw [List.map_id, hs₀]
            simpa [hrdef, hr'def, hA, hA', hkeep] using
              circleCorners_absorbUnit (α := α) (c := c) (by simpa [hrdef, hA] using hr)
              (by simpa [hr'def, hA'] using hr') (by simpa [hrdef, hA] using hmem)
          have hodd : ∀ {blocks : List (ℕ × List (ℕ × Option L))},
              blocks.map Prod.fst = circleCorners (pairList ([] : CellList α β) r) s →
              ∀ x ∈ blocks, ∃ n, x.1 = 2 * n + 1 := fun {blocks} hkeys x hx =>
            odd_of_mem_circleCorners hs (hkeys ▸ List.mem_map_of_mem hx)
          have hstab : ∀ {blocks : List (ℕ × List (ℕ × Option L))},
              blocks.map Prod.fst = circleCorners (pairList ([] : CellList α β) r) s →
              ∀ x ∈ blocks, hasCornerRoom (α := α) r x.1 = true → IsStableSlot g x.1 :=
            fun {blocks} hkeys x hx hx' =>
              hst.stable c List.mem_cons_self s hs x.1 (hkeys ▸ List.mem_map_of_mem hx) hx'
          have hev : ∀ z ∈ rest, Even z.1 := fun z hz =>
            hV c z (by rw [hl']; exact List.mem_cons_of_mem _ hz)
          have hfirst : Even first.1 := hV c first (by rw [hl']; exact List.mem_cons_self)
          obtain ⟨hs₁, hs₂⟩ := hr.lookup_ne_edge hedge hs
          refine (matched_insertAnnulus (keep := keep) (ρ := id) hs ((hlookup c).trans hs) hC
            (R := fun t t' => t.1 = t'.1 ∧ (IsRightState r cs t.2 → Pair cs t.2 t'.2))
            (K := fun t => HasUnit t.2 (2 * a + 1) (2 * b + 1)) (fun x hx hk hx' => ?_) ?_ ?_).imp
            (fun t ht t' _ h => ⟨h.1, h.2 (hst.of_mem_insertAnnulus hr hc (w := first :: rest)
              (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hfirst) (hev z)) ht)⟩)
            fun _ _ h => h
          · obtain ⟨n, rfl⟩ := odd_of_mem_circleCorners hs hx
            simp [hkeep] at hk
            by_cases h : n = q.1 ∨ n = q₁.1
            · simp [hnoroom n h] at hx'
            · simp only [not_or] at h
              rwa [id, hroom n (fun e => hk.1 (by omega)) (fun e => hk.2 (by omega)) h.1 h.2] at hx'
          · intro blocks hkeys hin hblocks
            have hout : ∀ x ∈ blocks, x.2 ≠ [] → x.1 ≠ u.1 ∧ x.1 ≠ v.1 := fun x hx hx0 => by
              obtain ⟨n, hn⟩ := hodd hkeys x hx
              have hr'x : hasCornerRoom (α := α) r' x.1 = true := (hblocks x hx hx0).2.1
              refine ⟨fun e => ?_, fun e => ?_⟩
              · rcases hu with h | h
                · rw [show x.1 = 2 * q.1 + 1 by omega, hnoroom _ (.inl rfl)] at hr'x
                  cases hr'x
                · rw [← e, hn] at h
                  simp at h
              · rcases hv with h | h
                · rw [show x.1 = 2 * q₁.1 + 1 by omega, hnoroom _ (.inr rfl)] at hr'x
                  cases hr'x
                · rw [← e, hn] at h
                  simp at h
            have hu' : keep u.1 = true := by
              rcases hu with h | h
              · simp [hkeep, h]
                omega
              · exact heven h
            have hv' : keep v.1 = true := by
              rcases hv with h | h
              · simp [hkeep, h]
                omega
              · exact heven h
            obtain ⟨e, P', Q', f, hf₁, hf₂, -, e₁, e₂, hPQ'⟩ := glueBlocks_replace (d := d) (c := c)
              (s := s) (first := first) (keep := keep) (ok := ok)
              (fun n hn => decide_eq_true ⟨hn.1, hn.2.1⟩)
              (D := [.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
                .disc [(2 * a + 1, la), u, v]]) (D' := [.disc [u, v]])
              (by simp [itemsDegree, CellItem.degree, cellDim, detCount])
              (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> rfl) hPQ
              (fun y hy z hz => by
                simp at hy; subst hy; simp [word] at hz
                rcases hz with rfl | rfl <;> assumption)
              (blocks := blocks) (fun z hz => hevenok (hev z (hin z hz))) (hevenok hfirst)
              (fun x hx hx0 => by
                obtain ⟨hk, -, hroomx⟩ := hblocks x hx hx0
                have hk' : x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1 := by simpa [hkeep] using hk
                obtain ⟨hxu, hxv⟩ := hout x hx hx0
                have hD : ∀ y ∈ ([.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
                    .disc [(2 * a + 1, la), u, v]] : List (PairItem α β γ)),
                    x.1 ∉ y.word.map Prod.fst := fun y hy => by
                  simp at hy
                  rcases hy with rfl | rfl | rfl <;> simp [word, hk'.1, hk'.2, hxu, hxv]
                refine ⟨hk, exists_mem_word_of_notMem (hg ▸ (hstab hkeys x hx hroomx).1) hD, hD,
                  fun y hy => ?_⟩
                simp at hy; subst hy
                simp [word, hxu, hxv])
              (fun x hx hk => by_contra fun hx0 => by simp [(hblocks x hx hx0).1] at hk)
            rw [hg, hg', e₁, e₂]
            refine ⟨rfl, fun hst' => ⟨hst', P', Q', (f (2 * a + 1, la)).2, (f (2 * b + 1, lb)).2,
              f u, f v, ?_, rfl, hPQ', ?_, ?_⟩⟩
            · have ea : f (2 * a + 1, la) = (2 * a + 1, (f (2 * a + 1, la)).2) :=
                Prod.ext (hf₁ _ hs₁.symm) rfl
              have eb : f (2 * b + 1, lb) = (2 * b + 1, (f (2 * b + 1, lb)).2) :=
                Prod.ext (hf₁ _ hs₂.symm) rfl
              simp only [List.map_cons, List.map_nil, modifyWord, ← ea, ← eb]
            · rcases hf₂ u with h | h <;> rw [h]
              exacts [hu, .inr hfirst]
            · rcases hf₂ v with h | h <;> rw [h]
              exacts [hv, .inr hfirst]
          · rintro blocks hkeys hin hblocks ⟨x₀, hx₀, hx₀0, hbad⟩
            have hone : ∀ x ∈ blocks,
                (g.flatMap fun y => y.word.map Prod.fst).count x.1 ≤ 1 ∧
                  x.1 ∉ (blocks.flatMap Prod.snd).map Prod.fst := fun x hx => by
              refine ⟨hst.count_le c List.mem_cons_self s hs x.1 (hkeys ▸ List.mem_map_of_mem hx),
                fun h => ?_⟩
              obtain ⟨z, hz, e⟩ := List.mem_map.1 h
              obtain ⟨n, hn⟩ := hodd hkeys x hx
              have := hev z (hin z hz)
              rw [e, hn] at this
              simp at this
            have hroomx := hblocks x₀ hx₀ hx₀0
            obtain ⟨n, hn⟩ := hodd hkeys x₀ hx₀
            have hnb : n ≠ b := fun e => by
              rw [hn, e, hroomb] at hroomx
              cases hroomx
            have hnok : ¬ ok x₀.1 := fun ⟨h₁, h₂, h₃, h₄⟩ => hbad ⟨decide_eq_true ⟨h₁, h₂⟩, by
              rw [hn] at hroomx ⊢
              rwa [id, hroom n (by omega) hnb (by omega) (by omega)]⟩
            have hw : x₀.1 ∈ [(2 * a + 1, la), u, v].map Prod.fst := by
              obtain ⟨y, hy, hxy⟩ := (hstab hkeys x₀ hx₀ hroomx).1
              rw [hg] at hy
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with (hy | rfl | rfl | rfl) | hy
              · obtain ⟨z, hz, e⟩ := List.mem_map.1 hxy
                exact absurd (e ▸ hPQ y (List.mem_append_left _ hy) z hz) hnok
              · simp [word] at hxy
                omega
              · simp [word] at hxy
              · exact hxy
              · obtain ⟨z, hz, e⟩ := List.mem_map.1 hxy
                exact absurd (e ▸ hPQ y (List.mem_append_right _ hy) z hz) hnok
            obtain ⟨w', hsub, hlen, hw'⟩ := exists_longer_foldr_insertAfter d blocks 0
              (g := g) (w := [(2 * a + 1, la), u, v]) (by rw [hg]; simp) hone
              ⟨x₀, hx₀, hx₀0, hw⟩
            obtain ⟨v', -, -, hsame, hv'⟩ := exists_item_foldr_insertAfter d blocks 0
              (g := g) (y := .disc [(2 * b + 1, lb)]) (by rw [hg]; simp)
            obtain rfl : v' = [(2 * b + 1, lb)] := hsame fun x hx => by
              by_cases hx0 : x.2 = []
              · exact .inl hx0
              · refine .inr ?_
                have := hblocks x hx hx0
                simp [word]
                rintro e
                rw [e, hroomb] at this
                cases this
            obtain ⟨v'', -, -, -, hv''⟩ := exists_item_foldr_insertAfter d blocks 0
              (g := g) (y := .edge (2 * a + 1) (2 * b + 1)) (by rw [hg]; simp)
            have hunit : HasUnit (blocks.foldr
                (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
                  (0, g)).2 (2 * a + 1) (2 * b + 1) :=
              ⟨⟨lb, hv'⟩, hv'', _, hw', .inl ⟨w', rfl, hlen, (hsub.map Prod.fst).subset (by simp)⟩⟩
            refine hunit.filter_map (fun y hy => by simp [hy]; rfl) fun z hz => ?_
            have hzs : z.1 ≠ s := by
              rcases hz with e | e <;> rw [e]
              exacts [hs₁.symm, hs₂.symm]
            split <;> simp [hzs]
    · refine ⟨isRightState_joinOpen hr _, pre.filterMap joinRightItem,
        post.filterMap joinRightItem, la, lb, Prod.map (2 * · + 1) id q,
        Prod.map (2 * · + 1) id q₁, ?_, ?_, fun y hy z hz => ?_, .inl rfl, .inl rfl⟩
      · simp [joinOpen_pairList_nil, hrdef, hA, joinRightItem, mapSlots,
          mapIndex]
      · simp [joinOpen_pairList_nil, hr'def, hA', joinRightItem, mapSlots,
          mapIndex]
      · rw [← List.filterMap_append] at hy
        obtain ⟨n, hn, e⟩ := exists_slot_of_mem_joinRightItem hy hz
        obtain ⟨h₁, h₂⟩ := hout n hn
        have h₃ : n ≠ q.1 ∧ n ≠ q₁.1 := hq n hn
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  refine glueSum_eq_of_matched hl hr hr' hslot (hmatch.imp ?_ ?_)
  · rintro t ht t' - ⟨he, -, P, Q, la', lb', u, v, hg, hg', -⟩
    refine ⟨he, ?_⟩
    rw [hg, hg']
    refine chainClass_lower_absorbUnit ?_
    rw [← hg]
    exact isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)
  · intro t ht hu
    obtain ⟨⟨lb', h₁⟩, h₂, y, h₃, h₄⟩ := (isRightState_of_mem_glueRight hr hV
      (List.nodup_finRange _) ht).hasUnit hu
    exact chainClass_eq_zero_of_hasUnit ⟨⟨lb', List.mem_append_left _ h₁⟩,
      List.mem_append_left _ h₂, y, List.mem_append_left _ h₃, h₄⟩

/-- The relation in a term: two units at one edge become a disc without marked points. -/
theorem chainClass_lower_absorbUnitPair {P Q : List (PairItem α β γ)} {a b : ℕ} {m : L}
    {lb : Option L} {O : CellList α γ}
    (h : CellList.IsNodal ((P ++ ([.disc [(b, lb)], .edge a b, .disc [(a, some m)]] :
      List (PairItem α β γ)) ++ Q).filterMap lowerItem ++ O : CellList α γ)) :
    chainClass K d ((P ++ ([.disc [(b, lb)], .edge a b, .disc [(a, some m)]] :
        List (PairItem α β γ)) ++ Q).filterMap lowerItem ++ O : CellList α γ) =
      chainClass K d ((P ++ ([.freeDisc m] : List (PairItem α β γ)) ++ Q).filterMap lowerItem ++ O :
        CellList α γ) := by
  simp only [List.filterMap_append, List.filterMap_cons, lowerItem,
    List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  have e := chainClass_eq_of_relation K d h
    (CellRelation.absorbUnitPair (d := d) (P.filterMap lowerItem : CellList α γ)
      (Q.filterMap lowerItem ++ O) a b m lb (h.unit_label_eq (a := a) (la := some m) (lb := lb)
        (b := b) (x := .disc [(a, some m)]) (by simp) (by simp) (by simp)
        (by simp [CellItem.word])).symm)
  rw [Int.cast_one] at e
  exact e.trans (one_smul K (α := SurfaceChains K d α γ) _)

variable (K) in
/-- **Forgetting two units at one edge** does not change the composite. -/
theorem glueSum_absorbUnitPair {l : CellList α β} (hl : l.IsNodal) {pre post : CellList β γ}
    {a b : ℕ} {m : L} {lb : Option L}
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, some m)] :: post : CellList β γ))
    (hr' : CellList.IsNodal (pre ++ .freeDisc m :: post : CellList β γ)) :
    glueSum K d l
        (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, some m)] :: post : CellList β γ) =
      glueSum K d l (pre ++ .freeDisc m :: post : CellList β γ) := by
  set A : CellList β γ := [.disc [(b, lb)], .edge a b, .disc [(a, some m)]] with hA
  set A' : CellList β γ := [.freeDisc m] with hA'
  rw [show pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, some m)] :: post =
    pre ++ A ++ post by simp [hA]] at hr ⊢
  rw [show pre ++ .freeDisc m :: post = pre ++ A' ++ post by simp [hA']] at hr' ⊢
  set r : CellList β γ := pre ++ A ++ post with hrdef
  set r' : CellList β γ := pre ++ A' ++ post with hr'def
  have hedge : CellItem.edge a b ∈ r := by simp [hrdef, hA]
  have hclosed : r'.filterMap closedInIndex = r.filterMap closedInIndex := by
    simp [hrdef, hr'def, hA, hA', List.filterMap_cons, closedInIndex]
  have hlookup : ∀ c, ((pairList ([] : CellList α β) r').filterMap closedInIndex).lookup (.inr c) =
      ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) := fun c => by
    rw [lookup_closedInIndex_pairList, lookup_closedInIndex_pairList, hclosed]
  have hslot : inSlot r' = inSlot r := funext fun o => by
    simp [inSlot, hrdef, hr'def, hA, hA', List.filterMap_cons, openInIndex]
  let Pair : List (Fin β.numClosed) → List (PairItem α β γ) → List (PairItem α β γ) → Prop :=
    fun cs g g' => IsRightState r cs g ∧ ∃ P Q,
      g = P ++ [.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
        .disc [(2 * a + 1, some m)]] ++ Q ∧
      g' = P ++ [.freeDisc m] ++ Q
  have hV : ∀ c, ∀ z ∈ pairWord l c, Even z.1 := fun c z hz => even_of_mem_pairWord hz
  have hmatch : Matched (fun t t' => t.1 = t'.1 ∧ Pair [] t.2 t'.2) (fun _ => False)
      (glueRight (α := α) d r (pairWord l) (List.finRange β.numClosed))
      (glueRight (α := α) d r' (pairWord l) (List.finRange β.numClosed)) := by
    refine matched_glueRight (Pair := Pair) (Kill := fun _ => False) ?_ ?_
      (fun c g hg => hg.elim) (List.nodup_finRange _) ?_
    · rintro cs g g' ⟨-, P, Q, rfl, rfl⟩
      simp [itemsDegree, CellItem.degree, cellDim, detCount]
    · rintro c cs g g' hc ⟨hst, P, Q, hg, hg'⟩
      cases hl' : pairWord l c with
      | nil =>
        simp only [insertAnnulus]
        cases ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) <;>
          cases ((pairList ([] : CellList α β) r').filterMap closedInIndex).lookup (.inr c) <;>
            exact Matched.nil
      | cons first rest =>
        cases hs : ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) with
        | none =>
          simp only [insertAnnulus, hs, (hlookup c).trans hs]
          exact Matched.nil
        | some s =>
          obtain ⟨s₀, hs₀, hmem⟩ := exists_of_lookup_closedInIndex _ r hs
          obtain ⟨hcorners, hout⟩ := circleCorners_absorbUnitPair (α := α) (c := c) (m := m)
            (by simpa [hrdef, hA] using hr) (by simpa [hr'def, hA'] using hr')
            (s := s₀) (by simpa [hrdef, hA] using hmem)
          have hC : circleCorners (pairList ([] : CellList α β) r') s =
              ((circleCorners (pairList ([] : CellList α β) r) s).filter fun _ => true).map id := by
            rw [List.map_id, List.filter_true, hs₀]
            simpa [hrdef, hr'def, hA, hA'] using hcorners
          have haway : ∀ x ∈ circleCorners (pairList ([] : CellList α β) r) s,
              x ≠ 2 * a + 1 ∧ x ≠ 2 * b + 1 := fun x hx => hout x (by
            rw [hs₀] at hx
            simpa [hrdef, hA] using hx)
          refine (matched_insertAnnulus (keep := fun _ => true) (ρ := id) hs ((hlookup c).trans hs)
            hC (R := fun t t' => t.1 = t'.1 ∧ (IsRightState r cs t.2 → Pair cs t.2 t'.2))
            (K := fun _ => False) (fun x hx _ hx' => ?_) ?_ ?_).imp
            (fun t ht t' _ h => ⟨h.1, h.2 (hst.of_mem_insertAnnulus hr hc (w := first :: rest)
              (fun z hz => hV c z (by rw [hl']; exact hz)) ht)⟩) fun _ _ h => h
          · obtain ⟨n, rfl⟩ := odd_of_mem_circleCorners hs hx
            obtain ⟨h₁, h₂⟩ := haway _ hx
            rwa [id, hasCornerRoom_replace (A := A) (A' := A')
              (fun y hy _ => by
                simp [hA] at hy
                rcases hy with rfl | rfl | rfl <;> simp [word] <;> omega)
              (fun y hy _ => by simp [hA'] at hy; subst hy; simp [word])] at hx'
          · intro blocks hkeys hin hblocks
            have hkey : ∀ x ∈ blocks, x.1 ≠ 2 * a + 1 ∧ x.1 ≠ 2 * b + 1 := fun x hx =>
              haway x.1 (hkeys ▸ List.mem_map_of_mem hx)
            have hD : ∀ x ∈ blocks, ∀ y ∈ ([.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
                .disc [(2 * a + 1, some m)]] : List (PairItem α β γ)),
                x.1 ∉ y.word.map Prod.fst := fun x hx y hy => by
              simp at hy
              obtain ⟨h₁, h₂⟩ := hkey x hx
              rcases hy with rfl | rfl | rfl <;> simp [word, h₁, h₂]
            obtain ⟨e, P', Q', f, -, -, hf₃, e₁, e₂, -⟩ := glueBlocks_replace (d := d) (c := c)
              (s := s) (first := first) (keep := fun _ => true) (ok := fun _ => True)
              (fun _ _ => rfl) (P := P) (Q := Q)
              (D := [.disc [(2 * b + 1, lb)], .edge (2 * a + 1) (2 * b + 1),
                .disc [(2 * a + 1, some m)]]) (D' := [.freeDisc m])
              (by simp [itemsDegree, CellItem.degree, cellDim, detCount])
              (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> rfl)
              (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) (blocks := blocks)
              (fun _ _ => trivial) trivial
              (fun x hx hx0 => ⟨rfl, exists_mem_word_of_notMem (hg ▸ (hst.stable c
                  List.mem_cons_self s hs x.1 (hkeys ▸ List.mem_map_of_mem hx)
                  (hblocks x hx hx0).2.2).1) (hD x hx), hD x hx,
                fun y hy => by simp at hy; subst hy; simp [word]⟩)
              (fun _ _ h => by simp at h)
            rw [hg, hg', e₁, e₂]
            have hfix : ∀ (n : ℕ) (o : Option L), n = 2 * a + 1 ∨ n = 2 * b + 1 →
                f (n, o) = (n, o) := fun n o hn => hf₃ _ fun h => by
              obtain ⟨x, hx, e⟩ := List.mem_map.1 h
              obtain ⟨h₁, h₂⟩ := hkey x hx
              rcases hn with hn | hn <;> omega
            exact ⟨rfl, fun hst' => ⟨hst', P', Q', by
              simp [modifyWord, hfix _ _ (.inl rfl), hfix _ _ (.inr rfl)], rfl⟩⟩
          · rintro blocks hkeys hin hblocks ⟨x, hx, hx0, hbad⟩
            refine hbad ⟨rfl, ?_⟩
            have hroomx := hblocks x hx hx0
            have hxc : x.1 ∈ circleCorners (pairList ([] : CellList α β) r) s :=
              hkeys ▸ List.mem_map_of_mem hx
            obtain ⟨n, hn⟩ := odd_of_mem_circleCorners hs hxc
            obtain ⟨h₁, h₂⟩ := haway _ hxc
            rw [hn] at hroomx ⊢
            rwa [id, hasCornerRoom_replace (A := A) (A' := A')
              (fun y hy _ => by
                simp [hA] at hy
                rcases hy with rfl | rfl | rfl <;> simp [word] <;> omega)
              (fun y hy _ => by simp [hA'] at hy; subst hy; simp [word])]
    · exact ⟨isRightState_joinOpen hr _, pre.filterMap joinRightItem,
        post.filterMap joinRightItem,
        by simp [joinOpen_pairList_nil, hrdef, hA, joinRightItem, mapSlots, mapIndex],
        by simp [joinOpen_pairList_nil, hr'def, hA', joinRightItem, mapSlots, mapIndex]⟩
  refine glueSum_eq_of_matched hl hr hr' hslot (hmatch.imp ?_ fun _ _ h => h.elim)
  rintro t ht t' - ⟨he, -, P, Q, hg, hg'⟩
  refine ⟨he, ?_⟩
  rw [hg, hg']
  refine chainClass_lower_absorbUnitPair ?_
  rw [← hg]
  exact isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)

end CellList

end ChainFactorization
