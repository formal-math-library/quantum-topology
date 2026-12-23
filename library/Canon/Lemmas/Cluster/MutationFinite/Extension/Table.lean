import Canon.Lemmas.Cluster.MutationFinite.Extension.Branch
import Canon.Lemmas.Cluster.MutationFinite.Extension.Leaf
import Canon.Lemmas.Cluster.MutationFinite.Extension.Negation

/-!
# Certificates of excluded windows

A certificate lists windows in an order in which every one has a move all whose successors are
excluded at once or agree, up to relabelling and reversal, with a window listed before.  The
windows and the data are coded by natural numbers, so that long lists stay cheap.
-/

namespace Cluster.Quiv

universe u

open ClusterAlgebra (BlockType)

/-- A list of small numbers coded in base sixteen, each digit raised by one. -/
def decodeList : ℕ → List ℕ := go 24
where
  /-- The digits, with a bound on their number. -/
  go : ℕ → ℕ → List ℕ
    | 0, _ => []
    | r + 1, c => if c = 0 then [] else (c % 16 - 1) :: go r (c / 16)

/-- A block coded by a list: its kind, then its vertices. -/
def decodeBlock (c : ℕ) : BlockType × List ℕ :=
  match decodeList c with
  | [] => (.one, [])
  | t :: l => (allKinds.getD t .one, l)

/-- The reasons for which a successor is excluded, in coded form. -/
inductive Reason
  /-- The part on the vertices packed in `sub` is the entry `i` in row `r` of the table of
  parts. -/
  | part (r i sub : ℕ)
  /-- A vertex `x` of small weight after the mutations `ks`. -/
  | small (ks x : ℕ)
  /-- Blocks that complete a decomposition. -/
  | glue (blocks : List ℕ)
  /-- An earlier window, reached by the packed relabelling `q` and possibly reversal. -/
  | earlier (c i q : ℕ) (rev : Bool)

/-- A window of a certificate, with a move and the reasons for its successors. -/
structure Line where
  /-- The number of vertices. -/
  size : ℕ
  /-- The packed table of arrows. -/
  table : ℕ
  /-- The packed capacities. -/
  caps : ℕ
  /-- The packed separated pairs. -/
  pairs : ℕ
  /-- The move. -/
  move : Move
  /-- The reasons for the successors, in their order. -/
  reasons : List Reason

/-- The window of a line. -/
def Line.state (l : Line) : State where
  size := l.size
  arrows := nibbleAt l.table
  capAt := nibble l.caps
  isApart i j := pairIn l.pairs i j || pairIn l.pairs j i

/-- The check that the packed relabelling `q`, after reversal if `rev`, carries the window `S`
into the window `D` with no less room. -/
noncomputable def State.agreeOK (S D : State) (q : ℕ) (rev : Bool) : Bool :=
  Nat.beq D.size S.size && Nat.blt 0 S.size && Nat.beq (nibble q 0) 0 &&
    allBelow S.size fun a => forceNat (nibble q a) fun sa =>
      Nat.blt sa S.size && Nat.ble (S.capAt sa) (D.capAt a) && !D.isApart a a &&
        allBelow a fun b => forceNat (nibble q b) fun sb =>
          !Nat.beq sa sb &&
            cond rev
              (Nat.beq (Nat.add (D.arrows a b) (S.arrows sa sb))
                (Nat.add (D.arrows b a) (S.arrows sb sa)))
              (Nat.beq (Nat.add (D.arrows a b) (S.arrows sb sa))
                (Nat.add (D.arrows b a) (S.arrows sa sb))) &&
            (!(D.isApart a b || D.isApart b a) || (S.fixedPair sa sb && S.fixedPair sb sa))

/-- The check of one reason, with the table of parts and the windows before it. -/
noncomputable def Reason.check (δ : ℕ) (parts : List (List (ℕ × ℕ))) (known : List (List State)) (S : State) :
    Reason → Bool
  | .part r i sub =>
    match (parts.getD r [])[i]? with
    | some (m, P) => S.matchOK m P sub
    | none => false
  | .small ks x => S.smallOK δ (decodeList ks) x
  | .glue blocks => S.glueOK δ (blocks.map decodeBlock)
  | .earlier c i q rev =>
    match (known.getD c [])[i]? with
    | some D => S.agreeOK D q rev
    | none => false

/-- The check that the successors of a list of windows meet their reasons, one by one. -/
noncomputable def reasonsOK (δ : ℕ) (parts : List (List (ℕ × ℕ))) (known : List (List State))
    (Ss : List State) : List Reason → Bool :=
  List.rec (motive := fun _ => List Reason → Bool) (fun rs => rs.isEmpty)
    (fun S _ next rs => List.rec false (fun r rs _ => r.check δ parts known S && next rs) rs) Ss

/-- The check of a chunk of lines after the windows `known`; `done` holds the windows of the
chunk checked so far. -/
noncomputable def chunkOK (δ : ℕ) (parts : List (List (ℕ × ℕ))) (known : List (List State)) :
    List State → List Line → Bool
  | _, [] => true
  | done, l :: ls =>
    l.state.canMove δ l.move &&
      reasonsOK δ parts (known ++ [done]) (l.state.children δ l.move) l.reasons &&
      chunkOK δ parts known (done ++ [l.state]) ls

/-- No critical matrix has a part of the table. -/
def NoCriticalParts (parts : List (List (ℕ × ℕ))) : Prop :=
  ∀ r ∈ parts, ∀ p ∈ r, NoCriticalPart.{u} p.1 p.2

/-- All the windows of the lists are excluded. -/
def AllExcluded (δ : ℕ) (T : List (List State)) : Prop := ∀ l ∈ T, ∀ S ∈ l, Excluded.{u} δ S

/-- A window that agrees with an excluded one is excluded. -/
theorem excluded_of_agreeOK {δ : ℕ} {S D : State} {q : ℕ} {rev : Bool}
    (hok : S.agreeOK D q rev = true) (hD : Excluded.{u} δ D) : Excluded.{u} δ S := by
  intro V _ _ A v φ L hA h
  simp only [State.agreeOK, forceNat_eq, allBelow_iff, Bool.and_eq_true, blt_iff, ble_iff,
    natBeq_iff, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hsize, hpos⟩, hq0⟩, hrow⟩ := hok
  have hqlt : ∀ a < S.size, nibble q a < S.size := fun a ha => (hrow a ha).1.1.1
  have hqinj : ∀ a < S.size, ∀ b < S.size, nibble q a = nibble q b → a = b := by
    intro a ha b hb e
    have hne : ∀ a < S.size, ∀ b < a, nibble q a ≠ nibble q b := fun a ha b hb => by
      have := ((hrow a ha).2 b hb).1.1
      exact fun e => by simp [e] at this
    rcases lt_trichotomy a b with hab | hab | hab
    exacts [absurd e.symm (hne b hb a hab), hab, absurd e (hne a ha b hab)]
  have hdata : ∀ a < S.size, S.capAt (nibble q a) ≤ D.capAt a ∧ ∀ b < S.size,
      D.entry a b = if rev then -S.entry (nibble q a) (nibble q b)
        else S.entry (nibble q a) (nibble q b) := by
    refine fun a ha => ⟨(hrow a ha).1.1.2, fun b hb => ?_⟩
    have key : ∀ a < S.size, ∀ b < a, D.entry a b = if rev then -S.entry (nibble q a) (nibble q b)
        else S.entry (nibble q a) (nibble q b) := fun a ha b hb => by
      have := ((hrow a ha).2 b hb).1.2
      cases rev <;>
        simp only [cond_true, cond_false, natBeq_iff, Nat.add_eq] at this <;>
        simp only [State.entry, Bool.false_eq_true, if_false, if_true] <;> omega
    rcases lt_trichotomy a b with hab | hab | hab
    · have := key b hb a hab
      rw [D.entry_swap b a, this, S.entry_swap (nibble q b) (nibble q a)]
      cases rev <;> simp
    · subst hab
      cases rev <;> simp [State.entry]
    · exact key a ha b hab
  have hap : ∀ a b, a < S.size → b < S.size → D.isApart a b = true →
      S.fixedPair (nibble q a) (nibble q b) = true := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | hlt | hlt
    · have := ((hrow b hb).2 a hlt).2
      simp only [hab, Bool.or_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact this.2
    · subst hlt
      simp [(hrow a ha).1.2] at hab
    · have := ((hrow a ha).2 b hlt).2
      simp only [hab, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact this.1
  set ψ : ℕ → V := fun a => φ (nibble q a) with hψ
  have hwin : ∀ x, InWindow φ S.size x → InWindow ψ D.size x := by
    rintro x ⟨i, hi, rfl⟩
    have hsub : (Finset.range S.size).image (nibble q) ⊆ Finset.range S.size := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_range.2 (hqlt b (Finset.mem_range.1 hb))
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn fun a ha b hb e =>
        hqinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) e])
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (heq.symm ▸ Finset.mem_range.2 hi)
    exact ⟨a, by have := Finset.mem_range.1 ha; omega, rfl⟩
  -- the fit for the matrix itself, or for its negative
  have key : ∀ (B : Matrix V V ℤ) (M : List (Block V)), Critical δ B v →
      (∀ b ∈ M, b.Valid) → (∀ b ∈ M, v ∉ b.vert) →
      (∀ b ∈ M, ∀ x, b.slots x = 2 → B v x ≠ 0) → (∀ x, slotSum M x = slotSum L x) →
      (∀ a < S.size, ∀ b < S.size,
        B (ψ a) (ψ b) = D.entry a b + blockSum M (ψ a) (ψ b)) →
      (∀ x y, x ≠ v → y ≠ v → ¬ (InWindow φ S.size x ∧ InWindow φ S.size y) →
        B x y = blockSum M x y) →
      (∀ b ∈ M, ∃ c ∈ L, ∀ x ∈ b.vert, x ∈ c.vert) → False := by
    intro B M hB hv hav hdead hsl hin hout hsub
    refine hD V B v ψ M hB ⟨by omega, by simp only [hψ, hq0]; exact h.zero,
      fun a ha b hb e => hqinj a (by omega) b (by omega)
        (h.inj _ (hqlt a (by omega)) _ (hqlt b (by omega)) e),
      hv, hav, hdead, fun x => (hsl x).trans_le (h.slots_le x), fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [hsl]
      exact (h.slots_window _ (hqlt a (by omega))).trans (hdata a (by omega)).1
    · exact fun a ha b hb => hin a (by omega) b (by omega)
    · exact fun x y hx hy hxy => hout x y hx hy fun hh => hxy ⟨hwin x hh.1, hwin y hh.2⟩
    · intro p p' h1 h2 hp
      have hf := hap p p' (by omega) (by omega) hp
      intro b hb hbb
      obtain ⟨c, hc, hcb⟩ := hsub b hb
      simp only [State.fixedPair, Bool.or_eq_true, natBeq_iff] at hf
      rcases hf with (hz | hz) | hz
      · exact h.not_mem (hqlt p (by omega)) hz c hc (hcb _ hbb.1)
      · exact h.not_mem (hqlt p' (by omega)) hz c hc (hcb _ hbb.2)
      · exact h.apart _ _ (hqlt p (by omega)) (hqlt p' (by omega)) hz c hc
          ⟨hcb _ hbb.1, hcb _ hbb.2⟩
  cases rev with
  | false =>
    refine key A L hA h.valid h.avoid h.deadEnd (fun _ => rfl) (fun a ha b hb => ?_) h.outer
      fun b hb => ⟨b, hb, fun _ hx => hx⟩
    rw [(hdata a ha).2 b hb]
    exact h.inner _ (hqlt a ha) _ (hqlt b hb)
  | true =>
    obtain ⟨hsum, hslot⟩ := reverse_list_spec v h.valid
    refine key (-A) (L.map (Block.reverse v)) hA.neg ?_ ?_ ?_ hslot (fun a ha b hb => ?_)
      (fun x y hx hy hxy => ?_) ?_
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact (Block.reverse_spec v (h.valid c hc)).1
    · intro b hb hvb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact h.avoid c hc ((Block.reverse_spec v (h.valid c hc)).2.2.2 _ hvb)
    · intro b hb x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      rw [(Block.reverse_spec v (h.valid c hc)).2.2.1] at hx
      simpa using h.deadEnd c hc x hx
    · rw [(hdata a ha).2 b hb, hsum, Matrix.neg_apply, if_pos rfl,
        h.inner _ (hqlt a ha) _ (hqlt b hb), neg_add]
    · rw [hsum, Matrix.neg_apply, h.outer x y hx hy hxy]
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact ⟨c, hc, (Block.reverse_spec v (h.valid c hc)).2.2.2⟩

/-- A met reason excludes the window. -/
theorem excluded_of_check {δ : ℕ} {parts : List (List (ℕ × ℕ))} (hp : NoCriticalParts.{u} parts)
    {known : List (List State)} (hk : AllExcluded.{u} δ known) {S : State} {r : Reason}
    (hr : r.check δ parts known S = true) : Excluded.{u} δ S := by
  cases r with
  | part r i sub =>
    simp only [Reason.check] at hr
    cases hD : (parts.getD r [])[i]? with
    | none =>
      rw [hD] at hr
      exact absurd hr Bool.false_ne_true
    | some D =>
      rw [hD] at hr
      refine excluded_of_matchOK (hp (parts.getD r []) ?_ D (List.mem_of_getElem? hD)) hr
      by_cases hc : r < parts.length
      · rw [List.getD_eq_getElem _ _ hc]
        exact List.getElem_mem _
      · rw [List.getD_eq_default _ _ (by omega)] at hD
        simp at hD
  | small ks x =>
    simp only [Reason.check] at hr
    exact excluded_of_smallOK hr
  | glue blocks =>
    simp only [Reason.check] at hr
    exact excluded_of_glueOK hr
  | earlier c i q rev =>
    simp only [Reason.check] at hr
    cases hD : (known.getD c [])[i]? with
    | none =>
      rw [hD] at hr
      exact absurd hr Bool.false_ne_true
    | some D =>
      rw [hD] at hr
      refine excluded_of_agreeOK hr (hk (known.getD c []) ?_ D (List.mem_of_getElem? hD))
      by_cases hc : c < known.length
      · rw [List.getD_eq_getElem _ _ hc]
        exact List.getElem_mem _
      · rw [List.getD_eq_default _ _ (by omega)] at hD
        simp at hD

/-- Successors with their reasons are excluded. -/
theorem excluded_of_reasonsOK {δ : ℕ} {parts : List (List (ℕ × ℕ))}
    (hp : NoCriticalParts.{u} parts) {known : List (List State)}
    (hk : AllExcluded.{u} δ known) :
    ∀ {Ss : List State} {rs : List Reason}, reasonsOK δ parts known Ss rs = true →
      ∀ S ∈ Ss, Excluded.{u} δ S
  | [], _, _, S, hS => absurd hS (by simp)
  | S₀ :: Ss, [], h, _, _ => absurd h (by simp [reasonsOK])
  | S₀ :: Ss, r :: rs, h, S, hS => by
    simp only [reasonsOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hS with rfl | hS
    · exact excluded_of_check hp hk h.1
    · exact excluded_of_reasonsOK hp hk h.2 S hS

/-- A checked chunk after excluded windows gives excluded windows. -/
theorem allExcluded_of_chunkOK {δ : ℕ} {parts : List (List (ℕ × ℕ))}
    (hp : NoCriticalParts.{u} parts) {known : List (List State)}
    (hk : AllExcluded.{u} δ known) {ls : List Line} (h : chunkOK δ parts known [] ls = true) :
    AllExcluded.{u} δ (known ++ [ls.map Line.state]) := by
  have key : ∀ (ls : List Line) (done : List State), (∀ S ∈ done, Excluded.{u} δ S) →
      chunkOK δ parts known done ls = true → ∀ S ∈ ls.map Line.state, Excluded.{u} δ S := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      intro done hdone h
      simp only [chunkOK, Bool.and_eq_true] at h
      obtain ⟨⟨hm, hr⟩, hrest⟩ := h
      have hknown : AllExcluded.{u} δ (known ++ [done]) := fun m hm' => by
        rcases List.mem_append.1 hm' with hm' | hm'
        · exact hk m hm'
        · rw [List.mem_singleton] at hm'
          exact hm' ▸ hdone
      have hl : Excluded.{u} δ l.state := excluded_of_children hm (excluded_of_reasonsOK hp hknown hr)
      intro S hS
      rcases List.mem_cons.1 hS with rfl | hS
      · exact hl
      · refine ih (done ++ [l.state]) (fun T hT => ?_) hrest S hS
        rcases List.mem_append.1 hT with hT | hT
        · exact hdone T hT
        · rw [List.mem_singleton] at hT
          exact hT ▸ hl
  intro m hm
  rcases List.mem_append.1 hm with hm | hm
  · exact hk m hm
  · rw [List.mem_singleton] at hm
    exact hm ▸ key ls [] (by simp) h

/-- A certificate that ends with the window of the vertex alone reaches the starting window. -/
theorem start_mem_of_getLast? {ls : List Line}
    (h : (ls.getLast?.map fun l => (l.size, l.table, l.caps, l.pairs)) = some (1, 0, 0, 0)) :
    State.start ∈ ls.map Line.state := by
  cases hl : ls.getLast? with
  | none => simp [hl] at h
  | some l =>
    simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine List.mem_map.2 ⟨l, List.mem_of_getLast? hl, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp [Line.state, State.start, h1, h2, h3, h4, funext_iff, nibbleAt, nibble, pairIn,
      Bool.eq_false_iff]

end Cluster.Quiv
