/-
A step of the scan of a sliced word keeps its state well formed.
-/
import Canon.Lemmas.Diagram.SlicedScan
import Mathlib.Data.List.Nodup

/-!
# A step of the scan keeps its state well formed

Reading one elementary piece keeps the state of the scan well formed in the sense of
`Diagram.Sliced.ScanOK`: the places of the lower boundary are exactly the ends of the arcs, each
once, and the crossing events carry numbers below the number of crossings read so far.
-/

namespace Diagram

namespace Sliced

/-- Crossing events with numbers below `m` have numbers below any `n ≥ m`. -/
theorem EventsBelow.mono {m n : ℕ} (h : m ≤ n) {evs : List Event} (he : EventsBelow m evs) :
    EventsBelow n evs :=
  fun ev hev hc => lt_of_lt_of_le (he ev hev hc) h

/-- The events of a concatenation. -/
theorem eventsBelow_append {cnt : ℕ} {l l' : List Event} :
    EventsBelow cnt (l ++ l') ↔ EventsBelow cnt l ∧ EventsBelow cnt l' := by
  unfold EventsBelow
  simp only [List.mem_append]
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (Or.inl hev), fun ev hev => h ev (Or.inr hev)⟩
  · rintro ⟨h1, h2⟩ ev (hev | hev)
    · exact h1 ev hev
    · exact h2 ev hev

/-- The empty list of events. -/
theorem eventsBelow_nil (cnt : ℕ) : EventsBelow cnt [] := fun _ hev => absurd hev (by simp)

/-- One event of a piece that is not a crossing. -/
theorem eventsBelow_singleton_of_isCross_eq_false {cnt : ℕ} {ev : Event}
    (h : ev.2.1.isCross = false) : EventsBelow cnt [ev] := by
  intro ev' hev' hc
  rw [List.mem_singleton] at hev'
  subst hev'
  rw [h] at hc
  exact absurd hc (by simp)

/-- One event with a number below `cnt`. -/
theorem eventsBelow_singleton_of_lt {cnt : ℕ} {ev : Event} (h : ev.2.2.2 < cnt) :
    EventsBelow cnt [ev] := by
  intro ev' hev' _
  rw [List.mem_singleton] at hev'
  subst hev'
  exact h

/-- Turning an arc keeps its events. -/
theorem eventsBelow_orient {cnt : ℕ} (b : ℕ) {c : Arc}
    (h : EventsBelow cnt c.2.2.1 ∧ EventsBelow cnt c.2.2.2) :
    EventsBelow cnt (Arc.orient b c).2.2.1 ∧ EventsBelow cnt (Arc.orient b c).2.2.2 := by
  unfold Arc.orient
  split_ifs
  · exact ⟨h.2, h.1⟩
  · exact h

/-- Reading a vertical strand keeps the state well formed. -/
theorem scanOK_pieceStep_id (i a b : ℕ) (st : ScanState) (N : ℕ) (hst : ScanOK st N) :
    ScanOK (pieceStep i a b Elementary.id st) N := by
  obtain ⟨hnd, hmem, harcs, hloops⟩ := hst
  refine ⟨?_, ?_, ?_, hloops⟩
  · show (arcEnds (st.1.map _)).Nodup
    rw [arcEnds_map_thread, List.map_id']
    exact hnd
  · intro x
    show x ∈ arcEnds (st.1.map _) ↔ _
    rw [arcEnds_map_thread, List.map_id']
    exact hmem x
  · intro c hc
    change c ∈ st.1.map _ at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have h0 := harcs c₀ hc₀
    have key : ∀ (g : ℕ × Bool × ℕ) (x : ℕ), EventsBelow st.2.2
        (if x = b then [((g, Elementary.id, 0, st.2.2) : Event)] else []) := by
      intro g x
      split_ifs
      · exact eventsBelow_singleton_of_isCross_eq_false rfl
      · exact eventsBelow_nil _
    exact ⟨eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨key _ _, h0.1⟩, key _ _⟩,
      eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨key _ _, h0.2⟩, key _ _⟩⟩

/-- Reading a crossing keeps the state well formed. -/
theorem scanOK_pieceStep_cross (i a b : ℕ) (e : Elementary) (he : e.isCross = true)
    (st : ScanState) (r : ℕ) (hst : ScanOK st (b + 2 + r)) :
    ScanOK (pieceStep i a b e st) (b + 2 + r) := by
  obtain ⟨hnd, hmem, harcs, hloops⟩ := hst
  have hσ : Function.Injective fun x : ℕ =>
      if x = b then b + 1 else if x = b + 1 then b else x := by
    intro x y h
    simp only at h
    split_ifs at h <;> omega
  have hstep : pieceStep i a b e st =
      (st.1.map (Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
        (fun x => if x = b then [((i, true, a), e, 0, st.2.2)]
          else if x = b + 1 then [((i, true, a + 1), e, 1, st.2.2)] else [])
        (fun x => if x = b then [((i, false, b + 1), e, 1, st.2.2)]
          else if x = b + 1 then [((i, false, b), e, 0, st.2.2)] else [])),
      st.2.1, st.2.2 + 1) := by
    cases e <;> first | rfl | exact absurd he (by decide)
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (arcEnds (st.1.map _)).Nodup
    rw [arcEnds_map_thread]
    exact List.Nodup.map hσ hnd
  · intro x
    show x ∈ arcEnds (st.1.map _) ↔ _
    rw [arcEnds_map_thread, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := (hmem y).1 hy
      split_ifs <;> omega
    · intro hx
      refine ⟨if x = b then b + 1 else if x = b + 1 then b else x, (hmem _).2 ?_, ?_⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
  · intro c hc
    change c ∈ st.1.map _ at hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have h0 := harcs c₀ hc₀
    have h1 : EventsBelow (st.2.2 + 1) c₀.2.2.1 := h0.1.mono (Nat.le_succ _)
    have h2 : EventsBelow (st.2.2 + 1) c₀.2.2.2 := h0.2.mono (Nat.le_succ _)
    have key : ∀ (g g' : ℕ × Bool × ℕ) (m m' x : ℕ), EventsBelow (st.2.2 + 1)
        (if x = b then [((g, e, m, st.2.2) : Event)]
          else if x = b + 1 then [((g', e, m', st.2.2) : Event)] else []) := by
      intro g g' m m' x
      split_ifs
      · exact eventsBelow_singleton_of_lt (Nat.lt_succ_self _)
      · exact eventsBelow_singleton_of_lt (Nat.lt_succ_self _)
      · exact eventsBelow_nil _
    exact ⟨eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨key _ _ _ _ _, h1⟩, key _ _ _ _ _⟩,
      eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨key _ _ _ _ _, h2⟩, key _ _ _ _ _⟩⟩
  · intro L hL
    have h0 := hloops L hL
    exact ⟨h0.1.mono (Nat.le_succ _), h0.2.mono (Nat.le_succ _)⟩

/-- Reading a maximum keeps the state well formed. -/
theorem scanOK_pieceStep_max (i a b : ℕ) (st : ScanState) (r : ℕ) (hst : ScanOK st (b + r)) :
    ScanOK (pieceStep i a b Elementary.max st) (b + 2 + r) := by
  obtain ⟨hnd, hmem, harcs, hloops⟩ := hst
  have hτ : Function.Injective fun x : ℕ => if b ≤ x then x + 2 else x := by
    intro x y h
    simp only at h
    split_ifs at h <;> omega
  have hends : arcEnds (pieceStep i a b Elementary.max st).1 =
      (arcEnds st.1).map (fun x : ℕ => if b ≤ x then x + 2 else x) ++ [b, b + 1] := by
    show arcEnds (st.1.map _ ++ [_]) = _
    rw [arcEnds_append, arcEnds_map_move]
    rfl
  refine ⟨?_, ?_, ?_, hloops⟩
  · rw [hends, List.nodup_append]
    refine ⟨List.Nodup.map hτ hnd, by simp, ?_⟩
    intro x hx y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    split_ifs <;> omega
  · intro x
    rw [hends, List.mem_append, List.mem_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨y, hy, rfl⟩ | h | h)
      · have := (hmem y).1 hy
        split_ifs <;> omega
      · omega
      · omega
    · intro hx
      by_cases h1 : x < b
      · exact Or.inl ⟨x, (hmem x).2 (by omega), by split_ifs <;> omega⟩
      · by_cases h2 : x = b
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : x = b + 1
          · exact Or.inr (Or.inr h3)
          · exact Or.inl ⟨x - 2, (hmem _).2 (by omega), by split_ifs <;> omega⟩
  · intro c hc
    change c ∈ st.1.map _ ++ [_] at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact harcs c₀ hc₀
    · rw [List.mem_singleton] at hc
      subst hc
      exact ⟨eventsBelow_singleton_of_isCross_eq_false rfl,
        eventsBelow_singleton_of_isCross_eq_false rfl⟩

/-- Removing the two places `b` and `b + 1` from a list of places that lists every place below
`N` once. -/
theorem places_nodup_of_perm_cons_cons {b N : ℕ} {L E : List ℕ}
    (hp : L.Perm (b :: (b + 1) :: E)) (hnd : L.Nodup) (hmem : ∀ x, x ∈ L ↔ x < N) :
    E.Nodup ∧ ∀ x, x ∈ E ↔ x < N ∧ x ≠ b ∧ x ≠ b + 1 := by
  have h1 : (b :: (b + 1) :: E).Nodup := hp.nodup_iff.1 hnd
  rw [List.nodup_cons, List.nodup_cons] at h1
  obtain ⟨hb, hb1, hE⟩ := h1
  refine ⟨hE, fun x => ⟨fun hx => ⟨(hmem x).1 (hp.mem_iff.2 ?_), ?_, ?_⟩, fun hx => ?_⟩⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  · rintro rfl
    exact hb (List.mem_cons_of_mem _ hx)
  · rintro rfl
    exact hb1 hx
  · have h2 := hp.mem_iff.1 ((hmem x).2 hx.1)
    rw [List.mem_cons, List.mem_cons] at h2
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 hx.2.1
    · exact absurd h2 hx.2.2
    · exact h2

/-- Closing the gap left by the two places `b` and `b + 1`: the places to the right move two
steps to the left, and the places below `N - 2` are again listed once each. -/
theorem places_nodup_map_sub_two {b r : ℕ} {E : List ℕ} (hnd : E.Nodup)
    (hmem : ∀ x, x ∈ E ↔ x < b + 2 + r ∧ x ≠ b ∧ x ≠ b + 1) :
    (E.map fun x => if b < x then x - 2 else x).Nodup ∧
      ∀ z, z ∈ E.map (fun x => if b < x then x - 2 else x) ↔ z < b + r := by
  refine ⟨List.Nodup.map_on ?_ hnd, fun z => ?_⟩
  · intro x hx y hy h
    have hx' := (hmem x).1 hx
    have hy' := (hmem y).1 hy
    split_ifs at h <;> omega
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (hmem x).1 hx
      split_ifs <;> omega
    · intro hz
      by_cases h1 : z < b
      · exact ⟨z, (hmem z).2 (by omega), by split_ifs <;> omega⟩
      · exact ⟨z + 2, (hmem _).2 (by omega), by split_ifs <;> omega⟩

/-- Reading a minimum keeps the state well formed. -/
theorem scanOK_pieceStep_min (i a b : ℕ) (st : ScanState) (r : ℕ)
    (hst : ScanOK st (b + 2 + r)) : ScanOK (pieceStep i a b Elementary.min st) (b + r) := by
  obtain ⟨hnd, hmem, harcs, hloops⟩ := hst
  have hb : b ∈ arcEnds st.1 := (hmem b).2 (by omega)
  have hb1 : b + 1 ∈ arcEnds st.1 := (hmem (b + 1)).2 (by omega)
  have horient : ∀ c ∈ st.1.map (Arc.orient b),
      EventsBelow st.2.2 c.2.2.1 ∧ EventsBelow st.2.2 c.2.2.2 := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact eventsBelow_orient b (harcs c₀ hc₀)
  have hperm := arcEnds_map_orient b st.1
  have hL : EventsBelow st.2.2 [(((i, true, a), Elementary.min, 0, st.2.2) : Event)] :=
    eventsBelow_singleton_of_isCross_eq_false rfl
  have hR : EventsBelow st.2.2 [(((i, true, a + 1), Elementary.min, 1, st.2.2) : Event)] :=
    eventsBelow_singleton_of_isCross_eq_false rfl
  show ScanOK (joinStep b _ _ st) _
  rcases joinStep_cases b ((i, true, a), Elementary.min, 0, st.2.2)
    ((i, true, a + 1), Elementary.min, 1, st.2.2) st hnd hb hb1 with
    ⟨α, rest, hp, hα1, hα2, heq⟩ | ⟨α, β, rest, hp, hα2, hβ1, -, heq⟩
  · rw [heq]
    have hp' : (arcEnds st.1).Perm (b :: (b + 1) :: arcEnds rest) := by
      have h1 := (arcEnds_perm hp).symm.trans hperm
      rw [arcEnds_cons, hα1, hα2] at h1
      exact h1.symm.trans (List.Perm.swap _ _ _)
    obtain ⟨hE, hEmem⟩ := places_nodup_of_perm_cons_cons hp' hnd hmem
    obtain ⟨h1, h2⟩ := places_nodup_map_sub_two hE hEmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (arcEnds (rest.map _)).Nodup
      rw [arcEnds_map_move]
      exact h1
    · intro x
      show x ∈ arcEnds (rest.map _) ↔ _
      rw [arcEnds_map_move]
      exact h2 x
    · intro c hc
      change c ∈ rest.map _ at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact horient c₀ (hp.mem_iff.2 (List.mem_cons_of_mem _ hc₀))
    · intro L hLmem
      change L ∈ _ :: st.2.1 at hLmem
      rcases List.mem_cons.1 hLmem with rfl | hLmem
      · have h0 := horient α (hp.mem_iff.2 List.mem_cons_self)
        exact ⟨eventsBelow_append.2 ⟨h0.1, hL⟩, eventsBelow_append.2 ⟨h0.2, hR⟩⟩
      · exact hloops L hLmem
  · rw [heq]
    have hp' : (arcEnds st.1).Perm (b :: (b + 1) :: α.1 :: β.2.1 :: arcEnds rest) := by
      have h1 := (arcEnds_perm hp).symm.trans hperm
      rw [arcEnds_cons, arcEnds_cons, hα2, hβ1] at h1
      refine h1.symm.trans ?_
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    obtain ⟨hE, hEmem⟩ := places_nodup_of_perm_cons_cons hp' hnd hmem
    obtain ⟨h1, h2⟩ := places_nodup_map_sub_two hE hEmem
    have h0α := horient α (hp.mem_iff.2 List.mem_cons_self)
    have h0β := horient β (hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨?_, ?_, ?_, hloops⟩
    · show (arcEnds (List.map _ (_ :: rest))).Nodup
      rw [arcEnds_map_move]
      exact h1
    · intro x
      show x ∈ arcEnds (List.map _ (_ :: rest)) ↔ _
      rw [arcEnds_map_move]
      exact h2 x
    · intro c hc
      change c ∈ List.map _ (_ :: rest) at hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_cons.1 hc₀ with rfl | hc₀
      · exact ⟨eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨h0α.1, hL⟩, h0β.1⟩,
          eventsBelow_append.2 ⟨eventsBelow_append.2 ⟨h0β.2, hR⟩, h0α.2⟩⟩
      · exact horient c₀
          (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc₀)))

/-- Reading one piece keeps the state well formed. Before the step the boundary has
`b + e.ends true + r` places: the `b` lower ends already read in this row, the upper ends of the
piece, and `r` further places. After it the boundary has `b + e.ends false + r` places. -/
theorem scanOK_pieceStep (i a b : ℕ) (e : Elementary) (st : ScanState) (r : ℕ)
    (hst : ScanOK st (b + e.ends true + r)) :
    ScanOK (pieceStep i a b e st) (b + e.ends false + r) := by
  cases e with
  | id => exact scanOK_pieceStep_id i a b st _ hst
  | crossPos => exact scanOK_pieceStep_cross i a b _ rfl st r hst
  | crossNeg => exact scanOK_pieceStep_cross i a b _ rfl st r hst
  | max => exact scanOK_pieceStep_max i a b st r hst
  | min => exact scanOK_pieceStep_min i a b st r hst

end Sliced

end Diagram
