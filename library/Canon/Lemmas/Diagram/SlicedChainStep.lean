/-
Reading one piece keeps the invariant of the scan of a sliced diagram.
-/
import Canon.Lemmas.Diagram.SlicedChain

/-!
# One step of the scan keeps its invariant

The scan of a sliced word (`Diagram.Sliced.scan`) reads the word piece by piece
(`Diagram.Sliced.pieceStep`).  This file proves that every such step keeps the invariant
`Diagram.Sliced.ChainInv` of the scan: after the step the lists of events of the arcs still follow
the strands of the word between the places of the boundary of the part read so far.

A vertical strand and a crossing prolong the arcs that end at their upper ends by one event in
each direction; a maximum adds an arc with one event in each direction; a minimum joins two arc
ends, through one event in each direction, and either closes a component or makes one arc out
of two.

## Main definitions

* `Diagram.Sliced.PathFrom`: a list of events that follows a strand from one entrance on to
  another one; `Diagram.Sliced.PathOK` is the case of entrances on the boundary.
* `Diagram.Sliced.PathLink`: the same, where the list may be empty.

## Main results

* `Diagram.Sliced.PathFrom.append`: paths along a strand compose.
* `Diagram.Sliced.chainInv_thread`: a step that threads the arcs through the strands of a piece
  keeps the invariant.
* `Diagram.Sliced.chainInv_pieceStep`: reading any piece keeps the invariant.
-/

namespace Diagram

namespace Sliced

variable {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary} {e : Elementary}

/-- The events `F` follow a strand of the word `w` that is entered at `u` and that, after the
last event, goes on to the entrance `d`. -/
def PathFrom (w : List (List Elementary)) (u d : ℕ × Bool × ℕ) (F : List Event) : Prop :=
  (∃ ev, F.head? = some ev ∧ ev.1 = u) ∧ (∃ ev, F.getLast? = some ev ∧ next w ev.1 = d) ∧
    List.IsChain (fun ev ev' : Event => next w ev.1 = ev'.1) F ∧ ∀ ev ∈ F, EventAt w ev

/-- A piece of a strand that may be empty: either no event and `u = d`, or events that follow
the strand from the entrance `u` on to the entrance `d`. -/
def PathLink (w : List (List Elementary)) (u d : ℕ × Bool × ℕ) (E : List Event) : Prop :=
  (E = [] ∧ u = d) ∨ PathFrom w u d E

/-- An event that records a piece of the word is a path from its entrance on to the next
entrance of its strand. -/
theorem PathFrom.singleton {ev : Event} (h : EventAt w ev) :
    PathFrom w ev.1 (next w ev.1) [ev] :=
  ⟨⟨ev, rfl, rfl⟩, ⟨ev, rfl, rfl⟩, List.isChain_singleton _, fun ev' hev' => by
    rw [List.mem_singleton.1 hev']; exact h⟩

/-- Paths along a strand compose: a path from `u` on to `d` followed by a path from `d` on to
`d'` is a path from `u` on to `d'`. -/
theorem PathFrom.append {u d d' : ℕ × Bool × ℕ} {F G : List Event} (h₁ : PathFrom w u d F)
    (h₂ : PathFrom w d d' G) : PathFrom w u d' (F ++ G) := by
  obtain ⟨⟨ev₁, hev₁, hu⟩, ⟨ev₂, hev₂, hd⟩, hc₁, ha₁⟩ := h₁
  obtain ⟨⟨ev₃, hev₃, hu'⟩, ⟨ev₄, hev₄, hd'⟩, hc₂, ha₂⟩ := h₂
  refine ⟨⟨ev₁, ?_, hu⟩, ⟨ev₄, ?_, hd'⟩, ?_, ?_⟩
  · rw [List.head?_append, hev₁]; rfl
  · rw [List.getLast?_append, hev₄]; rfl
  · refine hc₁.append hc₂ fun x hx y hy => ?_
    rw [hev₂] at hx
    rw [hev₃] at hy
    cases Option.mem_some_iff.1 hx
    cases Option.mem_some_iff.1 hy
    rw [hd, hu']
  · intro ev hev
    rcases List.mem_append.1 hev with h | h
    · exact ha₁ ev h
    · exact ha₂ ev h

/-- A path may be prolonged at its end by a piece of strand that may be empty. -/
theorem PathFrom.append_link {u d d' : ℕ × Bool × ℕ} {F E : List Event} (h₁ : PathFrom w u d F)
    (h₂ : PathLink w d d' E) : PathFrom w u d' (F ++ E) := by
  rcases h₂ with ⟨rfl, rfl⟩ | h₂
  · rwa [List.append_nil]
  · exact h₁.append h₂

/-- A path may be prolonged at its start by a piece of strand that may be empty. -/
theorem PathFrom.link_append {u u' d : ℕ × Bool × ℕ} {F E : List Event} (h₁ : PathLink w u' u E)
    (h₂ : PathFrom w u d F) : PathFrom w u' d (E ++ F) := by
  rcases h₁ with ⟨rfl, rfl⟩ | h₁
  · rwa [List.nil_append]
  · exact h₁.append h₂

/-- The event at the end number `loc` of the side `side` of the piece `e` of a row
`s₁ ++ e :: s₂` records that piece. -/
theorem eventAt_piece (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) {cnt : ℕ} (hcnt : cnt = crossingsBefore w i s₁) :
    EventAt w ((i, side, simpleEnds s₁ side + loc), e, loc, cnt) :=
  ⟨s₁, s₂, hrow, rfl, hloc, fun _ => hcnt⟩

/-- The strand entered at an end of the piece `e` of a row `s₁ ++ e :: s₂` goes on into the
neighbouring row at the other end of the strand of `e`. -/
theorem next_piece (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) :
    next w (i, side, simpleEnds s₁ side + loc) =
      cross (i, (e.through (side, loc)).1,
        simpleEnds s₁ (e.through (side, loc)).1 + (e.through (side, loc)).2) := by
  rw [next, exit_eq w i s₁ s₂ e hrow side loc hloc]

/-- One event of the piece `e` of a row `s₁ ++ e :: s₂`, as a path. -/
theorem pathFrom_piece (hrow : w[i]? = some (s₁ ++ e :: s₂)) (side : Bool) (loc : ℕ)
    (hloc : loc < e.ends side) {cnt : ℕ} (hcnt : cnt = crossingsBefore w i s₁) :
    PathFrom w (i, side, simpleEnds s₁ side + loc)
      (cross (i, (e.through (side, loc)).1,
        simpleEnds s₁ (e.through (side, loc)).1 + (e.through (side, loc)).2))
      [((i, side, simpleEnds s₁ side + loc), e, loc, cnt)] := by
  have h := PathFrom.singleton (eventAt_piece hrow side loc hloc hcnt)
  rwa [next_piece hrow side loc hloc] at h

/-- The number of ends of a row with one more piece at its right end. -/
theorem simpleEnds_append_singleton (s : List Elementary) (e : Elementary) (side : Bool) :
    simpleEnds (s ++ [e]) side = simpleEnds s side + e.ends side := by
  simp [simpleEnds]

/-- The number of crossings read grows by one when a crossing is read. -/
theorem crossingsBefore_append_singleton (w : List (List Elementary)) (i : ℕ)
    (s : List Elementary) (e : Elementary) :
    crossingsBefore w i (s ++ [e]) = crossingsBefore w i s + if e.isCross then 1 else 0 := by
  simp [crossingsBefore, List.countP_append, List.countP_singleton, Nat.add_assoc]

/-- The invariant after one more piece, from its five parts. -/
theorem ChainInv.of_step {st : ScanState}
    (h1 : st.2.2 = crossingsBefore w i s₁ + if e.isCross then 1 else 0)
    (h2 : ∀ c ∈ st.1,
      ArcOK w i (simpleEnds s₁ true + e.ends true) (simpleEnds s₁ false + e.ends false) c)
    (h3 : ∀ c ∈ st.1, c.2.2.1.length = c.2.2.2.length) (h4 : ∀ L ∈ st.2.1, L.1 ≠ [])
    (h5 : scanCount st = numStrands (w.take i) +
      (s₁.map fun e => if e.isCross then 2 else 1).sum + if e.isCross then 2 else 1) :
    ChainInv w i (s₁ ++ [e]) st := by
  refine ⟨?_, ?_, h3, h4, ?_⟩
  · rw [crossingsBefore_append_singleton]
    exact h1
  · rw [simpleEnds_append_singleton, simpleEnds_append_singleton]
    exact h2
  · rw [h5, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.add_assoc]

/-- Exchanging the two ends of an arc exchanges its two paths. -/
theorem ArcOK.swap {a b : ℕ} {c : Arc} (h : ArcOK w i a b c) : ArcOK w i a b c.swap :=
  ⟨h.2, h.1⟩

/-- Turning an arc keeps its two lists of events paths along its strand. -/
theorem ArcOK.orient {a b : ℕ} {c : Arc} (h : ArcOK w i a b c) (x : ℕ) :
    ArcOK w i a b (Arc.orient x c) := by
  unfold Arc.orient
  split_ifs
  · exact h.swap
  · exact h

/-- An arc with as many events in one direction as in the other keeps these numbers when it is
turned. -/
theorem Arc.length_orient {c : Arc} (h : c.2.2.1.length = c.2.2.2.length) (x : ℕ) :
    (Arc.orient x c).2.2.1.length = c.2.2.1.length ∧
      (Arc.orient x c).2.2.2.length = c.2.2.1.length := by
  unfold Arc.orient
  split_ifs
  · exact ⟨h.symm, rfl⟩
  · exact ⟨rfl, h.symm⟩

/-- Threading an arc through the strands of a piece keeps it a pair of paths, when the strands
attached at its two ends are links between the old and the new boundary. -/
theorem ArcOK.thread {a b a' b' : ℕ} {σ : ℕ → ℕ} {eT eB : ℕ → List Event} {c : Arc}
    (h : ArcOK w i a b c)
    (hB : ∀ x, PathLink w (upEnt i a' b' (σ x)) (upEnt i a b x) (eB x))
    (hT : ∀ x, PathLink w (downEnt i a b x) (downEnt i a' b' (σ x)) (eT x)) :
    ArcOK w i a' b' (Arc.thread σ eT eB c) :=
  ⟨(PathFrom.link_append (hB c.1) h.1).append_link (hT c.2.1),
    (PathFrom.link_append (hB c.2.1) h.2).append_link (hT c.1)⟩

/-- Reading a maximum moves the places to its right two steps to the right and keeps their
upward entrances. -/
theorem upEnt_max (i a b x : ℕ) :
    upEnt i a (b + 2) (if b ≤ x then x + 2 else x) = upEnt i a b x := by
  unfold upEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a maximum moves the places to its right two steps to the right and keeps their
downward entrances. -/
theorem downEnt_max (i a b x : ℕ) :
    downEnt i a (b + 2) (if b ≤ x then x + 2 else x) = downEnt i a b x := by
  unfold downEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a minimum moves the places to its right two steps to the left and keeps their
upward entrances. -/
theorem upEnt_min (i a b : ℕ) {x : ℕ} (h1 : x ≠ b) (h2 : x ≠ b + 1) :
    upEnt i (a + 2) b (if b < x then x - 2 else x) = upEnt i a b x := by
  unfold upEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a minimum moves the places to its right two steps to the left and keeps their
downward entrances. -/
theorem downEnt_min (i a b : ℕ) {x : ℕ} (h1 : x ≠ b) (h2 : x ≠ b + 1) :
    downEnt i (a + 2) b (if b < x then x - 2 else x) = downEnt i a b x := by
  unfold downEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- An arc stays a pair of paths when a maximum is read and its ends are moved. -/
theorem ArcOK.move_max {a b : ℕ} {c : Arc} (h : ArcOK w i a b c) :
    ArcOK w i a (b + 2) (Arc.move (fun x => if b ≤ x then x + 2 else x) c) := by
  unfold ArcOK PathOK Arc.move
  simp only [upEnt_max, downEnt_max]
  exact h

/-- An arc that does not end at the two upper ends of a minimum stays a pair of paths when the
minimum is read and its ends are moved. -/
theorem ArcOK.move_min {a b : ℕ} {c : Arc} (h : ArcOK w i a b c) (h1 : c.1 ≠ b)
    (h2 : c.1 ≠ b + 1) (h3 : c.2.1 ≠ b) (h4 : c.2.1 ≠ b + 1) :
    ArcOK w i (a + 2) b (Arc.move (fun x => if b < x then x - 2 else x) c) := by
  unfold ArcOK PathOK Arc.move
  simp only [upEnt_min i a b h1 h2, downEnt_min i a b h1 h2, upEnt_min i a b h3 h4,
    downEnt_min i a b h3 h4]
  exact h

/-- A strand that goes up from a place to the left of the piece being read enters the row `i`
from below. -/
theorem upEnt_of_lt (i a b : ℕ) {x : ℕ} (h : x < b) : upEnt i a b x = (i, false, x) :=
  if_pos h

/-- A strand that goes up from a place not yet passed by the reading enters the row above
from below. -/
theorem upEnt_of_le (i a b : ℕ) {x : ℕ} (h : b ≤ x) :
    upEnt i a b x = (i - 1, false, a + (x - b)) :=
  if_neg (Nat.not_lt.2 h)

/-- A strand that goes down from a place to the left of the piece being read enters the row
below from above. -/
theorem downEnt_of_lt (i a b : ℕ) {x : ℕ} (h : x < b) : downEnt i a b x = (i + 1, true, x) :=
  if_pos h

/-- A strand that goes down from a place not yet passed by the reading enters the row `i`
from above. -/
theorem downEnt_of_le (i a b : ℕ) {x : ℕ} (h : b ≤ x) :
    downEnt i a b x = (i, true, a + (x - b)) :=
  if_neg (Nat.not_lt.2 h)

/-- Reading a piece with one upper and one lower end does not change the upward entrances at
the other places. -/
theorem upEnt_add_one (i a b : ℕ) {x : ℕ} (hx : x ≠ b) :
    upEnt i (a + 1) (b + 1) x = upEnt i a b x := by
  unfold upEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a piece with one upper and one lower end does not change the downward entrances
at the other places. -/
theorem downEnt_add_one (i a b : ℕ) {x : ℕ} (hx : x ≠ b) :
    downEnt i (a + 1) (b + 1) x = downEnt i a b x := by
  unfold downEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a piece with two upper and two lower ends does not change the upward entrances at
the other places. -/
theorem upEnt_add_two (i a b : ℕ) {x : ℕ} (h1 : x ≠ b) (h2 : x ≠ b + 1) :
    upEnt i (a + 2) (b + 2) x = upEnt i a b x := by
  unfold upEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Reading a piece with two upper and two lower ends does not change the downward entrances
at the other places. -/
theorem downEnt_add_two (i a b : ℕ) {x : ℕ} (h1 : x ≠ b) (h2 : x ≠ b + 1) :
    downEnt i (a + 2) (b + 2) x = downEnt i a b x := by
  unfold downEnt
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq, true_and]; omega)

/-- Counting the occurrences of a number in a list by a sum of indicators. -/
theorem sum_map_ite_eq_count (l : List ℕ) (b : ℕ) :
    (l.map fun x => if x = b then 1 else 0).sum = l.count b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases hx : x = b <;> simp [hx, Nat.add_comm]

/-- Threading arcs through a piece adds to the number of their events, in one direction, one
event for every arc end at which a strand of the piece is attached. -/
theorem sum_length_thread (σ : ℕ → ℕ) {eT eB : ℕ → List Event} {g : ℕ → ℕ}
    (hB : ∀ x, (eB x).length = g x) (hT : ∀ x, (eT x).length = g x) (arcs : List Arc) :
    ((arcs.map (Arc.thread σ eT eB)).map fun c => c.2.2.1.length).sum =
      (arcs.map fun c => c.2.2.1.length).sum + ((arcEnds arcs).map g).sum := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      arcEnds_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    simp only [Arc.thread, List.length_append, hB, hT]
    omega

/-- Reading a piece that threads the arcs through its strands keeps the invariant of the scan. -/
theorem chainInv_thread {st : ScanState} {σ : ℕ → ℕ} {eT eB : ℕ → List Event} {g : ℕ → ℕ}
    {a' b' : ℕ} (ha' : simpleEnds s₁ true + e.ends true = a')
    (hb' : simpleEnds s₁ false + e.ends false = b') (h : ChainInv w i s₁ st)
    (hB : ∀ x, PathLink w (upEnt i a' b' (σ x))
      (upEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) x) (eB x))
    (hT : ∀ x, PathLink w (downEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) x)
      (downEnt i a' b' (σ x)) (eT x))
    (hgB : ∀ x, (eB x).length = g x) (hgT : ∀ x, (eT x).length = g x)
    (hg : ((arcEnds st.1).map g).sum = if e.isCross then 2 else 1) {cnt' : ℕ}
    (hcnt' : cnt' = st.2.2 + if e.isCross then 1 else 0) :
    ChainInv w i (s₁ ++ [e]) (st.1.map (Arc.thread σ eT eB), st.2.1, cnt') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst ha' hb' hcnt'
  refine ChainInv.of_step ?_ ?_ ?_ h4 ?_
  · exact congrArg (· + _) h1
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact (h2 c₀ hc₀).thread hB hT
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have := h3 c₀ hc₀
    simp only [Arc.thread, List.length_append, hgB, hgT]
    omega
  · unfold scanCount at h5
    show ((st.1.map (Arc.thread σ eT eB)).map fun c => c.2.2.1.length).sum +
      (st.2.1.map fun L => L.1.length).sum = _
    rw [sum_length_thread σ hgB hgT, hg, ← h5]
    omega

/-- Reading a vertical strand keeps the invariant of the scan. -/
theorem chainInv_idStep (hrow : w[i]? = some (s₁ ++ Elementary.id :: s₂)) {st : ScanState}
    {N : ℕ} (hst : ScanOK st N) (hN : simpleEnds s₁ false + 1 ≤ N) (h : ChainInv w i s₁ st) :
    ChainInv w i (s₁ ++ [Elementary.id])
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) Elementary.id st) := by
  have hcnt := h.1
  refine chainInv_thread (e := Elementary.id) (a' := simpleEnds s₁ true + 1)
    (b' := simpleEnds s₁ false + 1)
    (g := fun x => if x = simpleEnds s₁ false then 1 else 0) rfl rfl h ?_ ?_ ?_ ?_ ?_ rfl
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      rw [if_pos rfl, upEnt_of_lt _ _ _ (Nat.lt_succ_self _), upEnt_of_le _ _ _ le_rfl,
        Nat.sub_self]
      exact Or.inr (pathFrom_piece hrow false 0 (by decide) hcnt)
    · rw [if_neg hx]
      exact Or.inl ⟨rfl, upEnt_add_one _ _ _ hx⟩
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      rw [if_pos rfl, downEnt_of_lt _ _ _ (Nat.lt_succ_self _), downEnt_of_le _ _ _ le_rfl,
        Nat.sub_self]
      exact Or.inr (pathFrom_piece hrow true 0 (by decide) hcnt)
    · rw [if_neg hx]
      exact Or.inl ⟨rfl, (downEnt_add_one _ _ _ hx).symm⟩
  · intro x
    split_ifs <;> rfl
  · intro x
    split_ifs <;> rfl
  · rw [sum_map_ite_eq_count]
    exact List.count_eq_one_of_mem hst.1 ((hst.2.1 _).2 (by omega))

/-- Reading a crossing keeps the invariant of the scan. -/
theorem chainInv_crossStep (hrow : w[i]? = some (s₁ ++ e :: s₂)) (h2t : e.ends true = 2)
    (h2f : e.ends false = 2) (hth : ∀ x, e.through x = (!x.1, 1 - x.2))
    (hc : e.isCross = true) {st : ScanState} {N : ℕ} (hst : ScanOK st N)
    (hN : simpleEnds s₁ false + 2 ≤ N) (h : ChainInv w i s₁ st) :
    ChainInv w i (s₁ ++ [e])
      (st.1.map (Arc.thread
        (fun x => if x = simpleEnds s₁ false then simpleEnds s₁ false + 1
          else if x = simpleEnds s₁ false + 1 then simpleEnds s₁ false else x)
        (fun x => if x = simpleEnds s₁ false then [((i, true, simpleEnds s₁ true), e, 0, st.2.2)]
          else if x = simpleEnds s₁ false + 1 then
            [((i, true, simpleEnds s₁ true + 1), e, 1, st.2.2)] else [])
        (fun x => if x = simpleEnds s₁ false then
            [((i, false, simpleEnds s₁ false + 1), e, 1, st.2.2)]
          else if x = simpleEnds s₁ false + 1 then
            [((i, false, simpleEnds s₁ false), e, 0, st.2.2)] else [])),
        st.2.1, st.2.2 + 1) := by
  have hcnt := h.1
  have hne : simpleEnds s₁ false + 1 ≠ simpleEnds s₁ false := Nat.succ_ne_self _
  refine chainInv_thread (e := e) (a' := simpleEnds s₁ true + 2)
    (b' := simpleEnds s₁ false + 2)
    (g := fun x => (if x = simpleEnds s₁ false then 1 else 0) +
      if x = simpleEnds s₁ false + 1 then 1 else 0)
    (by rw [h2t]) (by rw [h2f]) h ?_ ?_ ?_ ?_ ?_ (by rw [if_pos hc])
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      rw [if_pos rfl, if_pos rfl, upEnt_of_lt _ _ _ (Nat.lt_succ_self _),
        upEnt_of_le _ _ _ le_rfl, Nat.sub_self]
      have := pathFrom_piece hrow false 1 (by rw [h2f]; omega) hcnt
      rw [hth] at this
      exact Or.inr this
    · by_cases hx1 : x = simpleEnds s₁ false + 1
      · subst hx1
        rw [if_neg hne, if_neg hne, if_pos rfl, if_pos rfl,
          upEnt_of_lt _ _ _ (Nat.lt_add_of_pos_right Nat.two_pos),
          upEnt_of_le _ _ _ (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]
        have := pathFrom_piece hrow false 0 (by rw [h2f]; omega) hcnt
        rw [hth] at this
        exact Or.inr this
      · simp only [if_neg hx, if_neg hx1]
        exact Or.inl ⟨rfl, upEnt_add_two _ _ _ hx hx1⟩
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      rw [if_pos rfl, if_pos rfl, downEnt_of_lt _ _ _ (Nat.lt_succ_self _),
        downEnt_of_le _ _ _ le_rfl, Nat.sub_self]
      have := pathFrom_piece hrow true 0 (by rw [h2t]; omega) hcnt
      rw [hth] at this
      exact Or.inr this
    · by_cases hx1 : x = simpleEnds s₁ false + 1
      · subst hx1
        rw [if_neg hne, if_neg hne, if_pos rfl, if_pos rfl,
          downEnt_of_lt _ _ _ (Nat.lt_add_of_pos_right Nat.two_pos),
          downEnt_of_le _ _ _ (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]
        have := pathFrom_piece hrow true 1 (by rw [h2t]; omega) hcnt
        rw [hth] at this
        exact Or.inr this
      · simp only [if_neg hx, if_neg hx1]
        exact Or.inl ⟨rfl, (downEnt_add_two _ _ _ hx hx1).symm⟩
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      simp
    · by_cases hx1 : x = simpleEnds s₁ false + 1
      · subst hx1
        simp
      · simp [hx, hx1]
  · intro x
    by_cases hx : x = simpleEnds s₁ false
    · subst hx
      simp
    · by_cases hx1 : x = simpleEnds s₁ false + 1
      · subst hx1
        simp
      · simp [hx, hx1]
  · rw [if_pos hc, List.sum_map_add, sum_map_ite_eq_count, sum_map_ite_eq_count,
      List.count_eq_one_of_mem hst.1 ((hst.2.1 _).2 (by omega)),
      List.count_eq_one_of_mem hst.1 ((hst.2.1 _).2 (by omega))]

/-- Moving the ends of arcs does not change the numbers of their events. -/
theorem map_length_move (σ : ℕ → ℕ) (arcs : List Arc) :
    ((arcs.map (Arc.move σ)).map fun c => c.2.2.1.length) =
      arcs.map fun c => c.2.2.1.length := by
  rw [List.map_map]
  rfl

/-- An arc of a list has no end at a place that is not an end of the arcs of the list. -/
theorem ne_of_not_mem_arcEnds {arcs : List Arc} {x : ℕ} (hx : x ∉ arcEnds arcs) {c : Arc}
    (hc : c ∈ arcs) : c.1 ≠ x ∧ c.2.1 ≠ x :=
  ⟨fun h => hx (mem_arcEnds.2 ⟨c, hc, Or.inl h⟩), fun h => hx (mem_arcEnds.2 ⟨c, hc, Or.inr h⟩)⟩

/-- Reading a maximum keeps the invariant of the scan. -/
theorem chainInv_maxStep (hrow : w[i]? = some (s₁ ++ Elementary.max :: s₂)) {st : ScanState}
    (h : ChainInv w i s₁ st) :
    ChainInv w i (s₁ ++ [Elementary.max])
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) Elementary.max st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ChainInv.of_step (e := Elementary.max) h1 ?_ ?_ h4 ?_
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact (h2 c₀ hc₀).move_max
    · rw [List.mem_singleton.1 hc]
      constructor
      · show PathFrom w (upEnt i _ (simpleEnds s₁ false + 2) (simpleEnds s₁ false))
          (downEnt i _ (simpleEnds s₁ false + 2) (simpleEnds s₁ false + 1)) _
        rw [upEnt_of_lt _ _ _ (Nat.lt_add_of_pos_right Nat.two_pos),
          downEnt_of_lt _ _ _ (Nat.lt_succ_self _)]
        exact pathFrom_piece hrow false 0 (by decide) h1
      · show PathFrom w (upEnt i _ (simpleEnds s₁ false + 2) (simpleEnds s₁ false + 1))
          (downEnt i _ (simpleEnds s₁ false + 2) (simpleEnds s₁ false)) _
        rw [upEnt_of_lt _ _ _ (Nat.lt_succ_self _),
          downEnt_of_lt _ _ _ (Nat.lt_add_of_pos_right Nat.two_pos)]
        exact pathFrom_piece hrow false 1 (by decide) h1
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact h3 c₀ hc₀
    · rw [List.mem_singleton.1 hc]
      rfl
  · unfold scanCount at h5
    show ((st.1.map (Arc.move _) ++ [_]).map fun c : Arc => c.2.2.1.length).sum +
      (st.2.1.map fun L => L.1.length).sum = _ + 1
    rw [List.map_append, List.sum_append, map_length_move, ← h5, List.map_singleton,
      List.sum_singleton, List.length_singleton]
    omega

/-- Turning arcs that have as many events in one direction as in the other does not change
the numbers of their events. -/
theorem map_length_orient {arcs : List Arc} (h : ∀ c ∈ arcs, c.2.2.1.length = c.2.2.2.length)
    (x : ℕ) :
    ((arcs.map (Arc.orient x)).map fun c => c.2.2.1.length) =
      arcs.map fun c => c.2.2.1.length := by
  rw [List.map_map]
  exact List.map_congr_left fun c hc => (Arc.length_orient (h c hc) x).1

/-- Reading a minimum keeps the invariant of the scan. -/
theorem chainInv_minStep (hrow : w[i]? = some (s₁ ++ Elementary.min :: s₂)) {st : ScanState}
    {N : ℕ} (hst : ScanOK st N) (hN : simpleEnds s₁ false + 2 ≤ N) (h : ChainInv w i s₁ st) :
    ChainInv w i (s₁ ++ [Elementary.min])
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) Elementary.min st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hb : simpleEnds s₁ false ∈ arcEnds st.1 := (hst.2.1 _).2 (by omega)
  have hb1 : simpleEnds s₁ false + 1 ∈ arcEnds st.1 := (hst.2.1 _).2 (by omega)
  have hO2 : ∀ c ∈ st.1.map (Arc.orient (simpleEnds s₁ false)),
      ArcOK w i (simpleEnds s₁ true) (simpleEnds s₁ false) c := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact (h2 c₀ hc₀).orient _
  have hO3 : ∀ c ∈ st.1.map (Arc.orient (simpleEnds s₁ false)),
      c.2.2.1.length = c.2.2.2.length := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    have := Arc.length_orient (h3 c₀ hc₀) (simpleEnds s₁ false)
    rw [this.1, this.2]
  have hOsum := congrArg List.sum (map_length_orient h3 (simpleEnds s₁ false))
  have hOnd : (arcEnds (st.1.map (Arc.orient (simpleEnds s₁ false)))).Nodup :=
    (arcEnds_map_orient _ st.1).nodup_iff.2 hst.1
  have hL : PathFrom w (downEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) (simpleEnds s₁ false))
      (upEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) (simpleEnds s₁ false + 1))
      [((i, true, simpleEnds s₁ true), Elementary.min, 0, st.2.2)] := by
    rw [downEnt_of_le _ _ _ le_rfl, upEnt_of_le _ _ _ (Nat.le_add_right _ 1), Nat.sub_self,
      Nat.add_sub_cancel_left]
    exact pathFrom_piece hrow true 0 (by decide) h1
  have hR : PathFrom w
      (downEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) (simpleEnds s₁ false + 1))
      (upEnt i (simpleEnds s₁ true) (simpleEnds s₁ false) (simpleEnds s₁ false))
      [((i, true, simpleEnds s₁ true + 1), Elementary.min, 1, st.2.2)] := by
    rw [downEnt_of_le _ _ _ (Nat.le_add_right _ 1), upEnt_of_le _ _ _ le_rfl, Nat.sub_self,
      Nat.add_sub_cancel_left]
    exact pathFrom_piece hrow true 1 (by decide) h1
  unfold scanCount at h5
  show ChainInv w i _ (joinStep (simpleEnds s₁ false) _ _ st)
  rcases joinStep_cases (simpleEnds s₁ false)
      ((i, true, simpleEnds s₁ true), Elementary.min, 0, st.2.2)
      ((i, true, simpleEnds s₁ true + 1), Elementary.min, 1, st.2.2) st hst.1 hb hb1 with
    ⟨α, rest, hperm, hα1, hα2, hjoin⟩ | ⟨α, β, rest, hperm, hα2, hβ1, hα1, hjoin⟩
  · rw [hjoin]
    have hnd := (arcEnds_perm hperm).nodup_iff.1 hOnd
    rw [arcEnds_cons, hα1, hα2] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨-, n1⟩, n0, -⟩ := hnd
    have hsum := (hperm.map fun c : Arc => c.2.2.1.length).sum_eq
    rw [hOsum, List.map_cons, List.sum_cons] at hsum
    refine ChainInv.of_step (e := Elementary.min) h1 ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact (hO2 c₀ (hperm.mem_iff.2 (List.mem_cons_of_mem _ hc₀))).move_min
        (ne_of_not_mem_arcEnds n0 hc₀).1 (ne_of_not_mem_arcEnds n1 hc₀).1
        (ne_of_not_mem_arcEnds n0 hc₀).2 (ne_of_not_mem_arcEnds n1 hc₀).2
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      exact hO3 c₀ (hperm.mem_iff.2 (List.mem_cons_of_mem _ hc₀))
    · intro L hL'
      rcases List.mem_cons.1 hL' with rfl | hL'
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · exact h4 L hL'
    · show ((rest.map (Arc.move _)).map fun c : Arc => c.2.2.1.length).sum +
        (((_ : List Event × List Event) :: st.2.1).map fun L => L.1.length).sum = _ + 1
      rw [map_length_move, List.map_cons, List.sum_cons, List.length_append,
        List.length_singleton, ← h5, hsum]
      omega
  · rw [hjoin]
    have hnd := (arcEnds_perm hperm).nodup_iff.1 hOnd
    rw [arcEnds_cons, arcEnds_cons, hα2, hβ1] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨a1, a2, -, -⟩, ⟨-, b1, n0⟩, ⟨b2, n1⟩, -, -⟩ := hnd
    have hsum := (hperm.map fun c : Arc => c.2.2.1.length).sum_eq
    rw [hOsum, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at hsum
    have hα := hO2 α (hperm.mem_iff.2 List.mem_cons_self)
    have hβ := hO2 β (hperm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
    have hα3 := hO3 α (hperm.mem_iff.2 List.mem_cons_self)
    have hβ3 := hO3 β (hperm.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
    have hrest : ∀ c ∈ rest, c ∈ st.1.map (Arc.orient (simpleEnds s₁ false)) := fun c hc =>
      hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    obtain ⟨hα₁, hα₂⟩ := hα
    obtain ⟨hβ₁, hβ₂⟩ := hβ
    unfold PathOK at hα₁ hα₂ hβ₁ hβ₂
    rw [hα2] at hα₁ hα₂
    rw [hβ1] at hβ₁ hβ₂
    have hM : ArcOK w i (simpleEnds s₁ true) (simpleEnds s₁ false)
        (α.1, β.2.1, α.2.2.1 ++ [((i, true, simpleEnds s₁ true), Elementary.min, 0, st.2.2)] ++
          β.2.2.1,
          β.2.2.2 ++ [((i, true, simpleEnds s₁ true + 1), Elementary.min, 1, st.2.2)] ++
            α.2.2.2) :=
      ⟨(PathFrom.append hα₁ hL).append hβ₁, (PathFrom.append hβ₂ hR).append hα₂⟩
    refine ChainInv.of_step (e := Elementary.min) h1 ?_ ?_ h4 ?_
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_cons.1 hc₀ with rfl | hc₀
      · exact hM.move_min a1 a2 (Ne.symm b1) (Ne.symm b2)
      · exact (hO2 c₀ (hrest c₀ hc₀)).move_min
          (ne_of_not_mem_arcEnds n0 hc₀).1 (ne_of_not_mem_arcEnds n1 hc₀).1
          (ne_of_not_mem_arcEnds n0 hc₀).2 (ne_of_not_mem_arcEnds n1 hc₀).2
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_cons.1 hc₀ with rfl | hc₀
      · show (_ ++ _ ++ _ : List Event).length = (_ ++ _ ++ _ : List Event).length
        simp only [List.length_append, List.length_singleton]
        omega
      · exact hO3 c₀ (hrest c₀ hc₀)
    · show (((_ :: rest).map (Arc.move _)).map fun c : Arc => c.2.2.1.length).sum +
        (st.2.1.map fun L => L.1.length).sum = _ + 1
      rw [map_length_move, List.map_cons, List.sum_cons, ← h5, hsum]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Reading the piece `e` that follows the pieces `s₁` in the row `i` of the word `w` keeps the
invariant of the scan: the arcs of the new state follow the strands of `w` between the places of
the new boundary, and the numbers of crossings and of events have grown by those of `e`. -/
theorem chainInv_pieceStep (w : List (List Elementary)) (i : ℕ) (s₁ s₂ : List Elementary)
    (e : Elementary) (hrow : w[i]? = some (s₁ ++ e :: s₂)) (st : ScanState) (N : ℕ)
    (hst : ScanOK st N) (hN : simpleEnds s₁ false + e.ends true ≤ N)
    (h : ChainInv w i s₁ st) :
    ChainInv w i (s₁ ++ [e]) (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st) := by
  cases e with
  | id => exact chainInv_idStep hrow hst hN h
  | crossPos => exact chainInv_crossStep hrow rfl rfl (fun _ => rfl) rfl hst hN h
  | crossNeg => exact chainInv_crossStep hrow rfl rfl (fun _ => rfl) rfl hst hN h
  | max => exact chainInv_maxStep hrow h
  | min => exact chainInv_minStep hrow hst hN h

end Sliced

end Diagram
