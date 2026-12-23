/-
The scan of a sliced diagram of a bottom tangle: one arc for each component, no closed component.
-/
import Canon.Lemmas.Diagram.SlicedChainScan
import Canon.Lemmas.Diagram.SlicedOrbit
import Canon.Lemmas.Diagram.BottomWords

/-!
# The scan of a diagram of a bottom tangle

The scan of a sliced word (`Diagram.Sliced.scan`) returns the arcs of the word, each with the
events along it, and its closed components.  For a diagram `T` of an `m`-component bottom tangle
(`Diagram.Sliced.IsBottomTangle`) this file identifies the result: there is no closed component,
and, up to the order of the arcs and of the two ends of each arc, the arcs are the `m` arcs from
the place `2 * j + 1` of the lower boundary to the place `2 * j`.  The events along the `j`-th
arc, followed by the minimum that closes it, list the orbit (`Diagram.Sliced.orbit`) of the
closure of `T` from the lower end `2 * j + 1` of the last row of `T`.

## Main results

* `Diagram.Sliced.PathOK.orbit_eq`: in a word without upper ends read to its end, the events
  that follow a strand between two places of the lower boundary list the orbit of its first end.
* `Diagram.Sliced.PathOK.orbit_closure_eq`: the same events, followed by the closing minimum,
  list an orbit of the closure.
* `Diagram.Sliced.IsBottomTangle.arc_ends`: the arcs of the scan of a diagram of a bottom tangle
  join the places `2 * j` and `2 * j + 1`.
* `Diagram.Sliced.IsBottomTangle.exists_paths_of_scan`: the result of the scan of a diagram of a
  bottom tangle, given the invariants of the scan (`Diagram.Sliced.ScanOK`,
  `Diagram.Sliced.ChainInv`) at the end of the word, which `Diagram.Sliced.chainInv_scan` gives.
-/

namespace Diagram

namespace Sliced

/-! ### Arcs and their ends -/

/-- If the ends of a list of arcs are pairwise different, an end belongs to one arc only. -/
theorem eq_of_nodup_arcEnds {arcs : List Arc} (h : (arcEnds arcs).Nodup) {c c' : Arc}
    (hc : c ∈ arcs) (hc' : c' ∈ arcs) {x : ℕ} (hx : c.1 = x ∨ c.2.1 = x)
    (hx' : c'.1 = x ∨ c'.2.1 = x) : c = c' := by
  induction arcs with
  | nil => simp at hc
  | cons d arcs ih =>
    rw [arcEnds_cons] at h
    have h1 := (List.nodup_cons.1 h).1
    have h2 := (List.nodup_cons.1 (List.nodup_cons.1 h).2).1
    have h3 := (List.nodup_cons.1 (List.nodup_cons.1 h).2).2
    have key : ∀ e : Arc, e ∈ arcs → (e.1 = x ∨ e.2.1 = x) → (d.1 = x ∨ d.2.1 = x) → False := by
      intro e he hex hdx
      have hmem : x ∈ arcEnds arcs := mem_arcEnds.2 ⟨e, he, hex⟩
      rcases hdx with hdx | hdx
      · exact h1 (List.mem_cons_of_mem _ (hdx ▸ hmem))
      · exact h2 (hdx ▸ hmem)
    rcases List.mem_cons.1 hc with hcd | hc₁
    · rcases List.mem_cons.1 hc' with hcd' | hc₁'
      · rw [hcd, hcd']
      · exact (key c' hc₁' hx' (hcd ▸ hx)).elim
    · rcases List.mem_cons.1 hc' with hcd' | hc₁'
      · exact (key c hc₁ hx (hcd' ▸ hx')).elim
      · exact ih h3 hc₁ hc₁'

/-- If the ends of a list of arcs are pairwise different, so are the arcs. -/
theorem nodup_of_nodup_arcEnds {arcs : List Arc} (h : (arcEnds arcs).Nodup) : arcs.Nodup := by
  induction arcs with
  | nil => exact List.nodup_nil
  | cons d arcs ih =>
    rw [arcEnds_cons] at h
    have h1 := (List.nodup_cons.1 h).1
    have h3 := (List.nodup_cons.1 (List.nodup_cons.1 h).2).2
    refine List.nodup_cons.2 ⟨fun hd => h1 (List.mem_cons_of_mem _ ?_), ih h3⟩
    exact mem_arcEnds.2 ⟨d, hd, Or.inl rfl⟩

/-- Turning some arcs of a list around does not change the ends of the list, up to order. -/
theorem arcEnds_perm_of_forall₂ {l l' : List Arc}
    (h : List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) l l') :
    (arcEnds l').Perm (arcEnds l) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons hc _ ih =>
    rw [arcEnds_cons, arcEnds_cons]
    rcases hc with rfl | rfl
    · exact (ih.cons _).cons _
    · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)

/-- The entrance above the place `p` of the lower boundary of a word read to its end. -/
theorem upEnt_zero (n p : ℕ) : upEnt n 0 0 p = (n - 1, false, p) := by
  simp [upEnt]

/-- The entrance below the place `q` of the lower boundary of a word read to its end. -/
theorem downEnt_zero (n q : ℕ) : downEnt n 0 0 q = (n, true, q) := by
  simp [downEnt]

/-! ### Words without upper ends -/

/-- There are at most as many pieces of strands as ends of pieces. -/
theorem numStrands_le_numEnds (w : List (List Elementary)) : numStrands w ≤ numEnds w := by
  have hrow : ∀ s : List Elementary,
      (s.map fun e => if e.isCross then 2 else 1).sum ≤ simpleEnds s true + simpleEnds s false := by
    intro s
    induction s with
    | nil => simp [simpleEnds]
    | cons e s ih =>
      rw [List.map_cons, List.sum_cons, simpleEnds_cons, simpleEnds_cons]
      have : (if e.isCross = true then 2 else 1) ≤ e.ends true + e.ends false := by
        cases e <;> simp [Elementary.isCross, Elementary.ends]
      omega
  unfold numStrands numEnds
  exact List.sum_le_sum fun s _ => hrow s

/-- The row of an event of a word is a row of the word. -/
theorem EventAt.row_lt {w : List (List Elementary)} {ev : Event} (h : EventAt w ev) :
    ev.1.1 < w.length := by
  obtain ⟨s₁, s₂, hrow, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hrow).1

/-- The end at which the strand of an event leaves its piece. -/
theorem EventAt.exists_exit_eq {w : List (List Elementary)} {ev : Event} (h : EventAt w ev) :
    ∃ s₁ s₂, w[ev.1.1]? = some (s₁ ++ ev.2.1 :: s₂) ∧ ev.2.2.1 < ev.2.1.ends ev.1.2.1 ∧
      exit w ev.1 = (ev.1.1, (ev.2.1.through (ev.1.2.1, ev.2.2.1)).1,
        simpleEnds s₁ (ev.2.1.through (ev.1.2.1, ev.2.2.1)).1 +
          (ev.2.1.through (ev.1.2.1, ev.2.2.1)).2) := by
  obtain ⟨s₁, s₂, hrow, hpos, hloc, -⟩ := h
  refine ⟨s₁, s₂, hrow, hloc, ?_⟩
  have h1 : ev.1 = (ev.1.1, ev.1.2.1, simpleEnds s₁ ev.1.2.1 + ev.2.2.1) := by
    rw [← hpos]
  rw [h1]
  exact exit_eq w ev.1.1 s₁ s₂ ev.2.1 hrow ev.1.2.1 ev.2.2.1 hloc

/-- In a word without upper ends, a strand that leaves a piece upwards is not in the first
row: the first row consists of maxima. -/
theorem EventAt.one_le_of_exit_top {w : List (List Elementary)} {b : ℕ} (hsl : IsSliced w b 0)
    {ev : Event} (h : EventAt w ev) (htop : (exit w ev.1).2.1 = true) : 1 ≤ ev.1.1 := by
  by_contra hlt
  have h0 : ev.1.1 = 0 := by omega
  obtain ⟨s₁, s₂, hrow, hloc, hex⟩ := h.exists_exit_eq
  rw [hex] at htop
  rw [h0] at hrow
  cases w with
  | nil => simp at hrow
  | cons s w' =>
    have hs : s = s₁ ++ ev.2.1 :: s₂ := by simpa using hrow
    have h1 : simpleEnds s true = 0 := hsl.1
    have h2 : ev.2.1.ends true = 0 := by
      rw [hs] at h1
      simp only [simpleEnds, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
      omega
    revert hloc htop h2
    generalize ev.2.1 = e
    generalize ev.1.2.1 = side
    generalize ev.2.2.1 = loc
    intro hloc htop h2
    cases e <;> cases side <;> simp_all [Elementary.ends, Elementary.through]

/-- The end seen from the neighbouring row is an upper end only if it was a lower end of the row
above. -/
theorem eq_of_cross_eq_true {x : ℕ × Bool × ℕ} {n q : ℕ} (h : cross x = (n, true, q)) :
    x = (n - 1, false, q) ∧ x.1 + 1 = n := by
  obtain ⟨r, side, a⟩ := x
  cases side
  · simp only [cross, Bool.false_eq_true, if_false, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact ⟨rfl, rfl⟩
  · simp [cross] at h

/-- In a word without upper ends, an event whose strand goes on into a piece of the word does not
leave the picture, and it does not go on to a lower end of its own row or of a row below. -/
theorem EventAt.mid {w : List (List Elementary)} {b : ℕ} (hsl : IsSliced w b 0) {ev : Event}
    (h : EventAt w ev) (hlt : (next w ev.1).1 < w.length) :
    isOuter w (exit w ev.1) = false ∧ ∀ r p, ev.1.1 ≤ r → next w ev.1 ≠ (r, false, p) := by
  have hrow := h.row_lt
  have htop := h.one_le_of_exit_top hsl
  have h1 : (exit w ev.1).1 = ev.1.1 := rfl
  revert hlt htop h1
  unfold next
  generalize exit w ev.1 = x
  obtain ⟨ρ, side, a⟩ := x
  intro hlt htop h1
  simp only at h1
  subst h1
  cases side
  · simp only [cross, Bool.false_eq_true, if_false] at hlt ⊢
    refine ⟨?_, fun r p _ => by simp⟩
    simp only [isOuter, Bool.false_eq_true, if_false, decide_eq_false_iff_not]
    omega
  · have h2 := htop rfl
    simp only [cross, if_true] at hlt ⊢
    refine ⟨?_, fun r p hr => ?_⟩
    · simp only [isOuter, if_true, decide_eq_false_iff_not]
      omega
    · intro heq
      simp only [Prod.mk.injEq] at heq
      omega

/-! ### Chains of events -/

/-- In a chain every entry but the last one is followed by an entry related to it. -/
theorem exists_rel_of_mem_dropLast {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) {a : α} (ha : a ∈ l.dropLast) : ∃ b ∈ l, R a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    cases l with
    | nil => simp at ha
    | cons y l' =>
      obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 h
      rw [List.dropLast_cons_cons] at ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact ⟨y, by simp, hxy⟩
      · obtain ⟨b, hb, hab⟩ := ih hc ha'
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- In a word without upper ends that has been read to its end, the events that follow a strand
from the place `p` of the lower boundary until it comes back to that boundary at the place `q`
list the orbit of the lower end `p` of the last row, and the strand comes back at the lower end
`q` of the last row. -/
theorem PathOK.orbit_eq {w : List (List Elementary)} {b : ℕ} (hsl : IsSliced w b 0) {p q : ℕ}
    {F : List Event} (h : PathOK w w.length 0 0 p q F) (hlen : F.length ≤ numEnds w) :
    orbit w (w.length - 1, false, p) = F.map Prod.fst ∧
      (F.map Prod.fst).getLast?.map (exit w) = some (w.length - 1, false, q) := by
  obtain ⟨⟨ev₀, hhead, hev₀⟩, ⟨ev₁, hlast, hev₁⟩, hchain, hat⟩ := h
  rw [upEnt_zero] at hev₀
  rw [downEnt_zero] at hev₁
  obtain ⟨hexit, hrow⟩ := eq_of_cross_eq_true hev₁
  refine ⟨?_, ?_⟩
  · refine orbit_eq_of_isChain w _ _ ?_ ((List.isChain_map Prod.fst).2 hchain) ?_ ?_ ?_
    · rw [List.head?_map, hhead, Option.map_some, hev₀]
    · intro g hg
      rw [← List.map_dropLast] at hg
      obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hg
      obtain ⟨ev', hev', hnext⟩ := exists_rel_of_mem_dropLast hchain hev
      have hm := (hat ev (List.mem_of_mem_dropLast hev)).mid hsl
        (by rw [hnext]; exact (hat ev' hev').row_lt)
      refine ⟨hm.1, hm.2 _ _ ?_⟩
      have := (hat ev (List.mem_of_mem_dropLast hev)).row_lt
      omega
    · intro g hg
      rw [List.getLast?_map, hlast] at hg
      obtain rfl : ev₁.1 = g := by simpa using hg
      left
      simp only [isOuter, hexit, Bool.false_eq_true, if_false, decide_eq_true_eq]
      rw [hexit] at hrow
      exact hrow
    · simpa using hlen
  · rw [List.getLast?_map, hlast, Option.map_some, Option.map_some, hexit]

/-! ### The closure of a word -/

/-- The rows of a word are the rows of its closure above the row of minima. -/
theorem closure_getElem?_of_lt (T : List (List Elementary)) (m : ℕ) {r : ℕ} (hr : r < T.length) :
    (closure T m)[r]? = T[r]? :=
  List.getElem?_append_left hr

/-- The last row of the closure is the row of minima. -/
theorem closure_getElem?_length (T : List (List Elementary)) (m : ℕ) :
    (closure T m)[T.length]? = some (List.replicate m Elementary.min) :=
  List.getElem?_concat_length

/-- Leaving a piece of a word is the same in its closure. -/
theorem exit_closure_of_lt (T : List (List Elementary)) (m : ℕ) {g : ℕ × Bool × ℕ}
    (hg : g.1 < T.length) : exit (closure T m) g = exit T g := by
  have h : layer (closure T m) g.1 = layer T g.1 := by
    unfold layer
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, closure_getElem?_of_lt T m hg]
  unfold exit
  rw [h]

/-- Following a strand from a piece of a word is the same in its closure. -/
theorem next_closure_of_lt (T : List (List Elementary)) (m : ℕ) {g : ℕ × Bool × ℕ}
    (hg : g.1 < T.length) : next (closure T m) g = next T g := by
  unfold next
  rw [exit_closure_of_lt T m hg]

/-- An event of a word is an event of its closure. -/
theorem EventAt.closure {T : List (List Elementary)} {ev : Event} (h : EventAt T ev) (m : ℕ) :
    EventAt (closure T m) ev := by
  have hlt := h.row_lt
  obtain ⟨s₁, s₂, hrow, hpos, hloc, hnum⟩ := h
  refine ⟨s₁, s₂, (closure_getElem?_of_lt T m hlt).trans hrow, hpos, hloc, fun hc => ?_⟩
  rw [hnum hc]
  unfold crossingsBefore Sliced.closure
  rw [List.take_append_of_le_length hlt.le]

/-- The closure of a word with `2 * m` lower ends and no upper ends is a sliced link diagram. -/
theorem isSliced_closure_of_isSliced {T : List (List Elementary)} {m : ℕ}
    (hsl : IsSliced T (2 * m) 0) : IsSliced (closure T m) 0 0 :=
  isSliced_append_singleton hsl (simpleEnds_replicate_min_true m) 0
    (simpleEnds_replicate_min_false m)

/-- The closure has the ends of the word and the upper ends of the minima. -/
theorem numEnds_closure (T : List (List Elementary)) (m : ℕ) :
    numEnds (closure T m) = numEnds T + 2 * m := by
  unfold numEnds closure
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    simpleEnds_replicate_min_true, simpleEnds_replicate_min_false]
  rfl

/-- In the closure, the strand that enters the `j`-th minimum at its left end goes on into the
word at the lower end `2 * j + 1` of its last row. -/
theorem next_closure_min (T : List (List Elementary)) {m j : ℕ} (hj : j < m) :
    next (closure T m) (T.length, true, 2 * j) = (T.length - 1, false, 2 * j + 1) := by
  have hrow : (closure T m)[T.length]? = some (List.replicate j Elementary.min ++
      Elementary.min :: List.replicate (m - j - 1) Elementary.min) := by
    rw [closure_getElem?_length]
    have hm : m = j + ((m - j - 1) + 1) := by omega
    conv_lhs => rw [hm, List.replicate_add, List.replicate_succ]
  have h := exit_eq (closure T m) T.length _ _ Elementary.min hrow true 0 (by decide)
  rw [simpleEnds_replicate_min_true] at h
  unfold next
  rw [show (2 * j : ℕ) = 2 * j + 0 from rfl, h]
  simp [Elementary.through, cross, simpleEnds_replicate_min_true]

/-- The closure has four ends of crossings for each crossing of the word. -/
theorem length_dartEnds_closure (T : List (List Elementary)) (m : ℕ) :
    (dartEnds (closure T m)).length = 4 * crossingsBefore T T.length [] := by
  rw [length_dartEnds]
  unfold crossingsBefore closure
  rw [List.map_append, List.sum_append, List.take_length]
  have h : (List.replicate m Elementary.min).countP Elementary.isCross = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    rw [List.eq_of_mem_replicate he]
    simp [Elementary.isCross]
  simp [h]

/-- In the closure of a word with `2 * m` lower ends and no upper ends, the events that follow
the strand of the word from the place `2 * j + 1` of its lower boundary to the place `2 * j`,
followed by the left end of the `j`-th minimum, list the orbit of the lower end `2 * j + 1` of
the last row of the word. -/
theorem PathOK.orbit_closure_eq {T : List (List Elementary)} {m : ℕ}
    (hsl : IsSliced T (2 * m) 0) {j : ℕ} (hj : j < m) {F : List Event}
    (h : PathOK T T.length 0 0 (2 * j + 1) (2 * j) F) (hlen : F.length ≤ numEnds T) :
    orbit (closure T m) (T.length - 1, false, 2 * j + 1) =
        F.map Prod.fst ++ [(T.length, true, 2 * j)] ∧
      List.IsChain (fun ev ev' : Event => next (closure T m) ev.1 = ev'.1) F ∧
      ∀ ev ∈ F, EventAt (closure T m) ev := by
  obtain ⟨⟨ev₀, hhead, hev₀⟩, ⟨ev₁, hlast, hev₁⟩, hchain, hat⟩ := h
  rw [upEnt_zero] at hev₀
  rw [downEnt_zero] at hev₁
  have hchain' : List.IsChain (fun ev ev' : Event => next (closure T m) ev.1 = ev'.1) F :=
    hchain.imp_of_mem_imp fun a b ha _ hab => (next_closure_of_lt T m (hat a ha).row_lt).trans hab
  have hat' : ∀ ev ∈ F, EventAt (closure T m) ev := fun ev hev => (hat ev hev).closure m
  have hfull : List.IsChain (fun g g' => next (closure T m) g = g')
      (F.map Prod.fst ++ [(T.length, true, 2 * j)]) := by
    refine List.isChain_append.2 ⟨(List.isChain_map Prod.fst).2 hchain', List.isChain_singleton _,
      fun x hx y hy => ?_⟩
    rw [List.getLast?_map, hlast] at hx
    obtain rfl : ev₁.1 = x := by simpa using hx
    obtain rfl : (T.length, true, 2 * j) = y := by simpa using hy
    rw [next_closure_of_lt T m (hat ev₁ (List.mem_of_getLast? hlast)).row_lt, hev₁]
  have hlenD : (closure T m).length = T.length + 1 := by simp [Sliced.closure]
  refine ⟨?_, hchain', hat'⟩
  refine orbit_eq_of_isChain _ _ _ ?_ hfull ?_ ?_ ?_
  · rw [List.head?_append, List.head?_map, hhead, Option.map_some, hev₀]
    rfl
  · intro g hg
    obtain ⟨g', hg', hnext⟩ := exists_rel_of_mem_dropLast hfull hg
    rw [List.dropLast_concat] at hg
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hg
    have hrow := (hat ev hev).row_lt
    have hg'row : g'.1 < (closure T m).length := by
      rw [hlenD]
      rcases List.mem_append.1 hg' with h1 | h1
      · obtain ⟨ev', hev', rfl⟩ := List.mem_map.1 h1
        exact Nat.lt_succ_of_lt (hat ev' hev').row_lt
      · obtain rfl : g' = (T.length, true, 2 * j) := by simpa using h1
        exact Nat.lt_succ_self _
    have hm := (hat' ev hev).mid (isSliced_closure_of_isSliced hsl) (by rw [hnext]; exact hg'row)
    exact ⟨hm.1, hm.2 _ _ (by omega)⟩
  · intro g hg
    rw [List.getLast?_concat] at hg
    obtain rfl : (T.length, true, 2 * j) = g := by simpa using hg
    right
    exact next_closure_min T hj
  · rw [List.length_append, List.length_map, List.length_singleton, numEnds_closure]
    omega

/-! ### The arcs of the scan of a word read to its end -/

/-- When a word has been read to its end, the two lists of events of an arc follow its strand
between two places of the lower boundary of the word. -/
theorem ChainInv.arcOK {T : List (List Elementary)} {st : ScanState}
    (hinv : ChainInv T T.length [] st) {c : Arc} (hc : c ∈ st.1) : ArcOK T T.length 0 0 c :=
  hinv.2.1 c hc

/-- When a word has been read to its end, an arc has at most as many events, in either
direction, as the word has ends of pieces. -/
theorem ChainInv.length_le {T : List (List Elementary)} {st : ScanState}
    (hinv : ChainInv T T.length [] st) {c : Arc} (hc : c ∈ st.1) :
    c.2.2.1.length ≤ numEnds T ∧ c.2.2.2.length ≤ numEnds T := by
  have h1 : c.2.2.1.length ≤ (st.1.map fun c => c.2.2.1.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  have h2 : scanCount st = numStrands T := by
    rw [hinv.2.2.2.2, List.take_length]
    simp
  have h3 := numStrands_le_numEnds T
  have h4 := hinv.2.2.1 c hc
  unfold scanCount at h2
  omega

/-- When a word without upper ends has been read to its end, the two lists of events of an arc
list the orbits of its two ends, and each of these orbits comes back to the lower boundary at the
other end of the arc. -/
theorem ChainInv.orbit_arc {T : List (List Elementary)} {b : ℕ} (hsl : IsSliced T b 0)
    {st : ScanState} (hinv : ChainInv T T.length [] st) {c : Arc} (hc : c ∈ st.1) :
    (orbit T (T.length - 1, false, c.1) = c.2.2.1.map Prod.fst ∧
        (c.2.2.1.map Prod.fst).getLast?.map (exit T) = some (T.length - 1, false, c.2.1)) ∧
      (orbit T (T.length - 1, false, c.2.1) = c.2.2.2.map Prod.fst ∧
        (c.2.2.2.map Prod.fst).getLast?.map (exit T) = some (T.length - 1, false, c.1)) :=
  ⟨(hinv.arcOK hc).1.orbit_eq hsl (hinv.length_le hc).1,
    (hinv.arcOK hc).2.orbit_eq hsl (hinv.length_le hc).2⟩

/-- The arcs of the scan of a diagram of a bottom tangle join the places `2 * j` and
`2 * j + 1` of the lower boundary. -/
theorem IsBottomTangle.arc_ends {T : List (List Elementary)} {m : ℕ} (hT : IsBottomTangle T m)
    {st : ScanState} (hinv : ChainInv T T.length [] st) {c : Arc} (hc : c ∈ st.1) {j : ℕ}
    (hj : j < m) : (c.1 = 2 * j → c.2.1 = 2 * j + 1) ∧ (c.2.1 = 2 * j → c.1 = 2 * j + 1) := by
  have h := hT.2.1 j hj
  unfold bottomPath at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hinv.orbit_arc hT.1 hc
  refine ⟨fun hc1 => ?_, fun hc2 => ?_⟩
  · rw [hc1] at h1
    rw [h1, h2] at h
    simpa using h
  · rw [hc2] at h3
    rw [h3, h4] at h
    simpa using h

/-- The scan of a diagram `T` of an `m`-component bottom tangle, once it is known to satisfy the
invariants of the scan, finds no closed component and, up to the order of the arcs and of the two
ends of each arc, the `m` arcs from the place `2 * j + 1` to the place `2 * j`; the events along
the `j`-th arc follow its strand from the place `2 * j + 1` of the lower boundary of `T` back to
the place `2 * j`, and the arcs together have as many events as `T` has pieces of strands. -/
theorem IsBottomTangle.exists_pathOK_of_scan {T : List (List Elementary)} {m : ℕ}
    (hT : IsBottomTangle T m) (hok : ScanOK (scan T) (2 * m))
    (hinv : ChainInv T T.length [] (scan T)) :
    ∃ (path back : Fin m → List Event) (arcs' : List Arc),
      (scan T).2.1 = [] ∧
      (dartEnds (closure T m)).length = 4 * (scan T).2.2 ∧
      List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) (scan T).1 arcs' ∧
      arcs'.Perm ((List.finRange m).map fun j => (2 * j.val + 1, 2 * j.val, path j, back j)) ∧
      (∀ j : Fin m, PathOK T T.length 0 0 (2 * j.val + 1) (2 * j.val) (path j) ∧
        (path j).length ≤ numEnds T) ∧
      ((List.finRange m).map fun j => (path j).length).sum = numStrands T := by
  obtain ⟨hnd, hmem, -, -⟩ := hok
  obtain ⟨f, hf⟩ : ∃ f : Arc → Arc, ∀ c, f c = if c.1 % 2 = 1 then c else c.swap :=
    ⟨_, fun _ => rfl⟩
  -- every arc, turned so that its first end is at an odd place, joins two neighbouring places
  have hends : ∀ c ∈ (scan T).1, ∃ j, j < m ∧ (f c).1 = 2 * j + 1 ∧ (f c).2.1 = 2 * j := by
    intro c hc
    have hlt : c.1 < 2 * m := (hmem c.1).1 (mem_arcEnds.2 ⟨c, hc, Or.inl rfl⟩)
    refine ⟨c.1 / 2, by omega, ?_⟩
    rw [hf]
    by_cases hodd : c.1 % 2 = 1
    · rw [if_pos hodd]
      refine ⟨by omega, ?_⟩
      have h2 : 2 * (c.1 / 2) ∈ arcEnds (scan T).1 := (hmem _).2 (by omega)
      obtain ⟨c', hc', hx⟩ := mem_arcEnds.1 h2
      have hj : c.1 / 2 < m := by omega
      rcases hx with hx | hx
      · have h3 := (hT.arc_ends hinv hc' hj).1 hx
        have h4 : c = c' :=
          eq_of_nodup_arcEnds hnd hc hc' (Or.inl rfl) (Or.inr (by omega))
        subst h4
        omega
      · have h3 := (hT.arc_ends hinv hc' hj).2 hx
        have h4 : c = c' :=
          eq_of_nodup_arcEnds hnd hc hc' (Or.inl rfl) (Or.inl (by omega))
        subst h4
        exact hx
    · rw [if_neg hodd]
      have h3 := (hT.arc_ends hinv hc (j := c.1 / 2) (by omega)).1 (by omega)
      exact ⟨h3, by simp only [Arc.swap]; omega⟩
  have hfor : List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) (scan T).1
      ((scan T).1.map f) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro c _
    rw [hf]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hperm := arcEnds_perm_of_forall₂ hfor
  have hnd' : (arcEnds ((scan T).1.map f)).Nodup := hperm.nodup_iff.2 hnd
  -- the turned arcs still satisfy the invariant
  have hok' : ∀ c' ∈ (scan T).1.map f, ArcOK T T.length 0 0 c' ∧
      c'.2.2.1.length ≤ numEnds T ∧ c'.2.2.2.length = c'.2.2.1.length := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    have h1 := hinv.arcOK hc
    have h2 := hinv.length_le hc
    have h3 := hinv.2.2.1 c hc
    rw [hf]
    split_ifs
    · exact ⟨h1, h2.1, h3.symm⟩
    · exact ⟨h1.swap, h2.2, h3⟩
  have hex : ∀ j : Fin m, ∃ c' ∈ (scan T).1.map f, c'.1 = 2 * j.val + 1 ∧ c'.2.1 = 2 * j.val := by
    intro j
    have h1 : 2 * j.val + 1 ∈ arcEnds (scan T).1 := (hmem _).2 (by omega)
    obtain ⟨c', hc', hx⟩ := mem_arcEnds.1 (hperm.mem_iff.2 h1)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨j', -, h1', h2'⟩ := hends c hc
    exact ⟨f c, hc', by omega, by omega⟩
  choose A hA using hex
  have hAeq : (fun j : Fin m => (2 * j.val + 1, 2 * j.val, (A j).2.2.1, (A j).2.2.2)) = A := by
    funext j
    rw [← (hA j).2.1, ← (hA j).2.2]
  have hpermA : ((scan T).1.map f).Perm ((List.finRange m).map A) := by
    have hinj : Function.Injective A := by
      intro j j' hjj'
      have h1 := (hA j).2.2
      have h2 := (hA j').2.2
      rw [hjj'] at h1
      exact Fin.ext (by omega)
    rw [List.perm_ext_iff_of_nodup (nodup_of_nodup_arcEnds hnd')
      ((List.nodup_finRange m).map hinj)]
    intro c'
    constructor
    · intro hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨j, hj, h1, -⟩ := hends c hc
      refine List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
      exact eq_of_nodup_arcEnds hnd' (hA ⟨j, hj⟩).1 hc' (Or.inl (hA ⟨j, hj⟩).2.1) (Or.inl h1)
    · intro hc'
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc'
      exact (hA j).1
  -- the paths of the arcs are the orbits of the closure
  have hpath : ∀ j : Fin m, PathOK T T.length 0 0 (2 * j.val + 1) (2 * j.val) (A j).2.2.1 := by
    intro j
    have h := (hok' (A j) (hA j).1).1.1
    rw [(hA j).2.1, (hA j).2.2] at h
    exact h
  have hback : ∀ j : Fin m, PathOK T T.length 0 0 (2 * j.val) (2 * j.val + 1) (A j).2.2.2 := by
    intro j
    have h := (hok' (A j) (hA j).1).1.2
    rw [(hA j).2.1, (hA j).2.2] at h
    exact h
  -- counting the events: there is no closed component
  have hsum : ((scan T).1.map fun c => c.2.2.1.length).sum = numStrands T := by
    have e1 : ((scan T).1.map fun c => c.2.2.1.length).sum =
        (((scan T).1.map f).map fun c => c.2.2.2.length).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have h3 := hinv.2.2.1 c hc
      simp only [Function.comp_apply, hf]
      split_ifs
      · exact h3
      · rfl
    have e2 : (((List.finRange m).map A).map fun c => c.2.2.2.length).sum =
        ((List.range m).map fun i => (bottomPath T i).length).sum := by
      rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      have h1 := ((hback j).orbit_eq hT.1
        ((hok' (A j) (hA j).1).2.2 ▸ (hok' (A j) (hA j).1).2.1)).1
      simp only [Function.comp_apply]
      unfold bottomPath
      rw [h1, List.length_map]
    rw [e1, (hpermA.map _).sum_eq, e2]
    exact hT.2.2
  have hloops : (scan T).2.1 = [] := by
    have h2 : scanCount (scan T) = numStrands T := by
      rw [hinv.2.2.2.2, List.take_length]
      simp
    unfold scanCount at h2
    rw [hsum] at h2
    have h3 : ((scan T).2.1.map fun L => L.1.length).sum = 0 := by omega
    rw [List.eq_nil_iff_forall_not_mem]
    intro L hL
    have h4 := (List.sum_eq_zero_iff.1 h3) _ (List.mem_map_of_mem hL)
    exact hinv.2.2.2.1 L hL (List.length_eq_zero_iff.1 h4)
  refine ⟨fun j => (A j).2.2.1, fun j => (A j).2.2.2, (scan T).1.map f, hloops, ?_, hfor, ?_,
    fun j => ⟨hpath j, (hok' (A j) (hA j).1).2.1⟩, ?_⟩
  · rw [length_dartEnds_closure, hinv.1]
  · rw [hAeq]
    exact hpermA
  · have e3 : ((scan T).1.map fun c => c.2.2.1.length).sum =
        (((scan T).1.map f).map fun c => c.2.2.1.length).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have h3 := hinv.2.2.1 c hc
      simp only [Function.comp_apply, hf]
      split_ifs
      · rfl
      · exact h3
    rw [← hsum, e3, (hpermA.map _).sum_eq, List.map_map]
    rfl

/-- The scan of a diagram `T` of an `m`-component bottom tangle, once it is known to satisfy the
invariants of the scan, finds no closed component and, up to the order of the arcs and of the two
ends of each arc, the `m` arcs from the place `2 * j + 1` to the place `2 * j`; the events along
the `j`-th arc, followed by the closing minimum, are the orbit of the closure of `T` from the
lower end `2 * j + 1` of the last row of `T`. -/
theorem IsBottomTangle.exists_paths_of_scan {T : List (List Elementary)} {m : ℕ}
    (hT : IsBottomTangle T m) (hok : ScanOK (scan T) (2 * m))
    (hinv : ChainInv T T.length [] (scan T)) :
    ∃ (path back : Fin m → List Event) (arcs' : List Arc),
      (scan T).2.1 = [] ∧
      (dartEnds (closure T m)).length = 4 * (scan T).2.2 ∧
      List.Forall₂ (fun c c' : Arc => c' = c ∨ c' = c.swap) (scan T).1 arcs' ∧
      arcs'.Perm ((List.finRange m).map fun j => (2 * j.val + 1, 2 * j.val, path j, back j)) ∧
      ∀ j : Fin m,
        orbit (closure T m) (T.length - 1, false, 2 * j.val + 1) =
          (path j).map Prod.fst ++ [(T.length, true, 2 * j.val)] ∧
        (∃ ev, (path j).head? = some ev ∧ ev.1 = (T.length - 1, false, 2 * j.val + 1)) ∧
        List.IsChain (fun ev ev' : Event => next (closure T m) ev.1 = ev'.1) (path j) ∧
        ∀ ev ∈ path j, EventAt (closure T m) ev := by
  obtain ⟨path, back, arcs', hloops, hM, hfor, hperm, hpath, -⟩ :=
    hT.exists_pathOK_of_scan hok hinv
  refine ⟨path, back, arcs', hloops, hM, hfor, hperm, fun j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hpath j).1.orbit_closure_eq hT.1 j.isLt (hpath j).2
  have h4 := (hpath j).1.1
  rw [upEnt_zero] at h4
  exact ⟨h1, h4, h2, h3⟩

end Sliced

end Diagram
