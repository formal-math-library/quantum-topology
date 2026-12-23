/-
A scan of a sliced diagram without upper ends, row by row from the top, that follows all strands
at once.
-/
import Canon.Diagram.Sliced

/-!
# Scanning a sliced diagram

A sliced diagram without upper ends is read from its top row downwards, piece by piece from left
to right.  At every moment the part of the diagram read so far is a union of *arcs*, whose two
ends lie on the lower boundary of that part, and of closed components.  The scan keeps, for every
arc, the places of its two ends and the *events* along it in both directions: the entrances at
which it enters the pieces it runs through, each with the kind of the piece, the number of the
end among the ends of the piece on the same side, and the number of the piece among the crossings
read so far.

## Main definitions

* `Diagram.Sliced.Event`, `Diagram.Sliced.Arc`, `Diagram.Sliced.ScanState`: the data of the scan.
* `Diagram.Sliced.pieceStep`: reading one elementary piece.
* `Diagram.Sliced.scan`: the arcs and closed components of a word.
-/

namespace Diagram

namespace Sliced

/-- An event on a strand: the entrance `g` at which the strand enters a piece, the kind of the
piece, the number of the end `g` among the ends of the piece on the same side, and the number of
the piece among the crossings in reading order (meaningful for crossings only). -/
abbrev Event : Type := (ℕ × Bool × ℕ) × Elementary × ℕ × ℕ

/-- An arc `(p, q, F, B)` of the part of a diagram read so far: its two ends sit at the places `p`
and `q` of the lower boundary, `F` lists the events along the arc from `p` to `q`, and `B` those
along the arc from `q` to `p`. -/
abbrev Arc : Type := ℕ × ℕ × List Event × List Event

/-- The state of the scan: the arcs, the closed components found so far (each with its events in
both directions, starting from the piece that closed it), and the number of crossings read. -/
abbrev ScanState : Type := List Arc × List (List Event × List Event) × ℕ

/-- The same arc with its two ends exchanged. -/
def Arc.swap (c : Arc) : Arc := (c.2.1, c.1, c.2.2.2, c.2.2.1)

/-- Threading arcs through the strands of a piece: an end at the place `x` moves to `σ x`; the
arc is prolonged at that end by the strand attached there, whose entrance from above is listed
in `eT x` and whose entrance from below in `eB x` (both empty when no strand is attached). -/
def Arc.thread (σ : ℕ → ℕ) (eT eB : ℕ → List Event) (c : Arc) : Arc :=
  (σ c.1, σ c.2.1, eB c.1 ++ c.2.2.1 ++ eT c.2.1, eB c.2.1 ++ c.2.2.2 ++ eT c.1)

/-- Moving the ends of an arc by a map of places. -/
def Arc.move (σ : ℕ → ℕ) (c : Arc) : Arc := (σ c.1, σ c.2.1, c.2.2)

/-- The arc is turned so that an end at the place `b` becomes its second end and an end at the
place `b + 1` its first end. -/
def Arc.orient (b : ℕ) (c : Arc) : Arc := if c.1 = b ∨ c.2.1 = b + 1 then c.swap else c

/-- Reading a minimum whose two upper ends sit at the places `b` and `b + 1` and are entered by
the events `eL` and `eR`: the two arc ends at these places are joined.  If they are the ends of
one arc, a closed component is found; otherwise two arcs become one.  The places to the right
move two steps to the left. -/
def joinStep (b : ℕ) (eL eR : Event) (st : ScanState) : ScanState :=
  match (st.1.map (Arc.orient b)).find? (fun c => c.2.1 = b) with
  | none => st
  | some α =>
    if α.1 = b + 1 then
      (((st.1.map (Arc.orient b)).erase α).map (Arc.move fun x => if b < x then x - 2 else x),
        (α.2.2.1 ++ [eL], α.2.2.2 ++ [eR]) :: st.2.1, st.2.2)
    else
      match (st.1.map (Arc.orient b)).find? (fun c => c.1 = b + 1) with
      | none => st
      | some β =>
        (((α.1, β.2.1, α.2.2.1 ++ [eL] ++ β.2.2.1, β.2.2.2 ++ [eR] ++ α.2.2.2) ::
            ((st.1.map (Arc.orient b)).erase α).erase β).map
              (Arc.move fun x => if b < x then x - 2 else x),
          st.2.1, st.2.2)

/-- Reading the elementary piece `e` of the row `i`, where `a` upper ends and `b` lower ends of
the row lie to the left of the piece.  Before the step the places `b, b + 1, …` are the upper
ends of the piece and of the pieces to its right; after it the places `b, b + 1, …` are the
lower ends of the piece, followed by the upper ends of the pieces to its right. -/
def pieceStep (i a b : ℕ) (e : Elementary) (st : ScanState) : ScanState :=
  match e with
  | Elementary.id =>
    (st.1.map (Arc.thread (fun x => x)
        (fun x => if x = b then [((i, true, a), e, 0, st.2.2)] else [])
        (fun x => if x = b then [((i, false, b), e, 0, st.2.2)] else [])),
      st.2)
  | Elementary.max =>
    (st.1.map (Arc.move fun x => if b ≤ x then x + 2 else x) ++
        [(b, b + 1, [((i, false, b), e, 0, st.2.2)], [((i, false, b + 1), e, 1, st.2.2)])],
      st.2)
  | Elementary.min =>
    joinStep b ((i, true, a), e, 0, st.2.2) ((i, true, a + 1), e, 1, st.2.2) st
  | _ =>
    (st.1.map (Arc.thread (fun x => if x = b then b + 1 else if x = b + 1 then b else x)
        (fun x => if x = b then [((i, true, a), e, 0, st.2.2)]
          else if x = b + 1 then [((i, true, a + 1), e, 1, st.2.2)] else [])
        (fun x => if x = b then [((i, false, b + 1), e, 1, st.2.2)]
          else if x = b + 1 then [((i, false, b), e, 0, st.2.2)] else [])),
      st.2.1, st.2.2 + 1)

/-- Reading the pieces `s` of the row `i` from left to right, starting with `a` upper ends and
`b` lower ends of the row to the left. -/
def rowScan (i : ℕ) : List Elementary → ℕ → ℕ → ScanState → ScanState
  | [], _, _, st => st
  | e :: s, a, b, st => rowScan i s (a + e.ends true) (b + e.ends false) (pieceStep i a b e st)

/-- An empty row changes nothing. -/
theorem rowScan_nil (i a b : ℕ) (st : ScanState) : rowScan i [] a b st = st := by
  rw [rowScan]

/-- Reading the rows of a word from the top, the first of them being the row number `i`. -/
def scanFrom : ℕ → List (List Elementary) → ScanState → ScanState
  | _, [], st => st
  | i, s :: w, st => scanFrom (i + 1) w (rowScan i s 0 0 st)

/-- An empty word changes nothing. -/
theorem scanFrom_nil (i : ℕ) (st : ScanState) : scanFrom i [] st = st := by
  rw [scanFrom]

/-- The arcs and the closed components of a sliced diagram without upper ends, with the events
along them. -/
def scan (w : List (List Elementary)) : ScanState := scanFrom 0 w ([], [], 0)

/-- The places of the ends of the arcs of a list. -/
def arcEnds (arcs : List Arc) : List ℕ := arcs.flatMap fun c => [c.1, c.2.1]

/-- The ends of a list of arcs: the two ends of the first arc, then the ends of the others. -/
theorem arcEnds_cons (c : Arc) (arcs : List Arc) :
    arcEnds (c :: arcs) = c.1 :: c.2.1 :: arcEnds arcs := rfl

/-- The ends of the arcs of two lists put together. -/
theorem arcEnds_append (l l' : List Arc) : arcEnds (l ++ l') = arcEnds l ++ arcEnds l' := by
  simp [arcEnds]

/-- A place is an end of a list of arcs exactly when it is the first or the second end of one of
the arcs. -/
theorem mem_arcEnds {arcs : List Arc} {x : ℕ} :
    x ∈ arcEnds arcs ↔ ∃ c ∈ arcs, c.1 = x ∨ c.2.1 = x := by
  simp only [arcEnds, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨c, hc, Or.inl h.symm⟩
    · exact ⟨c, hc, Or.inr h.symm⟩
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨c, hc, Or.inl h.symm⟩
    · exact ⟨c, hc, Or.inr h.symm⟩

/-- Reordering the arcs reorders their ends. -/
theorem arcEnds_perm {l l' : List Arc} (h : l.Perm l') : (arcEnds l).Perm (arcEnds l') :=
  h.flatMap_right _

/-- Threading the arcs through a piece moves their ends by the map of places. -/
theorem arcEnds_map_thread (σ : ℕ → ℕ) (eT eB : ℕ → List Event) (arcs : List Arc) :
    arcEnds (arcs.map (Arc.thread σ eT eB)) = (arcEnds arcs).map σ := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih => simp [arcEnds_cons, Arc.thread, ih]

/-- Moving the arcs by a map of places moves their ends. -/
theorem arcEnds_map_move (σ : ℕ → ℕ) (arcs : List Arc) :
    arcEnds (arcs.map (Arc.move σ)) = (arcEnds arcs).map σ := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih => simp [arcEnds_cons, Arc.move, ih]

/-- Turning the arcs towards the place `b` only reorders their ends. -/
theorem arcEnds_map_orient (b : ℕ) (arcs : List Arc) :
    (arcEnds (arcs.map (Arc.orient b))).Perm (arcEnds arcs) := by
  induction arcs with
  | nil => exact List.Perm.refl _
  | cons c arcs ih =>
    rw [List.map_cons, arcEnds_cons, arcEnds_cons]
    unfold Arc.orient
    split_ifs
    · exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
    · exact (ih.cons _).cons _

/-- If the ends of the arcs are pairwise different, the two ends of each arc are different. -/
theorem ne_of_nodup_arcEnds {arcs : List Arc} (h : (arcEnds arcs).Nodup) {c : Arc}
    (hc : c ∈ arcs) : c.1 ≠ c.2.1 := by
  induction arcs with
  | nil => simp at hc
  | cons d arcs ih =>
    rw [arcEnds_cons] at h
    rcases List.mem_cons.1 hc with rfl | hc
    · intro h'
      have := (List.nodup_cons.1 h).1
      exact this (by rw [h']; exact List.mem_cons_self)
    · exact ih (List.nodup_cons.1 (List.nodup_cons.1 h).2).2 hc

/-- An arc with an end at the place `b`, turned towards `b`, has `b` as its second end. -/
theorem Arc.orient_snd_eq (b : ℕ) {c : Arc} (hc : c.1 ≠ c.2.1) (h : c.1 = b ∨ c.2.1 = b) :
    (Arc.orient b c).2.1 = b := by
  unfold Arc.orient
  rcases h with h | h
  · rw [if_pos (Or.inl h)]
    exact h
  · have h1 : ¬ (c.1 = b ∨ c.2.1 = b + 1) := by
      rintro (h1 | h1)
      · exact hc (h1.trans h.symm)
      · omega
    rw [if_neg h1]
    exact h

/-- An arc with an end at the place `b + 1`, turned towards `b`, has `b + 1` as its first end. -/
theorem Arc.orient_fst_eq (b : ℕ) {c : Arc} (hc : c.1 ≠ c.2.1)
    (h : c.1 = b + 1 ∨ c.2.1 = b + 1) : (Arc.orient b c).1 = b + 1 := by
  unfold Arc.orient
  rcases h with h | h
  · have h1 : ¬ (c.1 = b ∨ c.2.1 = b + 1) := by
      rintro (h1 | h1)
      · omega
      · exact hc (h.trans h1.symm)
    rw [if_neg h1]
    exact h
  · rw [if_pos (Or.inr h)]
    exact h

/-- The two cases of reading a minimum: its two upper ends are the two ends of one arc, which
becomes a closed component, or the ends of two arcs, which are joined. -/
theorem joinStep_cases (b : ℕ) (eL eR : Event) (st : ScanState)
    (hnd : (arcEnds st.1).Nodup) (hb : b ∈ arcEnds st.1) (hb1 : b + 1 ∈ arcEnds st.1) :
    (∃ α rest, (st.1.map (Arc.orient b)).Perm (α :: rest) ∧ α.1 = b + 1 ∧ α.2.1 = b ∧
        joinStep b eL eR st = (rest.map (Arc.move fun x => if b < x then x - 2 else x),
          (α.2.2.1 ++ [eL], α.2.2.2 ++ [eR]) :: st.2.1, st.2.2)) ∨
    (∃ α β rest, (st.1.map (Arc.orient b)).Perm (α :: β :: rest) ∧ α.2.1 = b ∧ β.1 = b + 1 ∧
        α.1 ≠ b + 1 ∧
        joinStep b eL eR st =
          (((α.1, β.2.1, α.2.2.1 ++ [eL] ++ β.2.2.1, β.2.2.2 ++ [eR] ++ α.2.2.2) :: rest).map
            (Arc.move fun x => if b < x then x - 2 else x), st.2.1, st.2.2)) := by
  obtain ⟨c, hc, hcb⟩ := mem_arcEnds.1 hb
  obtain ⟨c', hc', hcb'⟩ := mem_arcEnds.1 hb1
  have h1 : ((st.1.map (Arc.orient b)).find? (fun c => c.2.1 = b)).isSome := by
    rw [List.find?_isSome]
    exact ⟨Arc.orient b c, List.mem_map_of_mem hc,
      by simpa using Arc.orient_snd_eq b (ne_of_nodup_arcEnds hnd hc) hcb⟩
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 h1
  have hαmem := List.mem_of_find?_eq_some hα
  have hαb : α.2.1 = b := by simpa using List.find?_some hα
  by_cases h2 : α.1 = b + 1
  · left
    refine ⟨α, (st.1.map (Arc.orient b)).erase α, List.perm_cons_erase hαmem, h2, hαb, ?_⟩
    simp only [joinStep, hα, h2, if_true]
  · right
    have h3 : ((st.1.map (Arc.orient b)).find? (fun c => c.1 = b + 1)).isSome := by
      rw [List.find?_isSome]
      exact ⟨Arc.orient b c', List.mem_map_of_mem hc',
        by simpa using Arc.orient_fst_eq b (ne_of_nodup_arcEnds hnd hc') hcb'⟩
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 h3
    have hβmem := List.mem_of_find?_eq_some hβ
    have hβb : β.1 = b + 1 := by simpa using List.find?_some hβ
    have hne : β ≠ α := by
      rintro rfl
      exact h2 hβb
    have hβmem' : β ∈ (st.1.map (Arc.orient b)).erase α := (List.mem_erase_of_ne hne).2 hβmem
    refine ⟨α, β, ((st.1.map (Arc.orient b)).erase α).erase β,
      (List.perm_cons_erase hαmem).trans ((List.perm_cons_erase hβmem').cons _), hαb, hβb, h2, ?_⟩
    simp only [joinStep, hα, h2, if_false, hβ]

/-- The crossing events of a list have numbers below `cnt`. -/
def EventsBelow (cnt : ℕ) (evs : List Event) : Prop :=
  ∀ ev ∈ evs, ev.2.1.isCross = true → ev.2.2.2 < cnt

/-- A state of the scan is well formed for a boundary with `N` places: every place below `N` is
an end of exactly one arc, no other place is, and the crossing events on the arcs and on the
closed components have numbers below the number of crossings read. -/
def ScanOK (st : ScanState) (N : ℕ) : Prop :=
  (arcEnds st.1).Nodup ∧ (∀ x, x ∈ arcEnds st.1 ↔ x < N) ∧
    (∀ c ∈ st.1, EventsBelow st.2.2 c.2.2.1 ∧ EventsBelow st.2.2 c.2.2.2) ∧
    (∀ L ∈ st.2.1, EventsBelow st.2.2 L.1 ∧ EventsBelow st.2.2 L.2)

/-- The state of the scan before anything is read is well formed. -/
theorem scanOK_nil : ScanOK ([], [], 0) 0 := by
  refine ⟨List.nodup_nil, fun x => ?_, fun c hc => ?_, fun L hL => ?_⟩
  · simp [arcEnds]
  · simp at hc
  · simp at hL

end Sliced

end Diagram
