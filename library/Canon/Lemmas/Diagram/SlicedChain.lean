/-
The strands found by the scan of a sliced diagram are the strands followed piece by piece.
-/
import Canon.Lemmas.Diagram.SlicedScan
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Diagram.BottomTangle

/-!
# The invariant of the scan

The scan of a sliced word (`Diagram.Sliced.scan`) keeps, for every arc of the part read so far,
the events along it.  This file states the invariant that ties these lists to the word: every
event sits at a piece of the word, consecutive events follow one another along the strand
(`Diagram.Sliced.next`), and the first and the last event of an arc sit at its two ends on the
boundary of the part read so far.

## Main definitions

* `Diagram.Sliced.upEnt`, `Diagram.Sliced.downEnt`: the entrances at which a strand leaves the
  boundary of the part read so far, upwards and downwards.
* `Diagram.Sliced.EventAt`: an event records a piece of the word.
* `Diagram.Sliced.PathOK`, `Diagram.Sliced.ArcOK`: a list of events follows a strand between two
  places of the boundary.
* `Diagram.Sliced.ChainInv`: the invariant of the scan.
-/

namespace Diagram

namespace Sliced

/-- The entrance at which a strand that goes up from the place `x` of the boundary enters a piece,
when the row `i` has been read up to its first `a` upper and `b` lower ends: a lower end of the
row `i` for the places below `b`, and a lower end of the row above for the other places. -/
def upEnt (i a b x : ℕ) : ℕ × Bool × ℕ :=
  if x < b then (i, false, x) else (i - 1, false, a + (x - b))

/-- The entrance at which a strand that goes down from the place `x` of the boundary enters a
piece, when the row `i` has been read up to its first `a` upper and `b` lower ends: an upper end
of the row below for the places below `b`, and an upper end of the row `i` for the other
places. -/
def downEnt (i a b x : ℕ) : ℕ × Bool × ℕ :=
  if x < b then (i + 1, true, x) else (i, true, a + (x - b))

/-- The event `ev` records a piece of the word `w`: its entrance is an end of a piece of the kind
of the event, with the local number of the event, and if the piece is a crossing the event
carries its number in reading order. -/
def EventAt (w : List (List Elementary)) (ev : Event) : Prop :=
  ∃ s₁ s₂, w[ev.1.1]? = some (s₁ ++ ev.2.1 :: s₂) ∧
    ev.1.2.2 = simpleEnds s₁ ev.1.2.1 + ev.2.2.1 ∧ ev.2.2.1 < ev.2.1.ends ev.1.2.1 ∧
    (ev.2.1.isCross = true → ev.2.2.2 = crossingsBefore w ev.1.1 s₁)

/-- The events `F` follow a strand of the word `w` from the place `p` of the boundary, upwards,
until it comes back to the boundary at the place `q`. -/
def PathOK (w : List (List Elementary)) (i a b p q : ℕ) (F : List Event) : Prop :=
  (∃ ev, F.head? = some ev ∧ ev.1 = upEnt i a b p) ∧
    (∃ ev, F.getLast? = some ev ∧ next w ev.1 = downEnt i a b q) ∧
    List.IsChain (fun ev ev' : Event => next w ev.1 = ev'.1) F ∧ ∀ ev ∈ F, EventAt w ev

/-- The two lists of events of an arc follow its strand in the two directions. -/
def ArcOK (w : List (List Elementary)) (i a b : ℕ) (c : Arc) : Prop :=
  PathOK w i a b c.1 c.2.1 c.2.2.1 ∧ PathOK w i a b c.2.1 c.1 c.2.2.2

/-- The number of events on the arcs, in one direction, and on the closed components of a state
of the scan. -/
def scanCount (st : ScanState) : ℕ :=
  (st.1.map fun c => c.2.2.1.length).sum + (st.2.1.map fun L => L.1.length).sum

/-- The invariant of the scan of the word `w` when the rows above the row `i` and the pieces
`s₁` of the row `i` have been read: the number of crossings read, the arcs, and the number of
events. -/
def ChainInv (w : List (List Elementary)) (i : ℕ) (s₁ : List Elementary) (st : ScanState) :
    Prop :=
  st.2.2 = crossingsBefore w i s₁ ∧
    (∀ c ∈ st.1, ArcOK w i (simpleEnds s₁ true) (simpleEnds s₁ false) c) ∧
    (∀ c ∈ st.1, c.2.2.1.length = c.2.2.2.length) ∧
    (∀ L ∈ st.2.1, L.1 ≠ []) ∧
    scanCount st = numStrands (w.take i) + (s₁.map fun e => if e.isCross then 2 else 1).sum

/-- Reading rows without pieces does not change the state of the scan. -/
theorem scanFrom_of_forall_eq_nil (T : List (List Elementary)) (hT : ∀ row ∈ T, row = [])
    (i : ℕ) (st : ScanState) : scanFrom i T st = st := by
  induction T generalizing i with
  | nil => rfl
  | cons s T ih =>
    have hs : s = [] := hT s List.mem_cons_self
    subst hs
    simp only [scanFrom, rowScan]
    exact ih (fun row hrow => hT row (List.mem_cons_of_mem _ hrow)) _

/-- A diagram of a bottom tangle without components has only empty rows. -/
theorem eq_nil_of_isBottomTangle_zero {T : List (List Elementary)} (hT : IsBottomTangle T 0) :
    ∀ row ∈ T, row = [] := by
  intro row hrow
  have h := hT.2.2
  simp only [List.range_zero, List.map_nil, List.sum_nil, numStrands] at h
  have h1 := (List.sum_eq_zero_iff.1 h.symm) _ (List.mem_map_of_mem hrow)
  rcases row with _ | ⟨e, row⟩
  · rfl
  · exfalso
    simp only [List.map_cons, List.sum_cons] at h1
    split_ifs at h1 <;> omega

end Sliced

end Diagram
