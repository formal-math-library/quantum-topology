/-
Example words of sliced diagrams of bottom tangles.
-/
import Canon.Diagram.BottomTangle

/-!
# Example diagrams of bottom tangles

Sliced words of a few small bottom tangles, used by the tests of the notions built on
`Diagram.Sliced.IsBottomTangle`, and general lemmas on pasting a row below a sliced word.

* `Diagram.Sliced.BottomWord.trivial n`: `n` maxima side by side, the trivial bottom tangle.
* `Diagram.Sliced.BottomWord.kink`, `kinkNeg`: one arc with a positive, respectively negative,
  curl.
* `Diagram.Sliced.BottomWord.kinkLeft`: one arc with a positive curl drawn on the other side.
* `Diagram.Sliced.BottomWord.zigzag`: one arc with a zigzag, a diagram of the trivial bottom
  tangle in which the arc runs through a minimum from left to right.
* `Diagram.Sliced.BottomWord.curl`: one arc with a negative curl that runs through a minimum.
* `Diagram.Sliced.BottomWord.clasp`, `claspNeg`: two arcs clasped together, whose closure is a
  Hopf link.
* `Diagram.Sliced.BottomWord.reidemeisterTwo`, `reidemeisterTwoNeg`: two arcs with two crossings
  that cancel, diagrams of the trivial two-component bottom tangle.
* `Diagram.Sliced.BottomWord.trefoil`: one arc with three crossings, whose closure is the
  left-handed trefoil.
-/

namespace Diagram

namespace Sliced

/-- A word stays sliced when a row that fits its bottom is pasted below it. -/
theorem isSliced_append_singleton {w : List (List Elementary)} {s : List Elementary} {m t : ℕ}
    (h : IsSliced w m t) (hs : simpleEnds s true = m) (b : ℕ) (hb : simpleEnds s false = b) :
    IsSliced (w ++ [s]) b t := by
  induction w generalizing t with
  | nil =>
    have h' : m = t := h
    exact ⟨hs.trans h', hb.symm⟩
  | cons r w ih => exact ⟨h.1, ih h.2⟩

/-- A row of `n` minima has `2 * n` ends on top. -/
theorem simpleEnds_replicate_min_true (n : ℕ) :
    simpleEnds (List.replicate n Elementary.min) true = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : simpleEnds (Elementary.min :: List.replicate n Elementary.min) true =
        2 + simpleEnds (List.replicate n Elementary.min) true := by
      simp [simpleEnds, Elementary.ends]
    rw [List.replicate_succ, h, ih]
    omega

/-- A row of `n` minima has no ends at the bottom. -/
theorem simpleEnds_replicate_min_false (n : ℕ) :
    simpleEnds (List.replicate n Elementary.min) false = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : simpleEnds (Elementary.min :: List.replicate n Elementary.min) false =
        0 + simpleEnds (List.replicate n Elementary.min) false := by
      simp [simpleEnds, Elementary.ends]
    rw [List.replicate_succ, h, ih]

namespace BottomWord

open Elementary

/-- The diagram of the trivial `n`-component bottom tangle: `n` maxima side by side. -/
def trivial (n : ℕ) : List (List Elementary) := [List.replicate n max]

/-- A diagram of the one-component bottom tangle with one positive curl. -/
def kink : List (List Elementary) := [[max, max], [id, crossPos, id], [id, id, min]]

/-- A diagram of the one-component bottom tangle with one negative curl. -/
def kinkNeg : List (List Elementary) := [[max, max], [id, crossNeg, id], [id, id, min]]

/-- A diagram of the one-component bottom tangle with one positive curl, drawn on the left: the
curl goes around the left maximum, and both strands are directed downwards at the crossing. -/
def kinkLeft : List (List Elementary) := [[max, max], [id, crossPos, id], [min, id, id]]

/-- A diagram of the trivial one-component bottom tangle with a zigzag: the arc goes up to a
maximum, down to a minimum on the right of its end points and up to a second maximum.  Directed
from its right end point to its left one, it runs from left to right through the second maximum
and through the minimum. -/
def zigzag : List (List Elementary) := [[max], [id, max, id], [id, id, min]]

/-- A diagram of the one-component bottom tangle with one negative curl that runs through a
minimum: two maxima, a `crossPos` crossing of the two inner strands, and a minimum that joins
them.  At the crossing one strand is directed upwards and the other downwards. -/
def curl : List (List Elementary) := [[max, max], [id, crossPos, id], [id, min, id]]

/-- A diagram of the clasp, the two-component bottom tangle whose two arcs are hooked into each
other by two `crossPos` crossings. -/
def clasp : List (List Elementary) := [[max, max], [id, crossPos, id], [id, crossPos, id]]

/-- The diagram of the clasp with both crossings changed. -/
def claspNeg : List (List Elementary) := [[max, max], [id, crossNeg, id], [id, crossNeg, id]]

/-- A diagram of the trivial two-component bottom tangle with two crossings that cancel: two
maxima, a `crossPos` crossing of the two inner strands and a `crossNeg` crossing that undoes it.
It differs from the diagram of two maxima side by side by a Reidemeister move of the second
kind. -/
def reidemeisterTwo : List (List Elementary) :=
  [[max, max], [id, crossPos, id], [id, crossNeg, id]]

/-- The diagram of the two arcs with two cancelling crossings taken in the other order: a
`crossNeg` crossing of the two inner strands and a `crossPos` crossing that undoes it. -/
def reidemeisterTwoNeg : List (List Elementary) :=
  [[max, max], [id, crossNeg, id], [id, crossPos, id]]

/-- A diagram of a one-component bottom tangle with three crossings, whose closure is the
left-handed trefoil: two maxima, three `crossNeg` crossings of the two inner strands, and a minimum
that joins the two strands on the right. -/
def trefoil : List (List Elementary) :=
  [[max, max], [id, crossNeg, id], [id, crossNeg, id], [id, crossNeg, id], [id, id, min]]

end BottomWord

end Sliced

end Diagram
