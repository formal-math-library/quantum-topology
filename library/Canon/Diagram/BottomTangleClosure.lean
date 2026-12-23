/-
The closure of a bottom tangle as a sliced link diagram with numbered, directed components.
-/
import Canon.Diagram.BottomTangle
import Canon.Lemmas.Diagram.BottomWords

/-!
# The closure of a bottom tangle

The closure of an `n`-component bottom tangle `T = T₁ ∪ … ∪ Tₙ` is the framed link with `n`
components obtained by closing every arc `Tᵢ` with a cup below the bottom line, which joins the
two end points of `Tᵢ`.  Its components are numbered and directed: the `i`-th one is the arc `Tᵢ`
closed up, directed as `Tᵢ` is, and the link is framed as the tangle is.  For a bottom tangle
drawn by a sliced word, this file gives the sliced diagram of the closure together with its
components.

## Main definitions

* `Diagram.Sliced.bottomClosure w n h`: the sliced link diagram of the closure of the bottom
  tangle drawn by `w`, and its `n` components, each as the list of the ends through which it
  enters the pieces it meets when it is followed once around in its direction.
-/

namespace Diagram

namespace Sliced

/-- The closure of the `n`-component bottom tangle drawn by the sliced word `w`, as a sliced
link diagram with `n` numbered and directed components.  The first entry is the closed word: `w`
with a row of `n` minima pasted below it, one cup under each pair of neighbouring end points, so
that the `i`-th cup joins the two end points of the `i`-th arc of the tangle and closes it to a
circle; it is a sliced diagram without end points.  The second entry lists the components: the
`i`-th one is the strand of the closed word that enters the `i`-th cup at its left end, followed
once around, as the list of the ends at which it enters the pieces it meets.  It leaves the cup
at the right end point of the `i`-th arc, where that arc starts, runs along the arc to its left
end point and comes back to the cup: the `i`-th component is the `i`-th arc closed up, with the
direction of that arc.  The closed word carries its blackboard framing, which on each component
is that of the arc it closes.

See more: habiro-le-unified-simple-lie p.19
See more: habiro-unified-wrt p.14
See more: habiro-unified-wrt p.15
See more: habiro-le-unified-simple-lie p.19
Convention: the link in the 3-sphere is given by a sliced drawing with its blackboard framing; arcs, end points and components are counted from `0`, the arc `i` joining the end points `2 * i` and `2 * i + 1` and running from the right one to the left one, as in `Diagram.Sliced.IsBottomTangle`; an end is a triple of a row, a side (`true` for the top) and a place in the row. -/
def bottomClosure (w : List (List Elementary)) (n : ℕ) (h : IsBottomTangle w n) :
    {v : List (List Elementary) // IsSliced v 0 0} × (Fin n → List (ℕ × Bool × ℕ)) :=
  (⟨w ++ [List.replicate n Elementary.min],
      isSliced_append_singleton h.1 (simpleEnds_replicate_min_true n) 0
        (simpleEnds_replicate_min_false n)⟩,
    fun i => orbit (w ++ [List.replicate n Elementary.min]) (w.length, true, 2 * i))

end Sliced

end Diagram
