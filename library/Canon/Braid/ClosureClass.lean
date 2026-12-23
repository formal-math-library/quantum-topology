/-
The closure of a braid, as a link type.
-/
import Canon.Braid.Closure

/-!
# The closure of a braid as a link type

The closure `β̂` of a braid `β` is an oriented link which is defined up to isotopy.  Here it is
the set of all the oriented links of `ℝ³`, with a given number of numbered components, that are
closures of `β`: one class of links.

## Main definitions

* `Braid.BraidGroup.closure β m`: the closure `β̂` of the braid `β`, as the set of its
  representatives with `m` numbered components.
-/

open scoped Manifold

namespace Braid

/-- The **closure** `β̂` of a braid `β` on `n` strands, as an oriented link type: the set of the
oriented links `L` of `ℝ³` with `m` numbered components that are isotopic to a closed braid `L'`
of a word `w` for `β`.  The closed braid is the geometric braid of `w` drawn once around a
vertical axis, so that for every `i` its `i`-th end on the top is joined to its `i`-th end on the
bottom, by arcs that run parallel to one another outside the braid.  Its component `c` starts in
the slot `f c`, at the angle `0`, and follows the strands (`ClosedBraid.strandPos`, placed in
`ℝ³` by the cylindrical coordinates `ClosedBraid.cyl`) at constant angular speed, through as
many turns as the cycle of `f c` in the permutation of the strands has slots; every slot lies in
the cycle of exactly one `f c`.  So the link is oriented along the strands of the braid.  This
is the relation `Braid.IsClosure β L`, written out.  The set consists of whole isotopy classes
and does not depend on the numbering of the components; it is empty unless `m` is the number of
cycles of the permutation of `β`.

See more: murakami-intro-volume-conjecture p.3
See more: murakami-intro-volume-conjecture p.3
Convention: a generator closes to a positive crossing; for `n = 0` the closure is the link without components; a link is parametrized in `ℝ³` with `m` numbered components and stands for an oriented link; the closure is the set of all such links of its type, in place of one class of tangles without end points. -/
def BraidGroup.closure {n : ℕ} (β : BraidGroup n) (m : ℕ) :
    Set (Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :=
  {L | ∃ (w : List (Fin (n - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      BraidGroup.mk n (FreeGroup.mk w) = β ∧
      (∃ f : Fin m → Fin n,
        (∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) ∧
        ∀ (c : Fin m) (t : ℝ),
          L' c t = ClosedBraid.cyl
            (ClosedBraid.strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t))
            (Function.minimalPeriod (strandPerm w) (f c) * t)) ∧
      L'.IsotopicB L}

end Braid
