/-
Rasmussen's invariant of a slice knot: statement.
-/
import Canon.Knot.RasmussenInvariant
import Canon.Knot.SliceKnot

/-!
# Rasmussen's invariant vanishes on slice knots

A knot of the three-sphere that bounds a smooth disc properly embedded in the four-ball has
Rasmussen invariant zero.
-/

open scoped Manifold

namespace Knot

/-- **Rasmussen's invariant vanishes on slice knots**: the case of genus zero of Rasmussen's
Theorem 1, `|s(K)| ≤ 2 g*(K)`.  If the knot `K` of the 3-sphere is smoothly slice, that is,
bounds a smooth disc properly embedded in the 4-ball, then `s(K) = 0`.

Catalogue: qt-thm-w-rasmussen-invariant-vanishes-on-smoothly-slice-k
First proved or stated (we believe): Rasmussen (2010), Khovanov homology and the slice genus. -/
theorem rasmussenInvariant_eq_zero_of_isSlice
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : IsSlice K) :
    rasmussenInvariant K = 0 :=
  sorry

end Knot
