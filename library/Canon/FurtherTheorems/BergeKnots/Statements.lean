/-
Greene's theorem on doubly primitive knots: statement.
-/
import Canon.FurtherTheorems.BergeKnots

/-!
# Doubly primitive knots are Berge knots

## Main statements

* `FurtherTheorems.BergeKnots.isBergeKnot_of_isDoublyPrimitive`: Berge's list contains every doubly
  primitive knot.
-/

open scoped Manifold

namespace FurtherTheorems.BergeKnots

/-- **Every doubly primitive knot is a Berge knot.** A knot of the 3-sphere that can be isotoped
into a Heegaard surface of genus two so as to be primitive in both handlebodies is one of the knots
that Berge enumerated.

Catalogue: qt-thm-w-part-berge-conjecture-1
See more: greene-lens-space-realization p.3 -/
theorem isBergeKnot_of_isDoublyPrimitive
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsDoublyPrimitive K) : IsBergeKnot K :=
  sorry

end FurtherTheorems.BergeKnots
