/-
The infinite diameter of the curve graph: statement.
-/
import Canon.FurtherTheorems.CurveGraphDiameter
import Canon.Surface.Punctured
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The infinite diameter of the curve graph: statement

* `FurtherTheorems.CurveGraphDiameter.exists_lt_dist_curveGraph`: the curve graph of a surface of
  finite type has infinite diameter, unless the surface is a sphere with at most three punctures
  (Masur–Minsky).
-/

open Surface

namespace FurtherTheorems.CurveGraphDiameter

/-- **The curve graph has infinite diameter** (Masur–Minsky).  Let `S` be a closed connected
orientable surface of genus `g` with `n` points removed, where `ι` is the inclusion of `S` into the
closed surface.

If `3 g - 3 + n ≥ 2`, written `5 ≤ 3 * g + n`, then the curve graph of `S` is connected, so that its
path metric is finite, and for every `N` it has two vertices whose distance is greater than `N`.

The other surfaces than the spheres with at most three punctures are the tori with at most one
puncture and the sphere with four punctures.  On these the same holds for the graph in which the
edges join the classes of curves that meet as little as possible.

Catalogue: qt-thm-w-part-masur-minsky-curve-complex-1 -/
theorem exists_lt_dist_curveGraph {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    (ι : S → Sbar) (g n : ℕ) (hS : IsPuncturedSurface ι g n) :
    (5 ≤ 3 * g + n → (curveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (curveGraph S).dist a b) ∧
    (g = 1 ∧ n ≤ 1 ∨ g = 0 ∧ n = 4 → (sporadicCurveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (sporadicCurveGraph S).dist a b) := sorry

end FurtherTheorems.CurveGraphDiameter
