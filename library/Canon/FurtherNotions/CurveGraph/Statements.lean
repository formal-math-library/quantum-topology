/-
The infinite diameter of the curve graph, and the uniform translation of pseudo-Anosov classes on
it: statements.
-/
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.PseudoAnosovClass
import Canon.Surface.Punctured
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The curve graph has infinite diameter

Two theorems of Masur and Minsky on the curve graph of the surface of genus `g` with `n` punctures,
for `3 g - 3 + n ≥ 2`: it has infinite diameter, and the powers of every pseudo-Anosov mapping class
move its vertices at a linear rate that is bounded below by a constant of the surface.
-/

open Surface
open scoped Manifold

namespace ComparisonTheorems.CurveGraph

/-- **The curve graph has infinite diameter** (Masur–Minsky).  Let `S` be a closed connected
orientable surface of genus `g` with `n` points removed, where `ι` is the inclusion of `S` into the
closed surface, and let `3 g - 3 + n ≥ 2`, written `5 ≤ 3 * g + n`.  Then the curve graph of `S` is
connected, and for every `N` it has two vertices whose distance is at least `N`.  In the equivalent
form, for every vertex `a` and every `N` there is a vertex whose distance from `a` is at least `N`.

Catalogue: qt-thm-w-std-masur-minsky-infinite-diameter
First proved or stated (we believe): Kobayashi (1988), Heights of simple loops and pseudo-Anosov homeomorphisms; Masur, Minsky (1999), Geometry of the complex of curves I: Hyperbolicity. -/
theorem exists_le_dist_curveGraph {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    (ι : S → Sbar) (g n : ℕ) (hgn : 5 ≤ 3 * g + n) (hS : IsPuncturedSurface ι g n) :
    (curveGraph S).Connected ∧
      (∀ N : ℕ, ∃ a b : EssentialCurveClass S, N ≤ (curveGraph S).dist a b) ∧
        ∀ (a : EssentialCurveClass S) (N : ℕ), ∃ b, N ≤ (curveGraph S).dist a b := sorry

/-- **Pseudo-Anosov classes move the curve graph at a uniform rate** (Masur–Minsky).  Let `g` and
`n` be natural numbers with `3 g - 3 + n ≥ 2`, written `5 ≤ 3 * g + n`.  Then there is one `c > 0`
such that for every oriented surface `S` that is a closed surface of genus `g` with `n` points
removed, where `ι` is the inclusion into the closed surface, the curve graph of `S` is connected and
`d (h ^ k γ, γ) ≥ c |k|` for all pseudo-Anosov mapping classes `h` of `S`, all vertices `γ` of the
curve graph and all integers `k`.

Catalogue: qt-thm-w-std-masur-minsky-uniform-constant
First proved or stated (we believe): Masur, Minsky (1999), Geometry of the complex of curves I: Hyperbolicity. -/
theorem exists_pos_mul_abs_le_dist_curveGraphAction (g n : ℕ) (hgn : 5 ≤ 3 * g + n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S Sbar : Type) [TopologicalSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
      (o : Manifold.Orientation (𝓡 2) S) (ι : S → Sbar), IsPuncturedSurface ι g n →
      (curveGraph S).Connected ∧
        ∀ h : HomeoMod o (∅ : Set S), IsPseudoAnosovClass ι h →
          ∀ (γ : EssentialCurveClass S) (k : ℤ),
            c * |(k : ℝ)| ≤ ((curveGraph S).dist (curveGraphAction o (h ^ k) γ) γ : ℝ) := sorry

end ComparisonTheorems.CurveGraph
