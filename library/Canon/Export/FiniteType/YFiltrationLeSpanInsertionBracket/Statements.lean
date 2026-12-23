/-
The steps of the filtration by Y-graphs are spanned by brackets of exactly `d` Y-graphs.
-/
import Canon.Manifold3.FiniteType

/-!
# The filtration by Y-graphs and brackets of `d` Y-graphs

A bracket of at least `d` Y-graphs in a homology sphere is a rational combination of brackets of
exactly `d` Y-graphs.
-/

open scoped Manifold ContDiff

namespace Export

/-- **The `d`-th term of the filtration by Y-graphs lies in the span of brackets of degree `d`.**
In the rational vector space on the classes of oriented integral homology spheres, for every
`e ≥ d`, in particular for `e = d`, the step `e` of the Y-graph filtration lies in the span of
the brackets of degree `d`: the alternating sums `[M, G] = ∑ (-1) ^ |S| M_S` over the subsets `S`
of `d` disjoint Y-graphs in a homology sphere `M`.

Catalogue: qt-thm-w-export-ygraphfiltration-le-span-insertionbrackets
Convention: the `d`-th term is read as spanned by brackets of at least `d` Y-graphs, so the claim is made for every `e ≥ d`, brackets of exactly `e` spanning `Manifold3.yFiltration ℚ e`. -/
theorem yFiltration_le_span_yBrackets {d e : ℕ} (h : d ≤ e) :
    Manifold3.yFiltration ℚ e ≤
      Submodule.span ℚ {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
        (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
        (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧ Manifold3.IsYBracket ℚ S κ x} :=
  sorry

end Export
