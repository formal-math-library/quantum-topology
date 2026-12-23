/-
Brackets of at least `d` Y-graphs are combinations of brackets of exactly `d` Y-graphs.
-/
import Canon.Export.FiniteType.YFiltrationLeSpanInsertionBracket.Statements
import Canon.Lemmas.Manifold3.YFiltrationAntitone

/-!
# The `d`-th term of the Y-graph filtration is spanned by brackets of degree `d`: proof

## Main results

* `Export.yFiltration_le_span_yBrackets_proved`
-/

open scoped Manifold ContDiff

namespace Export

/-- A bracket of at least `d` Y-graphs lies in the span of the brackets of exactly `d`.

Route: `Manifold3.antitone_yFiltration`. A bracket of `d + 1` Y-graphs is the bracket of its
first `d` members minus a bracket of `d` Y-graphs in the result of surgery on the last one
(`Manifold3.IsYBracket.mem_yFiltration_of_succ`); iterate, the brackets of exactly `d` spanning
`Manifold3.yFiltration ℚ d` by definition. -/
theorem yFiltration_le_span_yBrackets_proved {d e : ℕ} (h : d ≤ e) :
    Manifold3.yFiltration ℚ e ≤
      Submodule.span ℚ {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
        (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
        (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧ Manifold3.IsYBracket ℚ S κ x} :=
  Manifold3.antitone_yFiltration ℚ h

end Export
