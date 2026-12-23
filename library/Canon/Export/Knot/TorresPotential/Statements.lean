import Canon.Diagram.NumberedDiagram
import Canon.Knot.LinkingNumber
import Canon.LinkPoly.ConwayPotential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Torres formula for the Conway potential function
-/

open scoped Manifold
open Complex

namespace Export

/-- The Torres formula: for a link `L'` whose last component is deleted to give `L`, the Conway
potential of `L'` at variables `v` with `0` on that component is
`exp (∑ lᵢ vᵢ) - exp (-∑ lᵢ vᵢ)` times the potential of `L` at `v`, where `lᵢ` is the linking
number of the `i`-th component with the deleted one.

Catalogue: qt-thm-w-export-apply-of-component-one
Convention: the deleted component is numbered last; a link has at least one other component; each potential is read off any diagram that draws the numbered components, the variable of a component being the exponential of its coordinate. -/
theorem conwayPotential_snoc_zero {n : ℕ} (hn : 0 < n)
    (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (D' : Diagram.PD) (o' : D'.Orientation) (e' : D'.Component ≃ Fin (n + 1))
    (hD' : D'.IsNumberedDiagramOfSphere o' L' e')
    (D : Diagram.PD) (o : D.Orientation) (e : D.Component ≃ Fin n)
    (hD : D.IsNumberedDiagramOfSphere o (L'.sublink Fin.castSuccEmb) e)
    (v : Fin n → ℂ) (hv : ∀ i, exp (v i) ≠ exp (-v i)) :
    LinkPoly.conwayPotential D' o'
        (fun c => Units.mk0 (exp ((Fin.snoc v 0 : Fin (n + 1) → ℂ) (e' c))) (exp_ne_zero _)) =
      (exp (∑ i, (L'.sphereLinkingNumber i.castSucc (Fin.last n) : ℂ) * v i) -
          exp (-∑ i, (L'.sphereLinkingNumber i.castSucc (Fin.last n) : ℂ) * v i)) *
        LinkPoly.conwayPotential D o (fun c => Units.mk0 (exp (v (e c))) (exp_ne_zero _)) := sorry

end Export
