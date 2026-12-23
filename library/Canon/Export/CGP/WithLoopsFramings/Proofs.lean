import Canon.Export.CGP.WithLoopsFramings.Statements
import Canon.Lemmas.Export.CGP.WithLoops

/-!
# Reframing added loops: proof
-/

open Set
open scoped ContDiff

namespace Export

/-- Loops with homotopic framings added to a ribbon graph give isotopic ribbon graphs.

Route: a union is the juxtaposition of the graph with a system of loops
(`Export.exists_isWithLoops`) and its figure is determined by the graph, the framed curves and
the colours (`Export.IsWithLoops.figure_eq`); a homotopy of the fields, put on the loop ribbons
of one union, is a smooth deformation through ribbon diagrams
(`Export.IsWithLoops.isIsotopic_of_homotopy`).  The source asserts the result without proof. -/
theorem withLoops_isIsotopic_of_framings_proved {r : ℕ} [NeZero r] {n : ℕ}
    (G : RibbonGraphB.Diagram
      (∅ : RibbonGraphB.Boundary (QuantumGroup.UnrolledSl2.WeightModuleB r)) ∅)
    (L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hcurves : ∀ i t, L'.toFun i t = L.toFun i t)
    (hdisj : IsDisjointFrom G L)
    (hframing : ∀ i, IsHomotopicThroughFramings (L.toFun i) (L.framing i) (L'.framing i))
    (c : Fin n → QuantumGroup.UnrolledSl2.WeightModuleB r) :
    (∃ Λ κ, IsWithLoops G L c Λ κ) ∧ (∃ Λ κ, IsWithLoops G L' c Λ κ) ∧
      ∀ Λ κ Λ' κ', IsWithLoops G L c Λ κ → IsWithLoops G L' c Λ' κ' → IsIsotopic Λ Λ' := by
  simp only [IsHomotopicThroughFramings] at hframing
  choose F hF hper hnt hF0 hF1 using hframing
  refine ⟨exists_isWithLoops G L hdisj c,
    exists_isWithLoops G L' (fun i t => ?_) c, fun Λ κ Λ' κ' h h' =>
      h.isIsotopic_of_homotopy hcurves F hF hper hnt hF0 hF1 h'⟩
  rw [hcurves]
  exact hdisj i t

end Export
