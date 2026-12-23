import Canon.Export.CGP.FramingHomotopy
import Canon.Export.CGP.SpaceGraph
import Canon.QuantumGroup.UnrolledTensor

/-!
# Reframing added loops

Statement that loops added to a ribbon graph with homotopic framings give isotopic ribbon graphs.
-/

open Set
open scoped ContDiff

namespace Export

/-- **Homotopic framings.** Let `G` be a closed ribbon graph in space coloured by weight modules,
and `L`, `L'` two framed links with the same components, all disjoint from `G`, such that on each
component the framing of `L'` is homotopic to that of `L` through framings of that component.
Then for all colours `c i` the unions `G ∪ L` and `G ∪ L'` exist, and any two such unions are
isotopic as coloured ribbon graphs.

Catalogue: qt-thm-w-export-withloops-isisotopic-of-framings
Convention: space is the open cube `(0,1)³`; homotopic through framings is `Export.IsHomotopicThroughFramings`, a smooth family of nowhere tangent periodic fields. -/
theorem withLoops_isIsotopic_of_framings {r : ℕ} [NeZero r] {n : ℕ}
    (G : RibbonGraphB.Diagram
      (∅ : RibbonGraphB.Boundary (QuantumGroup.UnrolledSl2.WeightModuleB r)) ∅)
    (L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hcurves : ∀ i t, L'.toFun i t = L.toFun i t)
    (hdisj : IsDisjointFrom G L)
    (hframing : ∀ i, IsHomotopicThroughFramings (L.toFun i) (L.framing i) (L'.framing i))
    (c : Fin n → QuantumGroup.UnrolledSl2.WeightModuleB r) :
    (∃ Λ κ, IsWithLoops G L c Λ κ) ∧ (∃ Λ κ, IsWithLoops G L' c Λ κ) ∧
      ∀ Λ κ Λ' κ', IsWithLoops G L c Λ κ → IsWithLoops G L' c Λ' κ' → IsIsotopic Λ Λ' := sorry

end Export
