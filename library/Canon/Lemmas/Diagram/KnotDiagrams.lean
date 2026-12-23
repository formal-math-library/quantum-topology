/-
The knot diagrams are the diagrams of knots.
-/
import Canon.Diagram.KnotDiagram
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# Knot diagrams and knots

Every link diagram is the diagram of a link, and its number of components is that of the link.  So
the link diagrams with one component are the diagrams of knots.

## Main results

* `Diagram.PD.isKnotDiagram_iff_exists_knot`: the knot diagrams.
-/

open scoped Manifold

namespace Diagram.PD

/-- **The knot diagrams are the diagrams of knots** in `ℝ³`. -/
theorem isKnotDiagram_iff_exists_knot (P : PD) :
    P.IsKnotDiagram ↔ ∃ (o : P.Orientation)
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      P.IsDiagramOf o K := by
  refine ⟨fun h => ?_, fun ⟨o, K, hK⟩ => ⟨P.planar.out, hK.numComponents_eq⟩⟩
  obtain ⟨k, m, v, hv⟩ := P.isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, K, hK, -⟩ := hv.exists_isDiagramOf one_pos one_pos
  obtain rfl : k = 1 := hK.numComponents_eq.symm.trans h.2
  exact ⟨o, K, hK⟩

end Diagram.PD
