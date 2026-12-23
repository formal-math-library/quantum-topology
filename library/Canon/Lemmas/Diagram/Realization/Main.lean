/-
Every planar code is the link diagram of a polygonal link.
-/
import Canon.Lemmas.Diagram.Realization.Planar
import Canon.Lemmas.Diagram.Realization.FromDrawing

/-!
# Planar codes are diagrams of polygonal links

The code of the diagram of a polygonal link is planar
(`Diagram.PD.IsDiagramOfPolygons.isPlanar`).  Conversely, every planar code is the link diagram
of a polygonal link in `ℝ³`, seen from above: the code has a drawing by straight segments in the
plane (`Diagram.PD.IsPlanar.exists_isDrawing`), and the closed curves of such a drawing, lifted
at the crossings, are the polygons (`Diagram.PD.IsDrawing.exists_isDiagramOfPolygons`).  So the
planar codes are exactly the link diagrams.

* `Diagram.PD.IsPlanar.exists_isDiagramOfPolygons`: the polygonal link of a planar code.
-/

namespace Diagram

namespace PD

/-- **Every planar code is the link diagram of a polygonal link.** -/
theorem IsPlanar.exists_isDiagramOfPolygons {D : PD} (hD : D.IsPlanar) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v := by
  obtain ⟨path, h⟩ := hD.exists_isDrawing
  exact h.exists_isDiagramOfPolygons

end PD

end Diagram
