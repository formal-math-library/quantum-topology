/-
The finger move before a step of Vogel's reduction.
-/
import Canon.Lemmas.Diagram.FingerMove
import Canon.Lemmas.Diagram.SphereKit

/-!
# A finger across the face of a defect

Before Vogel's step is made on a diagram, an isotopy brings the two arcs of the defect next to
each other, so that a segment across the face joins them.

## Main result

* `Diagram.PD.IsDefectPair.exists_isPushSite`.
-/

namespace Diagram

namespace PD

/-- A diagram of a code with a defect is sphere isotopic to one with a push site at the defect. -/
theorem IsDefectPair.exists_isPushSite {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {x e : P.Dart} (hd : P.IsDefectPair o x e) (hP : P.Presents o D) :
    ∃ (D' : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (s t : ℝ),
      D.SphereIsotopic D' ∧ P.IsMarking o D' comp par ∧ D'.IsPushSite o comp par x e s t := by
  obtain ⟨comp, par, h⟩ := hP
  obtain ⟨D', s, t, hiso, h', hsite⟩ := hd.exists_finger h
  exact ⟨D', comp, par, s, t, hiso.sphereIsotopic, h', hsite⟩

end PD

end Diagram
