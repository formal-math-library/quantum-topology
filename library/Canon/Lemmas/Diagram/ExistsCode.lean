/-
Every link has an oriented planar code.
-/
import Canon.Diagram.Presents
import Canon.Knot.CrossingNumber
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Every link has an oriented code

Every link in `ℝ³` is isotopic to a link whose vertical projection is a plane diagram, and every
plane diagram is presented by an oriented planar code.  Hence every link in `ℝ³`, and every link
in the 3-sphere, has a diagram in the combinatorial sense, and the crossing number of a link in
`ℝ³` is the least number of crossings of such a code.

## Main results

* `Diagram.PD.exists_isDiagramOf_link`: every link in `ℝ³` has an oriented code.
* `Diagram.PD.exists_isDiagramOfSphere_link`: every link in the 3-sphere has an oriented code.
* `Diagram.PD.isLeast_numCrossings_crossingNumber`: the crossing number of a link in `ℝ³` is the
  least number of crossings of its oriented codes.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- **Every link in `ℝ³` has an oriented code.** -/
theorem exists_isDiagramOf_link {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L := by
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, comp, par, h⟩ := exists_marking D
  exact ⟨P, o, D, ⟨comp, par, h⟩, hD⟩

/-- **Every link in the 3-sphere has an oriented code.** -/
theorem exists_isDiagramOfSphere_link {k : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨P, o, h⟩ := exists_isDiagramOf_link L
  exact ⟨P, o, L, hL, h⟩

/-- The crossing number of a link in `ℝ³` is the number of crossings of one of its oriented
codes. -/
theorem exists_isDiagramOf_numCrossings_eq {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧
      P.numCrossings = Knot.crossingNumber L := by
  obtain ⟨D, hD, hc⟩ := Nat.sInf_mem L.nonempty_setOf_crossingNumber
  obtain ⟨P, o, comp, par, h⟩ := exists_marking D
  have hP : P.Presents o D := ⟨comp, par, h⟩
  exact ⟨P, o, ⟨D, hP, hD⟩, hP.numCrossings_eq.trans hc⟩

/-- The crossing number of a link in `ℝ³` is the least number of crossings of its oriented
codes. -/
theorem isLeast_numCrossings_crossingNumber {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    IsLeast {c : ℕ | ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.numCrossings = c}
      (Knot.crossingNumber L) := by
  constructor
  · obtain ⟨P, o, hP, hc⟩ := exists_isDiagramOf_numCrossings_eq L
    exact ⟨P, o, hP, hc⟩
  · rintro _ ⟨P, o, ⟨D, h1, h2⟩, rfl⟩
    exact Nat.sInf_le ⟨D, h2, h1.numCrossings_eq.symm⟩

end PD

end Diagram
