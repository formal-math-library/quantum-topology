/-
Every link in Euclidean 3-space has a plane diagram.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.ExistsRegular

/-!
# Existence of plane diagrams

Every parametrized link in `ℝ³` is isotopic to a link in general position with respect to the
vertical direction (`Knot.RegularProjection.exists_isotopic_vertProj_regular`), and the vertical
projection of such a link is a plane diagram (`Diagram.PlaneDiagram.ofLink`).  Hence every link
has a plane diagram, and the set of the numbers of crossings of its diagrams is not empty.

## Main results

* `Knot.Link.exists_isProjectionOf_isotopic`: every link is isotopic to a link that is projected
  onto a plane diagram.
* `Knot.Link.exists_isDiagramOf`: every link in `ℝ³` has a plane diagram.
* `Knot.Link.nonempty_setOf_crossingNumber`: the numbers of crossings of the diagrams of a link
  form a nonempty set.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {n : ℕ}

/-- Every link in `ℝ³` is isotopic to a link whose vertical projection is a plane diagram. -/
theorem exists_isProjectionOf_isotopic
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), L.IsotopicB L' ∧ D.IsProjectionOf L' := by
  obtain ⟨L', hiso, h1, h2, h3⟩ := RegularProjection.exists_isotopic_vertProj_regular L
  exact ⟨L', Diagram.PlaneDiagram.ofLink L' h1 h2 h3, hiso,
    Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3⟩

/-- **Every link in `ℝ³` has a plane diagram.** -/
theorem exists_isDiagramOf
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L := by
  obtain ⟨L', D, hiso, hD⟩ := L.exists_isProjectionOf_isotopic
  exact ⟨D, L', hiso, hD⟩

/-- The numbers of crossings of the plane diagrams of a link in `ℝ³` form a nonempty set of
natural numbers, so that it has a least element. -/
theorem nonempty_setOf_crossingNumber
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    {c : ℕ | ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧ D.crossingNumber = c}.Nonempty := by
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  exact ⟨D.crossingNumber, D, hD, rfl⟩

end Link

end Knot
