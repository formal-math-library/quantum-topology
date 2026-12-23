/-
Codes of a link of the 3-sphere whose components are numbered as those of the link.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PlaneCodeChain
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Codes with the numbering of the components of their link

A code of a link of the 3-sphere is read off a plane diagram of a link of `ℝ³`, whose curves are
numbered as the components of the link; so the components of the code can be numbered by a
bijection `e` that gives every dart the number of its curve.

## Main results

* `Diagram.PD.exists_numbered_marking`: every link of the 3-sphere has such a code.
* `Diagram.PD.trackedChain_of_numbered_markings`: two such codes of one link are joined by a
  tracked chain of Reidemeister moves, the labels being the numbers.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **Every link of the 3-sphere has a code whose components are numbered as those of the
link.** -/
theorem exists_numbered_marking
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin k)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, comp, par, hm⟩ := exists_presents D
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨P, o, e, L, D, comp, par, hL, hD, hm, he⟩

variable {P P₂ : PD} {o : P.Orientation} {o₂ : P₂.Orientation} {e : P.Component ≃ Fin k}
  {e₂ : P₂.Component ≃ Fin k}

/-- A code with such a numbering, its components labelled by their numbers, is a labelled code of
the plane diagram. -/
theorem isCodeOf_of_numbered_marking {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d) :
    D.IsCodeOf id (⟨P, o, e, e.injective⟩ : LabelledCode (Fin k)) :=
  ⟨comp, par, hm, he, by rw [Set.range_id]; exact e.surjective.range_eq⟩

/-- **Two numbered codes of one link are joined by a tracked chain.**  If two codes are read off
diagrams of one link of the 3-sphere with their components numbered as those of the link, the
codes labelled by the numbers are joined by relabellings and oriented Reidemeister moves that
carry directions and numbers. -/
theorem trackedChain_of_numbered_markings
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d)
    (h₂ : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D : PlaneDiagram k) (comp : P₂.Dart → Fin k) (par : P₂.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P₂.IsMarking o₂ D comp par ∧
        ∀ d, e₂ (P₂.componentOf d) = comp d) :
    TrackedChain (⟨P, o, e, e.injective⟩ : LabelledCode (Fin k))
      ⟨P₂, o₂, e₂, e₂.injective⟩ := by
  obtain ⟨L, D, comp, par, hK, hD, hm, he⟩ := h
  obtain ⟨L₂, D₂, comp₂, par₂, hK₂, hD₂, hm₂, he₂⟩ := h₂
  have hLL : L.IsotopicB L₂ := Knot.Link.isotopic_of_isotopic_toSphere_both hK hK₂
  obtain ⟨L', hL', hp⟩ := hD
  obtain ⟨L₂', hL₂', hp₂⟩ := hD₂
  exact PlaneDiagram.IsCodeOf.trackedChain Function.injective_id
    (numberedEquivalent_of_isotopic hp hp₂ ((hL'.symm.trans hLL).trans hL₂'))
    (isCodeOf_of_numbered_marking hm he) (isCodeOf_of_numbered_marking hm₂ he₂)

end PD

end Diagram
