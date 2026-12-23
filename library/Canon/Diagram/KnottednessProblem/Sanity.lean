/-
Tests for the knottedness problem.
-/
import Canon.Diagram.KnottednessProblem
import Canon.Diagram.KnotDiagram.Sanity

/-!
# Tests for `Diagram.knottednessProblem`

* Instances with answer yes: the standard diagrams of the two trefoils and of the figure-eight
  knot.
* Instances with answer no: the trivial knot diagram and the two diagrams of the unknot with one
  crossing.  So a diagram with crossings may have answer no, and every knot diagram with at most
  one crossing has answer no.
* The instances with answer no are the unknotted knot diagrams: the complement of the problem is
  the problem of recognising the unknot.
* The answer is yes exactly when no polygonal link with the given diagram is ambient isotopic to
  the round circle: the knot drawn by the diagram is not trivial.  Such polygons exist: every
  instance is the link diagram of a closed polygon in space.
* A Fox colouring modulo an odd number with two colours is a certificate for the answer yes; the
  figure-eight knot has answer yes although all its Fox colourings modulo `3` are constant.
* The answer does not depend on the labelling of the crossings and of their darts, and a knot
  diagram and its mirror image have the same answer.
-/

namespace Diagram

open PD Example

/-! ### Instances -/

/-- The standard diagram of the left-handed trefoil is an instance with answer yes. -/
theorem trefoilLeft_mem_knottednessProblem :
    (⟨trefoilLeft, isKnotDiagram_trefoilLeft⟩ : {D : PD // D.IsKnotDiagram}) ∈
      knottednessProblem :=
  Unknotted.not_isUnknotted_trefoilLeft

/-- The standard diagram of the right-handed trefoil is an instance with answer yes. -/
theorem trefoilRight_mem_knottednessProblem :
    (⟨trefoilRight, isKnotDiagram_trefoilRight⟩ : {D : PD // D.IsKnotDiagram}) ∈
      knottednessProblem :=
  Unknotted.not_isUnknotted_trefoilRight

/-- The trivial knot diagram is an instance with answer no. -/
theorem unknot_notMem_knottednessProblem :
    (⟨unknot, isKnotDiagram_unknot⟩ : {D : PD // D.IsKnotDiagram}) ∉ knottednessProblem :=
  fun h => h Unknotted.isUnknotted_unknot

/-- The diagram of the unknot with one positive crossing is an instance with answer no: a
diagram with a crossing need not be knotted. -/
theorem kink_notMem_knottednessProblem :
    (⟨kink, isKnotDiagram_kink⟩ : {D : PD // D.IsKnotDiagram}) ∉ knottednessProblem :=
  fun h => h Unknotted.isUnknotted_kink

/-- The diagram of the unknot with one negative crossing is an instance with answer no. -/
theorem kinkNeg_notMem_knottednessProblem :
    (⟨kinkNeg, isKnotDiagram_kinkNeg⟩ : {D : PD // D.IsKnotDiagram}) ∉ knottednessProblem :=
  fun h => h Unknotted.isUnknotted_kinkNeg

/-- Every knot diagram with at most one crossing has answer no: it is the trivial knot diagram or
a relabelling of one of the two diagrams of the unknot with one crossing. -/
theorem notMem_knottednessProblem_of_numCrossings_le_one (D : {D : PD // D.IsKnotDiagram})
    (h : D.1.numCrossings ≤ 1) : D ∉ knottednessProblem := by
  intro hD
  apply hD
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [(isKnotDiagram_and_numCrossings_eq_zero_iff D.1).1 ⟨D.2, h0⟩]
    exact Unknotted.isUnknotted_unknot
  · rcases iso_kink_or_kinkNeg_of_isKnotDiagram D.2 h1 with hiso | hiso
    · exact (Unknotted.isUnknotted_iff_of_iso hiso).2 Unknotted.isUnknotted_kink
    · exact (Unknotted.isUnknotted_iff_of_iso hiso).2 Unknotted.isUnknotted_kinkNeg

/-! ### The answer -/

/-- The instances with answer no are the unknotted knot diagrams: the complement of the
knottedness problem is the problem of recognising the unknot. -/
theorem compl_knottednessProblem :
    knottednessProblemᶜ = {D : {D : PD // D.IsKnotDiagram} | D.1.IsUnknotted} := by
  ext D
  exact not_not

/-- The answer is yes exactly when the knot drawn by the diagram is not trivial: no polygonal
link with the given diagram is ambient isotopic to the round circle, the unit circle of the
horizontal plane of height `0`. -/
theorem mem_knottednessProblem_iff_forall_not_ambientIsotopic (D : {D : PD // D.IsKnotDiagram}) :
    D ∈ knottednessProblem ↔
      ∀ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.1.IsDiagramOfPolygons v → ¬ Knot.AmbientIsotopic (polygonCarrier v)
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  constructor
  · intro hD k m v hv hiso
    exact hD (Unknotted.isUnknotted_iff_ambientIsotopic_circle.2 ⟨k, m, v, hv, hiso⟩)
  · intro hall hD
    obtain ⟨k, m, v, hv, hiso⟩ := Unknotted.isUnknotted_iff_ambientIsotopic_circle.1 hD
    exact hall k m v hv hiso

/-- The polygons of the previous test exist: every instance is the link diagram of a closed
polygon in space, and when the answer is yes this polygon is not ambient isotopic to the round
circle. -/
theorem exists_not_ambientIsotopic_of_mem_knottednessProblem
    (D : {D : PD // D.IsKnotDiagram}) :
    (∃ (m : Fin 1 → ℕ) (v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.1.IsDiagramOfPolygons v) ∧
      (D ∈ knottednessProblem → ∃ (m : Fin 1 → ℕ)
        (v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.1.IsDiagramOfPolygons v ∧ ¬ Knot.AmbientIsotopic (polygonCarrier v)
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}) := by
  obtain ⟨m, v, hv⟩ := (isKnotDiagram_iff_exists_isDiagramOfPolygons D.1).1 D.2
  exact ⟨⟨m, v, hv⟩, fun hD => ⟨m, v, hv,
    (mem_knottednessProblem_iff_forall_not_ambientIsotopic D).1 hD 1 m v hv⟩⟩

/-- A certificate for the answer yes: a Fox colouring of the diagram modulo an odd number that
uses two colours. -/
theorem mem_knottednessProblem_of_foxColouring (D : {D : PD // D.IsKnotDiagram}) {N : ℕ}
    (hN : Odd N) (c : D.1.FoxColouring N) (hc : ∃ d d', c.dart d ≠ c.dart d') :
    D ∈ knottednessProblem :=
  PD.not_isUnknotted_of_foxColouring hN c hc

/-- The certificate by Fox colourings modulo `3` is not complete: the standard diagram of the
figure-eight knot has answer yes, and each of its Fox colourings modulo `3` uses one colour. -/
theorem figureEight_mem_knottednessProblem :
    (⟨figureEight, isKnotDiagram_figureEight⟩ : {D : PD // D.IsKnotDiagram}) ∈
        knottednessProblem ∧
      ∀ (c : figureEight.FoxColouring 3) (d d' : figureEight.Dart), c.dart d = c.dart d' :=
  ⟨Unknotted.not_isUnknotted_figureEight, FoxColouring.dart_eq_of_figureEight_three⟩

/-! ### Invariance -/

/-- The answer does not depend on the labelling of the crossings and of the darts at each
crossing. -/
theorem mem_knottednessProblem_iff_of_iso {D D' : {D : PD // D.IsKnotDiagram}}
    (h : D.1.Iso D'.1) : D ∈ knottednessProblem ↔ D' ∈ knottednessProblem :=
  not_congr (Unknotted.isUnknotted_iff_of_iso h)

/-- A knot diagram and its mirror image have the same answer. -/
theorem mirror_mem_knottednessProblem_iff (D : {D : PD // D.IsKnotDiagram}) :
    (⟨D.1.mirror, (isKnotDiagram_mirror D.1).2 D.2⟩ : {D : PD // D.IsKnotDiagram}) ∈
      knottednessProblem ↔ D ∈ knottednessProblem :=
  not_congr Unknotted.isUnknotted_mirror_iff

end Diagram
