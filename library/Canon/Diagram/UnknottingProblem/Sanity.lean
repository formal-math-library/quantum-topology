/-
Tests for the unknotting problem.
-/
import Canon.Diagram.UnknottingProblem
import Canon.Diagram.KnottednessProblem
import Canon.Diagram.KnotDiagram.Sanity

/-!
# Tests for `Diagram.unknottingProblem`

* Instances with answer yes: the trivial knot diagram and the two diagrams of the unknot with one
  crossing.
* Instances with answer no: the standard diagrams of a trefoil and of the figure-eight knot, which
  are knot diagrams and are not unknotted; the Hopf diagram, two loops and the empty diagram,
  which are not knot diagrams.
* The answer is yes exactly when the diagram is unknotted, an unknotted diagram being a knot
  diagram; on the knot diagrams, the answer is the opposite of that of the knottedness problem.
* The answer is yes exactly when the diagram is a knot diagram and some polygonal link with this
  diagram is ambient isotopic to the round circle.
* Sizes: `0` for the trivial knot diagram, `1` for the curl, `3` for the trefoil, `2` for the
  Hopf diagram, `4` for five loops, `-1` for the empty diagram, `4` for the trefoil with a loop
  beside it and `3` for two disjoint curls.  A loop added beside a diagram adds one to the size.
* On a knot diagram the size is the number of crossings.  The trivial knot diagram is the only
  instance of size `0`, and the size is less than the length of the word of the diagram.
* The answer and the size do not depend on the labelling of the crossings and of their darts.
-/

namespace Diagram

open PD Example

/-! ### The answer -/

/-- The trivial knot diagram is an instance with answer yes. -/
theorem unknot_mem_unknottingProblem : unknot ∈ unknottingProblem.1 :=
  ⟨isKnotDiagram_unknot, Unknotted.isUnknotted_unknot⟩

/-- The diagram of the unknot with one positive crossing is an instance with answer yes. -/
theorem kink_mem_unknottingProblem : kink ∈ unknottingProblem.1 :=
  ⟨isKnotDiagram_kink, Unknotted.isUnknotted_kink⟩

/-- The diagram of the unknot with one negative crossing is an instance with answer yes. -/
theorem kinkNeg_mem_unknottingProblem : kinkNeg ∈ unknottingProblem.1 :=
  ⟨isKnotDiagram_kinkNeg, Unknotted.isUnknotted_kinkNeg⟩

/-- The standard diagram of the left-handed trefoil, a knot diagram that is not unknotted, is an
instance with answer no. -/
theorem trefoilLeft_notMem_unknottingProblem : trefoilLeft ∉ unknottingProblem.1 :=
  fun h => Unknotted.not_isUnknotted_trefoilLeft h.2

/-- The standard diagram of the figure-eight knot is an instance with answer no. -/
theorem figureEight_notMem_unknottingProblem : figureEight ∉ unknottingProblem.1 :=
  fun h => Unknotted.not_isUnknotted_figureEight h.2

/-- The Hopf diagram, two loops and the empty diagram, which are not knot diagrams, are instances
with answer no. -/
theorem hopf_notMem_unknottingProblem :
    hopf ∉ unknottingProblem.1 ∧ unlink 2 ∉ unknottingProblem.1 ∧
      Example.empty ∉ unknottingProblem.1 :=
  ⟨fun h => not_isKnotDiagram_hopf h.1, fun h => not_isKnotDiagram_twoLoops h.1,
    fun h => not_isKnotDiagram_empty h.1⟩

/-- The answer is yes exactly on the unknotted diagrams: an unknotted diagram is a knot
diagram, so the first half of the question is implied by the second. -/
theorem unknottingProblem_fst : unknottingProblem.1 = {D | D.IsUnknotted} :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨isKnotDiagram_of_isUnknotted h, h⟩⟩

/-- On the knot diagrams the unknotting problem and the knottedness problem have opposite
answers. -/
theorem mem_unknottingProblem_iff_notMem_knottednessProblem (D : {D : PD // D.IsKnotDiagram}) :
    D.1 ∈ unknottingProblem.1 ↔ D ∉ knottednessProblem :=
  ⟨fun h hD => hD h.2, fun h => ⟨D.2, not_not.1 h⟩⟩

/-- The answer is yes exactly when the diagram is a knot diagram and some polygonal link with
this diagram is ambient isotopic to the round circle, the unit circle of the horizontal plane of
height `0`. -/
theorem mem_unknottingProblem_iff_ambientIsotopic (D : PD) :
    D ∈ unknottingProblem.1 ↔ D.IsKnotDiagram ∧
      ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.IsDiagramOfPolygons v ∧ Knot.AmbientIsotopic (polygonCarrier v)
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} :=
  and_congr Iff.rfl Unknotted.isUnknotted_iff_ambientIsotopic_circle

/-! ### The size -/

/-- The trivial knot diagram has size `0`. -/
theorem unknottingProblem_snd_unknot : unknottingProblem.2 unknot = 0 :=
  crossingMeasure_oneLoop

/-- The empty diagram has size `-1`. -/
theorem unknottingProblem_snd_empty : unknottingProblem.2 Example.empty = -1 :=
  crossingMeasure_emptyDiagram

/-- Five loops have size `4`: each component without crossings counts. -/
theorem unknottingProblem_snd_unlink_five : unknottingProblem.2 (unlink 5) = 4 :=
  crossingMeasure_fiveLoops

/-- The diagram of the unknot with one crossing has size `1`, and the standard diagram of the
trefoil has size `3`. -/
theorem unknottingProblem_snd_kink :
    unknottingProblem.2 kink = 1 ∧ unknottingProblem.2 trefoilLeft = 3 :=
  ⟨crossingMeasure_kink, crossingMeasure_trefoilLeft⟩

/-- The Hopf diagram has size `2`: it has two crossings and is connected, although its link has
two components. -/
theorem unknottingProblem_snd_hopf : unknottingProblem.2 hopf = 2 :=
  crossingMeasure_hopf

/-- The trefoil diagram with a loop beside it has size `4`, and two disjoint curls have size
`3`: the connected components of the diagram are counted. -/
theorem unknottingProblem_snd_trefoilWithLoop :
    unknottingProblem.2 trefoilWithLoopDiagram = 4 ∧ unknottingProblem.2 twoCurlsDiagram = 3 :=
  ⟨crossingMeasure_trefoilWithLoopDiagram, crossingMeasure_twoCurlsDiagram⟩

/-- A loop added beside a diagram adds one to its size: the components without crossings
count. -/
theorem unknottingProblem_snd_add_loop (D : PD) :
    unknottingProblem.2 { D with loops := D.loops + 1 } = unknottingProblem.2 D + 1 := by
  have h : PD.numPieces { D with loops := D.loops + 1 } = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c => D.ball_loops_add 1 c D.numCrossings)
  have h1 := crossingMeasure_add_one { D with loops := D.loops + 1 }
  have h2 := crossingMeasure_add_one D
  rw [h] at h1
  show PD.crossingMeasure _ = D.crossingMeasure + 1
  push_cast at h1 h2
  omega

/-- On a knot diagram the size is the number of crossings. -/
theorem unknottingProblem_snd_of_isKnotDiagram {D : PD} (h : D.IsKnotDiagram) :
    unknottingProblem.2 D = D.numCrossings :=
  crossingMeasure_eq_numCrossings_of_isKnotDiagram h

/-- The trivial knot diagram, an instance with answer yes, is the only instance of size `0`. -/
theorem unknottingProblem_snd_eq_zero_iff (D : PD) : unknottingProblem.2 D = 0 ↔ D = unknot :=
  D.crossingMeasure_eq_zero_iff

/-- The size of an instance is less than the length of the word that writes the diagram, and
that length is bounded by a polynomial in the size. -/
theorem unknottingProblem_snd_lt_length_code (D : PD) :
    unknottingProblem.2 D < D.code.length ∧
      (D.code.length : ℤ) ≤ 10 * (unknottingProblem.2 D + 2) ^ 2 :=
  ⟨D.crossingMeasure_lt_length_code, D.length_code_le_crossingMeasure⟩

/-! ### Invariance -/

/-- The answer and the size do not depend on the labelling of the crossings and of the darts at
each crossing. -/
theorem unknottingProblem_of_iso {D D' : PD} (h : D.Iso D') :
    (D ∈ unknottingProblem.1 ↔ D' ∈ unknottingProblem.1) ∧
      unknottingProblem.2 D = unknottingProblem.2 D' :=
  ⟨and_congr (isKnotDiagram_iff_of_iso h) (Unknotted.isUnknotted_iff_of_iso h),
    crossingMeasure_eq_of_iso h⟩

end Diagram
