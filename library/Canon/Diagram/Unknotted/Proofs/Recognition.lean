/-
Recognising the unknot among knot diagrams: the NP half, and the reduction to knottedness.
-/
import Canon.Diagram.Unknotted.Proofs
import Canon.Bridge.Proofs.Complexity.DiagramCode
import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Complexity.Decision
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.Diagram.Pieces

/-!
# Unknot recognition on knot diagrams

The instances here are the knot diagrams, measured by their number of crossings.  A knot diagram
has one component, so at most one loop without crossings, and the length of its word is bounded by
a polynomial in the number of crossings.  Restricted to these instances the unknotting problem
stays in NP, and its being in co-NP is the same as knottedness being in NP.

## Main results

* `Diagram.unknotRecognition_inNP`
* `Diagram.unknotRecognition_inNP_and_inCoNP_iff`
-/

namespace Diagram

/-- A knot diagram has at most one loop without crossings. -/
theorem PD.IsKnotDiagram.loops_le_one {D : PD} (h : D.IsKnotDiagram) : D.loops ≤ 1 := by
  have h1 := h.2
  unfold PD.numComponentsB at h1
  omega

/-- On knot diagrams the length of the word is at most a polynomial in the number of crossings. -/
theorem exists_length_code_le_numCrossings : ∃ q : Polynomial ℕ,
    ∀ D : {D : PD // D.IsKnotDiagram}, D.1.code.length ≤ q.eval D.1.numCrossings := by
  refine ⟨20 * (Polynomial.X + 2) ^ 2, fun D => (PD.CodeWord.length_code_le D.1).trans ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  have := D.2.loops_le_one
  nlinarith

/-- **Unknot recognition is in NP** on knot diagrams measured by their number of crossings: the
verifier of the unknotting problem, on fewer instances. -/
theorem unknotRecognition_inNP :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} := by
  refine CodeBridge.inNP_of_mem_NP Subtype.val ⟨Polynomial.X, fun D => ?_⟩
    exists_length_code_le_numCrossings Canon.Complexity.unknottingLanguage_mem_NP fun D => ?_
  · simpa using (Nat.le_add_right _ _).trans
      (CodeBridge.numCrossings_add_loops_le_length_code D.1)
  · rw [Set.mem_ofPred_eq, PD.isUnknotted_iff_toUnoriented]
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨U, hU, hcode⟩
      cases Canon.UnorientedDiagram.code_injective hcode
      exact hU

/-- Unknot recognition lies in NP and in co-NP exactly when knottedness lies in NP. -/
theorem unknotRecognition_inNP_and_inCoNP_iff :
    (Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted} ∧
      Complexity.InCoNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
        (fun D => D.1.numCrossings) {D | D.1.IsUnknotted}) ↔
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} :=
  ⟨fun h => h.2, fun h => ⟨unknotRecognition_inNP, h⟩⟩

end Diagram
