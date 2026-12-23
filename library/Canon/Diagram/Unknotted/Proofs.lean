import Canon.Bridge.Proofs.Complexity.DiagramCode
import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Diagram.Unknotted.Statements
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.Diagram.Pieces
import Canon.Other.Proofs.Lemmas.Complexity.UnknottingInNP

/-!
# Proofs: the complexity of recognising the unknot
-/

namespace Diagram

/-- **The unknotting problem is in NP.**

Route: the unknotting problem for unoriented codes with the over strands on the odd slots is in NP
by `Canon.Complexity.unknottingLanguage_mem_NP`, whose certificate is that of Hass, Lagarias and
Pippenger, a vertex normal disc in a triangulated exterior read from the diagram. Of what they cite,
the triangulation of the exterior comes from a layout of the diagram
(`Canon.UnorientedDiagram.IsPlanar.exists_isValid_layout`,
`Canon.UnorientedDiagram.Layout.IsValid.exists_knot_type_eq`); Haken's theorem on the normal
surfaces of admissible vectors is `Canon.TetraComplex.isReduced_ofVector`, the formula for their
Euler characteristic `Canon.Complexity.NormalDisc.two_mul_eulerChar_ofVector`; the vertex surface
theorem of Jaco and Tollefson is `Canon.TetraComplex.exists_vertex_isSpanning`; that fundamental
surfaces are connected is `Canon.TetraComplex.Pattern.IsReduced.isConnected_of_indecomposable`; the
time for the check of a certificate is bounded in `Canon.Complexity.mem_NP_of_layoutDiscs`; the
bound on vertex solutions by Hadamard's inequality is `Canon.exists_combinations`, used for the
length of certificates in `Canon.Complexity.NormalDisc.exists_certificate`; and that the unknot is
the knot with an essential disc is `Canon.IsLatticePolygon.exists_isSpanning` with
`Canon.IsLatticePolygon.isUnknot_of_isSpanning`.

Departure: the exterior is the one of a lattice polygon, and the surface is handled as a pattern of
points and arcs. Renaming the slots is computed in polynomial time
(`Diagram.CodeBridge.inNP_of_mem_NP`) and keeps the two notions of an unknotted diagram the same
(`Diagram.PD.isUnknotted_iff_toUnoriented`), a continuous ambient isotopy of polygons being replaced
by a smooth one of knots. -/
theorem unknotting_inNP_proved :
    Complexity.InNP (fun D : PD => D.code)
      (fun D => D.crossingMeasure.toNat) {D | D.IsKnotDiagram ∧ D.IsUnknotted} := by
  refine CodeBridge.inNP_of_mem_NP (fun D => D) ⟨2 * Polynomial.X, fun D => ?_⟩
    ⟨20 * (Polynomial.X + 2) ^ 2, fun D => ?_⟩ Canon.Complexity.unknottingLanguage_mem_NP
    fun D => ?_
  · have h := CodeBridge.numCrossings_add_loops_le_length_code D
    have hp := PD.numPieces_le (D := D)
    simp only [PD.crossingMeasure, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  · refine (PD.CodeWord.length_code_le D).trans ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    have hc : D.numCrossings + D.loops ≤ D.crossingMeasure.toNat + 1 := by
      simp only [PD.crossingMeasure]
      omega
    nlinarith
  · rw [Set.mem_ofPred_eq, PD.isUnknotted_iff_toUnoriented, PD.isKnotDiagram_iff_toUnoriented]
    constructor
    · exact fun h => ⟨_, h.2, rfl⟩
    · rintro ⟨U, hU, hcode⟩
      cases Canon.UnorientedDiagram.code_injective hcode
      exact ⟨hU.1, hU⟩

end Diagram
