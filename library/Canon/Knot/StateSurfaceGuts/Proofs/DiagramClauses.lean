/-
The clauses on the diagram in the theorem on guts of alternating and Montesinos state surfaces.
-/
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.Montesinos.AlternatingAdequate
import Canon.Lemmas.Diagram.Montesinos.Closure
import Canon.Lemmas.SkeinStructure.StateSurface.JonesCoefficient

/-!
# Diagram clauses of the theorem on alternating and Montesinos guts

For a connected prime reduced alternating diagram, or a reduced admissible Montesinos diagram with
three tangles of positive slope, everything that the theorem says about the code alone: it is
`A`-adequate and connected, the coefficient below the extreme one of the Jones polynomial has
absolute value `1 - χ(G'_A)`, it vanishes exactly when the reduced state graph is a tree, and that
does not happen for the Montesinos diagrams.

## Main results

* `SkeinStructure.Guts.diagram_clauses`
-/

namespace SkeinStructure.Guts

open Diagram FurtherTheory SkeinStructure.StateGraph

variable {P : PD}

/-- For a connected `A`-adequate code the penultimate coefficient vanishes exactly when the
reduced state graph has no loop and is a tree. -/
theorem coeff_eq_zero_iff_loopless_isTree (o : P.Orientation) (hc : P.IsConnected)
    (hA : P.IsAAdequate) {k : ℤ} (hk : IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) :
    (LinkPoly.jones P o).coeff (k + 2) = 0 ↔
      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).Loopless ∧
        (P.reducedStateGraph fun _ : Fin P.numCrossings => false).toSimpleGraph.IsTree := by
  have hl := loopless_reducedStateGraph (P.isAAdequate_iff_dartCircle_ne.1 hA)
  rw [coeff_jones_add_two_eq_zero_iff o hc hA hk,
    ← (circleGraphIso P fun _ : Fin P.numCrossings => false).isTree_iff]
  exact (and_iff_right hl).symm

/-- The hypotheses on the diagram make it connected and `A`-adequate. -/
theorem isConnected_and_isAAdequate
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    P.IsConnected ∧ P.IsAAdequate := by
  rcases hP with ⟨hc, -, hr, ha⟩ | ⟨r, hr, h3⟩
  · exact ⟨hc, ha.isAAdequate hr⟩
  · exact ⟨hr.1.isConnected (by omega), hr.1.isAAdequate (by omega)⟩

/-- **The clauses on the diagram.** -/
theorem diagram_clauses (o : P.Orientation)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    P.IsAAdequate ∧
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k) ∧
    ∀ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k →
      ((LinkPoly.jones P o).coeff (k + 2) = 0 ↔
        (P.reducedStateGraph fun _ : Fin P.numCrossings => false).Loopless ∧
          (P.reducedStateGraph fun _ : Fin P.numCrossings => false).toSimpleGraph.IsTree) ∧
      |(LinkPoly.jones P o).coeff (k + 2)| =
        1 + ((P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard : ℤ) -
          Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ∧
      ((∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) →
        (LinkPoly.jones P o).coeff (k + 2) ≠ 0) := by
  obtain ⟨hc, hA⟩ := isConnected_and_isAAdequate hP
  obtain ⟨ε, k₀, -, hk₀, -⟩ := exists_jones_coefficients o hc hA
  refine ⟨hA, ⟨k₀, hk₀⟩, fun k hk => ⟨coeff_eq_zero_iff_loopless_isTree o hc hA hk,
    abs_coeff_jones_add_two o hc hA hk, ?_⟩⟩
  rintro ⟨r, hr, h3⟩ h0
  exact hr.1.not_isTree h3 ((coeff_eq_zero_iff_loopless_isTree o hc hA hk).1 h0).2

end SkeinStructure.Guts
