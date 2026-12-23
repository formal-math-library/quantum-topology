/-
Alternating and Montesinos diagrams need no complex disc.
-/
import Canon.Diagram.TwistReduced
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.DiscSurface
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Montesinos
import Canon.Lemmas.FurtherTheory.Montesinos.TwistReduced
import Canon.Lemmas.FurtherTheory.TwistReduced
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.NoComplexDiscs

/-!
# The classes of the theorem on alternating and Montesinos guts

A code in either class with a crossing has at least as many crossings as all-`A` circles.  Its
two-edge loops lie in twist regions if it alternates, so the strips of its upper ball are joined by
white bigons, and its upper polyhedron needs no complex disc.

## Main results

* `SkeinStructure.Guts.natCard_circle_le_numCrossings_of_hypotheses`
* `StatementNotions.StateSurfaceGuts.complexDiscNumber_eq_zero`
-/

namespace SkeinStructure.Guts

/-- In both classes a code with a crossing has at least as many crossings as all-`A` circles. -/
theorem natCard_circle_le_numCrossings_of_hypotheses {P : Diagram.PD} (o : P.Orientation)
    (hpl : P.IsPlanar)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, FurtherTheory.IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q))
    (h0 : P.numCrossings ≠ 0) :
    Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings := by
  obtain ⟨hc, hA⟩ := isConnected_and_isAAdequate hP
  obtain ⟨-, ⟨k, hk⟩, hclauses⟩ := diagram_clauses o hP
  rcases hP with ⟨-, -, hr, ha⟩ | hM
  · exact natCard_circle_le_numCrossings_of_alternating hpl hc hr ha h0
  · exact natCard_circle_le_numCrossings_of_coeff_ne_zero o hc hA hk ((hclauses k hk).2.2 hM)

end SkeinStructure.Guts

namespace StatementNotions.StateSurfaceGuts

open FurtherTheory SkeinStructure.Guts

variable {P : Diagram.PD}

/-- An alternating admissible Montesinos diagram with a tangle of positive slope has its two-edge
loops in twist regions. -/
theorem twoEdgeLoopsInTwistRegions_of_montesinos {r : List ℚ} (h : IsAdmissibleMontesinos P r)
    (hr : 0 < r.countP (fun q => 0 < q)) (ha : P.IsAlternating) :
    P.TwoEdgeLoopsInTwistRegions := by
  rcases h.slopes with hs | hs | hs
  · exact h.twoEdgeLoopsInTwistRegions hs
  · obtain ⟨q, hq, hpos⟩ := List.countP_pos_iff.1 hr
    exact absurd (of_decide_eq_true hpos) (not_lt.2 (hs q hq).le)
  · exact (h.isTwistReduced hs).twoEdgeLoopsInTwistRegions ha

/-- The hypotheses of the theorem, without twist regions. -/
theorem hypotheses_of_hypotheses
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ IsTwistReduced P ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q) :=
  hP.imp_left fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- **No complex disc is needed** for the diagrams of the theorem. -/
theorem complexDiscNumber_eq_zero (o : P.Orientation)
    (hP : (P.IsConnected ∧ P.IsPrime ∧ P.IsReduced ∧ IsTwistReduced P ∧ P.IsAlternating) ∨
      ∃ r : List ℚ, IsAdmissibleMontesinos P r ∧ 3 ≤ r.countP (fun q => 0 < q)) :
    complexDiscNumber P = 0 := by
  have hP' := hypotheses_of_hypotheses hP
  refine FurtherTheory.complexDiscNumber_eq_zero (P.toLinkDiagram_isPlanar o)
    ((P.isAAdequate_toLinkDiagram_iff o).2 (isConnected_and_isAAdequate hP').2)
    (StateMap.hasJoinedStrips_of_hypotheses o hP' fun ha => ?_)
  rcases hP with ⟨-, -, -, ht, -⟩ | ⟨r, h, hr⟩
  · exact ht.twoEdgeLoopsInTwistRegions ha
  · exact twoEdgeLoopsInTwistRegions_of_montesinos h (by omega) ha

end StatementNotions.StateSurfaceGuts
