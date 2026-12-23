/-
The span of the Jones polynomial and the Turaev genus: proofs.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Lemmas.LinkPoly.JonesBreadth
import Canon.Lemmas.StatementNotions.TuraevGenus.BracketExtremes
import Canon.Lemmas.TuraevGenus.JonesSpan
import Canon.Lemmas.TuraevGenus.RibbonGraph

/-!
# The span of the Jones polynomial and the Turaev genus

The powers of `A` in the Kauffman bracket come from the all-`A` and the all-`B` state at most, and
exactly from them for an adequate diagram; the Turaev genus turns the two numbers of circles into
`c - g_T`.
-/

namespace Diagram

namespace PD

open LinkPoly LaurentPolynomial

/-- Route: the proof of Dasbach, Futer, Kalfagianni, Lin and Stoltzfus, the case of the given
diagram.  The results that it cites: the Jones polynomial is the Kauffman bracket times a unit at
`t ^ (1 / 2) = A ^ (-2)`, `LinkPoly.delta_mul_eval₂_jonesSum`; the powers of `A` in the bracket lie
between those of the two extreme states, `StateSum.stateSum_supportedIn`, which gives
`LinkPoly.breadth_jones_add_two_le`; and the genus of the Turaev surface,
`Diagram.PD.genus_allARibbonGraph` with `Diagram.PD.IsConnected.two_mul_turaevGenus`.
Departures: the bound on the bracket is taken from the state sum and not from the evaluation of the
Bollobás–Riordan polynomial; non-vanishing is the value at `t = 1`,
`LinkPoly.jones_ne_zero_of_nonempty`, and the invariance of the span is proved on state sums,
`LinkPoly.breadth_jones_eq` and `LinkPoly.breadth_jones_mirror`. -/
theorem breadth_jones_le_numCrossings_sub_turaevGenus_proved (D : PD)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) (o : D.Orientation) :
    jones D o ≠ 0 ∧
      (∀ o' : D.Orientation, (jones D o').breadth = (jones D o).breadth) ∧
      (∀ o' : D.mirror.Orientation, (jones D.mirror o').breadth = (jones D o).breadth) ∧
      (D.IsConnected →
        2 * D.turaevGenus =
            2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
              D.numCircles (fun _ : Fin D.numCrossings => true) ∧
          (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
          (∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
            (D.allARibbonGraph χ hχ).underlyingGraph.numComponentsB = 1 ∧
              ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
          ∀ s : ℕ, (jones D o).breadth = (s : WithBot ℕ) →
            (s : ℚ) / 2 ≤ (D.numCrossings : ℚ) - (D.turaevGenus : ℚ)) := by
  refine ⟨jones_ne_zero_of_nonempty D o hD, fun o' => breadth_jones_eq D o o',
    fun o' => breadth_jones_mirror D o o', fun hC => ⟨hC.two_mul_turaevGenus,
      D.exists_isCheckerboardColouring, fun χ hχ =>
        ⟨hC.numComponentsB_allARibbonGraph hχ, D.genus_allARibbonGraph hχ⟩, fun s hs => ?_⟩⟩
  have hg : 2 * (D.turaevGenus : ℚ) = 2 + (D.numCrossings : ℚ) -
      D.numCircles (fun _ => false) - D.numCircles (fun _ => true) := by
    exact_mod_cast hC.two_mul_turaevGenus
  have hb : (s : ℚ) + 2 ≤ D.numCrossings + D.numCircles (fun _ => false) +
      D.numCircles (fun _ => true) := by
    exact_mod_cast breadth_jones_add_two_le D o hD hs
  linarith

/-- Route: the proof of Dasbach, Futer, Kalfagianni, Lin and Stoltzfus.  Parts (a) and (b), the
bounds on the extreme powers of `A` in the bracket with their equalities for `A`- and `B`-adequate
diagrams, are `StatementNotions.TuraevGenus.exists_isGreatest_unitCircleBracket` and
`StatementNotions.TuraevGenus.exists_isLeast_unitCircleBracket`; their difference is the span of the
bracket.  The substitution `t = A ^ (-4)` is in
`LinkPoly.breadth_jones_add_two_eq_of_isAdequate`, and the genus of the Turaev surface is
`Diagram.PD.genus_allARibbonGraph` with `Diagram.PD.IsConnected.two_mul_turaevGenus`.
Departures: the extreme coefficients are taken from the state sum and not from the evaluation of
the Bollobás–Riordan polynomial, and part (b) is proved on the all-`B` state and not by passing to
the mirror image; non-vanishing is the value at `t = 1`,
`LinkPoly.jones_ne_zero_of_nonempty`. -/
theorem breadth_jones_of_isAdequate_proved (D : PD) (o : D.Orientation) (hc : D.IsConnected) :
    2 * D.turaevGenus =
        2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
            D.numCircles (fun _ : Fin D.numCrossings => true) ∧
      (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      (∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      jones D o ≠ 0 ∧
      (∃ M m : ℤ,
        IsGreatest {n : ℤ | (unitCircleBracket D).coeff n ≠ 0} M ∧
        IsLeast {n : ℤ | (unitCircleBracket D).coeff n ≠ 0} m ∧
        M ≤ (D.numCrossings : ℤ) + 2 * D.numCircles (fun _ : Fin D.numCrossings => false) - 2 ∧
        (D.IsAAdequate →
          M = (D.numCrossings : ℤ) + 2 * D.numCircles (fun _ : Fin D.numCrossings => false) - 2) ∧
        -(D.numCrossings : ℤ) - 2 * D.numCircles (fun _ : Fin D.numCrossings => true) + 2 ≤ m ∧
        (D.IsBAdequate →
          m = -(D.numCrossings : ℤ) - 2 * D.numCircles (fun _ : Fin D.numCrossings => true) + 2) ∧
        (D.IsAdequate →
          M - m = 2 * (D.numCrossings : ℤ) +
            2 * D.numCircles (fun _ : Fin D.numCrossings => false) +
              2 * D.numCircles (fun _ : Fin D.numCrossings => true) - 4)) ∧
      (D.IsAdequate → ∃ s : ℕ, (jones D o).breadth = (s : WithBot ℕ) ∧
        (s : ℚ) / 2 = (D.numCrossings : ℚ) - (D.turaevGenus : ℚ) ∧
        (s : ℚ) / 2 = ((D.numCrossings : ℚ) + D.numCircles (fun _ : Fin D.numCrossings => false) +
          D.numCircles (fun _ : Fin D.numCrossings => true) - 2) / 2) := by
  have hD := hc.crossing_or_loop
  obtain ⟨M, hM, hMle, hMA⟩ :=
    StatementNotions.TuraevGenus.exists_isGreatest_unitCircleBracket D o hD
  obtain ⟨m, hm, hmle, hmB⟩ := StatementNotions.TuraevGenus.exists_isLeast_unitCircleBracket D o hD
  refine ⟨hc.two_mul_turaevGenus, D.exists_isCheckerboardColouring,
    fun χ hχ => D.genus_allARibbonGraph hχ, jones_ne_zero_of_nonempty D o hD,
    ⟨M, m, hM, hm, hMle, hMA, hmle, hmB, fun ha => ?_⟩, fun ha => ?_⟩
  · rw [hMA ha.1, hmB ha.2]
    ring
  obtain ⟨s, hs⟩ := exists_breadth_jones D o hD
  have hg : 2 * (D.turaevGenus : ℚ) = 2 + (D.numCrossings : ℚ) -
      D.numCircles (fun _ => false) - D.numCircles (fun _ => true) := by
    exact_mod_cast hc.two_mul_turaevGenus
  have hb : (s : ℚ) + 2 = D.numCrossings + D.numCircles (fun _ => false) +
      D.numCircles (fun _ => true) := by
    exact_mod_cast breadth_jones_add_two_eq_of_isAdequate D o hD ha hs
  exact ⟨s, hs, by linarith, by linarith⟩

end PD

end Diagram
