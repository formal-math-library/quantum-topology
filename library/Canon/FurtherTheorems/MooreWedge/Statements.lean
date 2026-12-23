/-
The Khovanov spectrum of the torus knot T(3, 4) in the quantum grading 11: statement.
-/
import Canon.Diagram.Presents
import Canon.Knot.Torus
import Canon.FurtherTheorems.MooreWedge
import Canon.StatementNotions.FlowSpectrum

/-!
# The Khovanov spectrum of the torus knot `T(3, 4)` in the quantum grading `11`

A wedge of Moore spectra is determined by its homology.  The Khovanov spectrum of the torus knot
`T(3, 4)` in the quantum grading `11` is not of this kind.
-/

namespace FurtherTheorems.MooreWedge

/-- **The Khovanov spectrum `X^11_Kh` of `T(3, 4)` is not a wedge of Moore spectra.**  The torus knot
`T(3, 4)` has an oriented diagram.  Every oriented diagram `(D, o)` of it has a Khovanov spectrum in
the quantum grading `11`, and no such spectrum is stably homotopy equivalent to a wedge of Moore
spectra.

Catalogue: qt-thm-w-part-os-spectral-sequence-lipshitz-sarkar-1
Convention: `T(3, 4)` is the positive torus knot and gradings are Bar-Natan's, so the grading is the source's `11`; the spectrum of a diagram is built with choices, and the claim is made for all of them. -/
theorem not_stablyEquivalent_torusKnot_three_four :
    (∃ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide))) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        (∃ X, StatementNotions.IsFlowSpectrum D o {11} X) ∧
        ∀ X, StatementNotions.IsFlowSpectrum D o {11} X →
          ∀ W, IsWedgeOfMooreSpectra W → ¬ X.StablyEquivalent W :=
  sorry

end FurtherTheorems.MooreWedge
