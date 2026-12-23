/-
The Khovanov spectrum of the torus knot T(3, 4) in the quantum grading 11: proof.
-/
import Canon.Khovanov.Spectrum.Proofs.TorusKnot
import Canon.Lemmas.FurtherTheorems.MooreWedge.Square
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum
import Canon.FurtherTheorems.MooreWedge.Statements

/-!
# The Khovanov spectrum of `T(3, 4)` is no wedge of Moore spectra: proof

The square `Sq²` of a wedge of Moore spectra is zero, and that of the Khovanov spectra of the torus
knot `T(3, 4)` in the quantum grading `11` is not.
-/

open CategoryTheory Topology

namespace FurtherTheorems.MooreWedge

/-- Proof of `FurtherTheorems.MooreWedge.not_stablyEquivalent_torusKnot_three_four`.

Route: as in the source, the theorem follows from the non-vanishing of `Sq²` on the Khovanov
homology
of `T(3, 4)`. That `Sq²` is not zero in the quantum grading `11` is
`KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_proved`, for the spectra made from spatial
refinements of the Khovanov functor; departure: the spectra of the source, made from framed flow
categories, are compared with these by `StatementNotions.IsFlowSpectrum.exists_isSpectrum`. That `Sq²`
is zero on a wedge of Moore spectra, which the source uses without proof, is
`FurtherTheorems.MooreWedge.sq_two_eq_zero_of_stablyEquivalent`. -/
theorem not_stablyEquivalent_torusKnot_three_four_proved :
    (∃ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide))) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        (∃ X, StatementNotions.IsFlowSpectrum D o {11} X) ∧
        ∀ X, StatementNotions.IsFlowSpectrum D o {11} X →
          ∀ W, IsWedgeOfMooreSpectra W → ¬ X.StablyEquivalent W := by
  obtain ⟨hdiagram, ⟨i, hi⟩, -⟩ := KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_proved
  refine ⟨hdiagram, fun D o hD => ⟨StatementNotions.exists_isFlowSpectrum D o {11}, ?_⟩⟩
  intro X hX W hW hXW
  obtain ⟨Z, hZ, hXZ⟩ := hX.exists_isSpectrum
  refine ((hi D o hD).2 Z hZ).2.2 (LinearMap.ext fun x => ?_)
  obtain ⟨Q, hQ, hZQ⟩ := hZ.cofibred_pt.exists_isWellPointed_basedHomotopyEquiv
  obtain ⟨e, he⟩ := FormalSuspension.exists_linearEquiv_sq_of_basedHomotopyEquiv Z.degree hZQ
  have hQW : FormalSuspension.StablyEquivalent ⟨Q, Z.degree⟩ W :=
    (FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv
      (E := Z) (F := ⟨Q, Z.degree⟩) rfl hZQ).symm.trans (hXZ.symm.trans hXW)
  obtain ⟨J, M, n, d, hM, hWd⟩ := hW
  have h0 := sq_two_eq_zero_of_stablyEquivalent (E := ⟨Q, Z.degree⟩) hQ hM
    (Limits.coproductIsCoproduct _) (hQW.trans hWd) i
  refine (e (i + 2)).injective ((he 2 i x).trans ?_)
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end FurtherTheorems.MooreWedge
