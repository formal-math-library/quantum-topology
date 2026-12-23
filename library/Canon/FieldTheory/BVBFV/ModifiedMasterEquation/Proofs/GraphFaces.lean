/-
The modified quantum master equation from the faces of the graphs.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.LoopTotals
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.Lemmas.FieldTheory.BVBFV.LawfulInteraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Totals
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.SameDiagram
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Totals

/-!
# The modified quantum master equation from the faces of the graphs

## Main results

* `BVBFV.solvesModifiedQME_of_diagrams`: the equation if the hidden faces of each diagram cancel.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf) {ι : Type}
  [Fintype ι] [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **The equation holds** if the graphs with a short loop add up to zero and the hidden faces do in
total for every diagram; those of two vertices by assumption in two special cases only. -/
theorem solvesModifiedQME_of_diagrams
    (hloop : ∀ k l, (ResidualSpace.ofBases c).shortLoopSum V k l = 0)
    (hmany : (ResidualSpace.ofBases c).FacesVanish V (2 < ·))
    (htwo : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular → (ResidualSpace.ofBases c).FacesCancel V (· = 2)) :
    QuantisationTheory.BVBFV.SolvesModifiedQME V.toInteraction c
      (feynmanState V.toInteraction c.gaugeData P.orientation P.boundaryOrientation) := by
  have hG := isStokesGaugeData_gaugeData c
  have hcme := V.satisfiesCME_toInteraction
  refine congrFun <| satisfiesModifiedQME_of_loopRemainder hG
    (fun K l => ((ResidualSpace.ofBases c).shortLoopSum_eq V K l).symm.trans (hloop K l))
    (fun l a => extDeriv_residualFieldForm_gaugeData a)
    (fun K l τ Γ hΓ hdeg =>
      configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg)
    (fun K l => boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData c) K l) fun K l => ?_
  have h3 := fun e => (ResidualSpace.ofBases c).sum_graphFaceValue_eq_zero (fun _ h => h.le)
    (FeynmanGraph.sum_eq_zero_of_sameDiagram (hmany K l) e)
  by_cases h : n = 0 ∨ n = 2 ∧ ¬ V.toInteraction.IsUnimodular
  · rw [V.isUnimodular_toInteraction] at h
    have h2 := fun e => (ResidualSpace.ofBases c).sum_graphFaceValue_eq_zero (fun _ h => h.ge)
      (htwo h K e l)
    exact interiorFaceSum_eq_zero_of_totals h2 h3
  · exact interiorFaceSum_eq_zero_of_totals_beyondTwo hG hcme
      ((QuantisationTheory.BVBFV.twoVertexFacesVanish_iff gf.isPropagator.1 hcme).1
        (StatementNotions.BVBFV.twoVertexFacesVanish_of_special c hcme fun h' => absurd h' h)) h3

end BVBFV
