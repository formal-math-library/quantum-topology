/-
The modified quantum master equation of BF-like theories, proved.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.GraphFaces
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Statements
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.FieldTheory.BVBFV.LawfulInteraction
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Failure
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Failure
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Classes
import Canon.Lemmas.FieldTheoryResults.BVBFV.MasterEquation

/-!
# The modified quantum master equation of BF-like theories: proof

Stokes' formula for every graph turns the master operator on the state into sums over faces, which
cancel.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section State

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf) {ι : Type}
  [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- **A state exists.** -/
theorem exists_isState : ∃ Ψ, (ResidualSpace.ofBases c).IsState V Ψ :=
  FieldTheoryResults.BVBFV.exists_isState (fun _ b => exists_isRelativeTorsion_of_bases b) gf

variable {V} in
/-- A state on cohomological residual fields solves the equation if and only if the sum over
Feynman graphs does. -/
theorem masterOperator_eq_zero_iff_solvesModifiedQME
    {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing}
    (h : (ResidualSpace.ofBases c).IsState V Ψ) :
    (ResidualSpace.ofBases c).masterOperator V Ψ = 0 ↔
      QuantisationTheory.BVBFV.SolvesModifiedQME V.toInteraction c
        (feynmanState V.toInteraction c.gaugeData P.orientation P.boundaryOrientation) := by
  rw [masterOperator_eq_zero_iff h,
    QuantisationTheory.BVBFV.MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl]
  exact funext_iff

end State

open Classical in
/-- **The modified quantum master equation of BF-like theories.**

Route: Stokes' formula for the integrand of each graph on the configurations of its vertices, as in
the published proof.
* The differential of the integrand gives `ħ² Δ + Ω₀` (`BVBFV.coeff_masterOperator_feynmanState`),
  up to the graphs with a short loop, which add up to zero
  (`BVBFV.satisfiesModifiedQME_of_loopRemainder`).
* The faces where vertices meet the boundary give `-Ω_pert` (`BVBFV.boundaryFaceSum_eq`).
* Where two vertices joined by one edge meet in the interior, the faces cancel by the classical
  master equation (`BVBFV.sum_singleEdge_eq_zero`); for several edges they cancel by the exchange
  of the edges, by unimodularity or by assumption
  (`StatementNotions.BVBFV.twoVertexFacesVanish_of_special`).
* Where more vertices meet they cancel by assumption (`BVBFV.interiorFaceSum_eq_zero`).

The first part is `BVBFV.solvesModifiedQME_of_hiddenFacesVanish`.  In the second part, which is not
in the source, faces of two vertices remain: on an interval those of three edges
(`QuantisationTheory.BVBFV.TwoVertexNeeded.exists_not_solvesModifiedQME`), on the three-torus those of
one of two propagators that differ by a closed form
(`QuantisationTheory.BVBFV.TwoVertexThree.exists_not_solvesModifiedQME`).  For BF theory the master
equation is the Jacobi identity (`BVBFV.satisfiesCME_bf`), short loops vanish by the trace of the
adjoint action and the faces one by one (`StatementNotions.BVBFV.solvesModifiedQME_bf`).

Departures: the configuration spaces are not compactified, weights cut off at each stratum take the
place of the boundary (`BVBFV.configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue`);
the integrals are proved to converge (`BVBFV.feynmanStateConverges_gaugeData`). -/
theorem feynmanState_satisfiesModifiedQME_proved {n : ℕ} :
    let Theory := fun (M : PolarisedManifold n) (ι : Type) => BFLikeTheory n M.M (1 : ι → ℤ)
    let Functional := fun {M : PolarisedManifold n} (W : ResidualSpace M) (ι : Type) =>
      List (compositeSpace n M.N ι W.Res M.aPart W.deg).Point → PowerSeries (LaurentPolynomial ℂ)
    let ShortLoopsVanish := fun {M : PolarisedManifold n} {ι : Type} [Fintype ι]
        (W : ResidualSpace M) (V : Theory M ι) =>
      ∀ (k : ℕ) (l : List (W.fields ι).Point), W.shortLoopSum V k l = 0
    let SolvesMasterEquation := fun {M : PolarisedManifold n} {ι : Type} [Fintype ι]
        [DecidableEq ι] (W : ResidualSpace M) (V : Theory M ι) (Ψ : Functional W ι) =>
      @Eq (Functional W ι) (W.masterOperator V Ψ) 0
    (∀ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (ι : Type) [Fintype ι]
      [DecidableEq ι] (V : Theory M ι),
      let W := ResidualSpace.ofBases c
      ShortLoopsVanish W V → W.FacesVanish V (2 < ·) →
      (n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular → W.FacesCancel V (· = 2)) →
        (∃ Ψ : Functional W ι, W.IsState V Ψ) ∧
          ∀ Ψ : Functional W ι, W.IsState V Ψ → SolvesMasterEquation W V Ψ) ∧
    (n = 0 ∨ n = 2 → ∃ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (k : ℕ)
      (V : Theory M (Fin k)),
      let W := ResidualSpace.ofBases c
      ShortLoopsVanish W V ∧ W.FacesVanish V (2 < ·) ∧
        ∃ Ψ : Functional W (Fin k), W.IsState V Ψ ∧ ¬ SolvesMasterEquation W V Ψ) ∧
    ∀ (M : PolarisedManifold n) (gf : GaugeFixing M) (c : ResidualBases gf) (ι : Type) [Fintype ι]
      [DecidableEq ι] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤),
      (∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) →
      let W := ResidualSpace.ofBases c
      let V := BFLikeTheory.bf n M.M b
      ShortLoopsVanish W V ∧ W.FacesVanish V (2 < ·) ∧ (∃ Ψ : Functional W ι, W.IsState V Ψ) ∧
        ∀ Ψ : Functional W ι, W.IsState V Ψ → SolvesMasterEquation W V Ψ := by
  refine ⟨fun M gf c ι _ _ V hs hh htwo => ⟨exists_isState c V, fun Ψ hΨ =>
    (masterOperator_eq_zero_iff_solvesModifiedQME c hΨ).2 (solvesModifiedQME_of_diagrams c
      hs hh htwo)⟩, fun h => ?_,
    fun M gf c ι _ _ 𝔤 _ _ b htr => ?_⟩
  · obtain ⟨M, gf, c, k, V, hV, hs, hh, hn⟩ : ∃ (M : PolarisedManifold n) (gf : GaugeFixing M)
        (c : ResidualBases gf) (k : ℕ) (V : Interaction n M.M (Fin k)), V.SatisfiesCME ∧
          ShortLoopsContributeZero V c.gaugeData ∧ HiddenFacesVanishBeyondTwo V c.gaugeData ∧
            ¬ QuantisationTheory.BVBFV.SolvesModifiedQME V c
              (feynmanState V c.gaugeData M.orientation M.boundaryOrientation) := by
      rcases h with rfl | rfl
      · obtain ⟨M, gf, c, V, hV, -, h⟩ :=
          QuantisationTheory.BVBFV.TwoVertexNeeded.exists_not_solvesModifiedQME
        exact ⟨M, gf, c, 6, V, hV, h.1,
          QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral h.2.1, h.2.2⟩
      · obtain ⟨M, gf, c, V, hV, -, h⟩ :=
          QuantisationTheory.BVBFV.TwoVertexThree.exists_not_solvesModifiedQME
        exact ⟨M, gf, c, 2, V, hV, h.1,
          QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_of_integral h.2.1, h.2.2⟩
    obtain ⟨V, rfl⟩ := V.exists_toInteraction_eq hV
    obtain ⟨Ψ, hΨ⟩ := exists_isState c V
    exact ⟨M, gf, c, k, V, shortLoopSum_eq_zero c
        ((ResidualSpace.shortLoopsContributeZero_iff V (.ofBases c)).1 hs),
      fun _ _ => (ResidualSpace.ofBases c).sum_bulkFaces_eq_zero hh, Ψ, hΨ,
      fun h => hn ((masterOperator_eq_zero_iff_solvesModifiedQME c hΨ).1 h)⟩
  · obtain ⟨hs, h⟩ := StatementNotions.BVBFV.solvesModifiedQME_bf c b htr
    have hh := QuantisationTheory.BVBFV.hiddenFacesVanishBeyondTwo_bf c b
    let V := BFLikeTheory.bf n M.M b
    exact ⟨shortLoopSum_eq_zero c
        ((ResidualSpace.shortLoopsContributeZero_iff V (.ofBases c)).1 hs),
      fun _ _ => (ResidualSpace.ofBases c).sum_bulkFaces_eq_zero hh, exists_isState c V,
      fun Ψ hΨ => (masterOperator_eq_zero_iff_solvesModifiedQME c hΨ).2 h⟩

end BVBFV
