/-
States that solve the modified quantum master equation.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.ShortLoops
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.BoundaryFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Regular
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Canon.QuantisationTheory.BVBFV.MasterEquation

/-!
# Solutions of the modified quantum master equation

Stokes' formula for every graph turns the master operator on the state into sums over faces.  They
cancel if short loops and the faces where more than two vertices collapse contribute zero; for two
collapsing vertices this is an assumption in two special cases only.  In non-abelian BF theory of a
unimodular Lie algebra all of them vanish.

## Main results

* `BVBFV.solvesModifiedQME_of_interiorFaceSum`: the equation if the faces in the interior cancel.
* `BVBFV.solvesModifiedQME_of_hiddenFacesVanish`: the equation from the totals of the faces.
* `StatementNotions.BVBFV.solvesModifiedQME_bf`: BF theory of a unimodular algebra.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {gf : GaugeFixing P} (c : ResidualBases gf) {V : Interaction n P.M ι}

/-- The equation, given that the faces in the interior cancel. -/
theorem solvesModifiedQME_of_interiorFaceSum (hloop : ShortLoopsContributeZero V c.gaugeData)
    (hinterior : ∀ K (l : List (c.gaugeData.variables ι).Point), interiorFaceSum V K l = 0) :
    QuantisationTheory.BVBFV.SolvesModifiedQME V c
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) :=
  have hG := isStokesGaugeData_gaugeData c
  congrFun <| satisfiesModifiedQME_of_shortLoops hG hloop
    (fun _ a => extDeriv_residualFieldForm_gaugeData a)
    (fun _ _ _ _ hΓ hdeg =>
      configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg)
    (fun K l => boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData c) K l) hinterior

/-- The equation, given the totals of the faces in the interior by their external fields. -/
theorem solvesModifiedQME_of_hiddenFacesVanish (hcme : V.SatisfiesCME)
    (hloop : ShortLoopsContributeZero V c.gaugeData)
    (hhidden : HiddenFacesVanish V c.gaugeData) :
    FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation ∧
      QuantisationTheory.BVBFV.SolvesModifiedQME V c
        (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) :=
  ⟨feynmanStateConverges_gaugeData P V gf c, solvesModifiedQME_of_interiorFaceSum c hloop
    (interiorFaceSum_eq_zero (isStokesGaugeData_gaugeData c) hcme hhidden)⟩

end BVBFV

namespace StatementNotions.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {gf : GaugeFixing P} (c : ResidualBases gf)

/-- **The faces where two vertices collapse contribute zero** for every interaction with the
master equation, in dimension one and for interactions on three-manifolds that are not unimodular by
assumption. -/
theorem twoVertexFacesVanish_of_special {V : Interaction n P.M ι} (hcme : V.SatisfiesCME)
    (htwo : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular → TwoVertexFacesVanish V c.gaugeData) :
    TwoVertexFacesVanish V c.gaugeData := by
  by_cases hspecial : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular
  · exact htwo hspecial
  obtain ⟨h0, hV⟩ := not_or.1 hspecial
  by_cases h4 : 4 ≤ n
  · exact QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData_of_four_le h4 c hcme
  · refine QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData (Nat.one_le_iff_ne_zero.2 h0) c
      hcme fun he => ?_
    obtain ⟨k, rfl⟩ := he
    exact not_not.1 fun hu => hV ⟨by omega, hu⟩

/-- **Hidden faces contribute zero** if those where more than two vertices collapse do, and in the
two special cases those of two vertices. -/
theorem hiddenFacesVanish_of_beyondTwo {V : Interaction n P.M ι} (hcme : V.SatisfiesCME)
    (hmany : HiddenFacesVanishBeyondTwo V c.gaugeData)
    (htwo : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular → TwoVertexFacesVanish V c.gaugeData) :
    HiddenFacesVanish V c.gaugeData
  | 0 => (QuantisationTheory.BVBFV.twoVertexFacesVanish_iff gf.isPropagator.1 hcme).1
      (twoVertexFacesVanish_of_special c hcme htwo)
  | j + 1 => fun w x hx q v =>
    QuantisationTheory.BVBFV.hiddenFaceTotal_succ_eq_zero_of_graphs j w x v (hmany j w x hx q v)

/-- **BF theory of a unimodular Lie algebra** has no contributions of short loops, and its state
solves the modified equation for every gauge fixing. -/
theorem solvesModifiedQME_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (htr : ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0) :
    ShortLoopsContributeZero (Interaction.bf n P.M b) c.gaugeData ∧
      QuantisationTheory.BVBFV.SolvesModifiedQME (Interaction.bf n P.M b) c
        (feynmanState (Interaction.bf n P.M b) c.gaugeData P.orientation
          P.boundaryOrientation) :=
  have hloop : ShortLoopsContributeZero (Interaction.bf n P.M b) c.gaugeData :=
    fun w x _ => mul_eq_zero_of_left (isUnimodular_bf b htr w x 0 _) _
  ⟨hloop, (solvesModifiedQME_of_hiddenFacesVanish c (satisfiesCME_bf b) hloop
    (hiddenFacesVanish_bf_gaugeData c b)).2⟩

end StatementNotions.BVBFV

end
