/-
The part on the master equation of the theorem on BF and Chern-Simons theories.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero

/-!
# The master equation of BF and split Chern-Simons theories

The first property of a perturbative BV-BFV theory for both families of theories: where hidden
faces vanish the integrals converge, the boundary operator squares to zero on the functionals of
composite boundary fields and the state solves the modified quantum master equation.  It holds for
every interaction with classical master equation and without short loops, for any gauge fixing.

The square is zero because it kills the states of the gauge data with arbitrary test coordinates
added, by the master equation, and these states separate the composite boundary fields.

## Main results

* `FieldTheoryResults.BVBFV.masterEquationPart`: the property for one interaction.
* `FieldTheoryResults.BVBFV.bf_masterEquationPart`, `FieldTheoryResults.BVBFV.splitChernSimons_masterEquationPart`.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The first property of a perturbative BV-BFV theory at one gauge fixing. -/
theorem masterEquationPart (hn : n ≠ 0) {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) {V : Interaction n P.M ι} (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V c.gaugeData) :
    FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation ∧
      BoundaryFacesAreSmooth V c.gaugeData P.boundaryOrientation ∧
      (∀ F ∈ formalFunctionals ((c.gaugeData.boundaryData gf.propagator).variables ι) StateRing,
        IsWordSymmetric (c.gaugeData.boundaryData gf.propagator) F →
        boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation
          (boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F)
            = 0) ∧
      SatisfiesModifiedQME V c.gaugeData P.boundaryOrientation
        (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨h₁, h₃⟩ := solvesModifiedQME_of_hiddenFacesVanish c hcme
    (fun w x _ => mul_eq_zero_of_left (hV w x 0 _) _) hhidden
  exact ⟨h₁, boundaryFacesAreSmooth_gaugeData P V gf c, fun F hF hFw =>
    boundaryOperator_boundaryOperator_eq_zero c hn hcme hV hhidden hF hFw, funext h₃⟩

/-- **The property for BF theory** of a unimodular Lie algebra, whose hidden faces always vanish
for a gauge fixing. -/
theorem bf_masterEquationPart {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (hn : 1 ≤ n)
    (b : Module.Basis ι ℝ 𝔤) (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)
    (P : PolarisedManifold n) (gf : GaugeFixing P) (c : ResidualBases gf) :
    HiddenFacesVanish (Interaction.bf n P.M b) c.gaugeData ∧
    FeynmanStateConverges (Interaction.bf n P.M b) c.gaugeData P.orientation
        P.boundaryOrientation ∧
      BoundaryFacesAreSmooth (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation ∧
      (∀ F ∈ formalFunctionals ((c.gaugeData.boundaryData gf.propagator).variables ι) StateRing,
        IsWordSymmetric (c.gaugeData.boundaryData gf.propagator) F →
        boundaryOperator (Interaction.bf n P.M b) (c.gaugeData.boundaryData gf.propagator)
            P.boundaryOrientation
          (boundaryOperator (Interaction.bf n P.M b) (c.gaugeData.boundaryData gf.propagator)
            P.boundaryOrientation F) = 0) ∧
      SatisfiesModifiedQME (Interaction.bf n P.M b) c.gaugeData P.boundaryOrientation
        (feynmanState (Interaction.bf n P.M b) c.gaugeData P.orientation
          P.boundaryOrientation) := by
  have hcme := satisfiesCME_bf (n := n) (M := P.M) b
  have hV := isUnimodular_bf (n := n) (M := P.M) b htr
  have hhidden := hiddenFacesVanish_bf_gaugeData c b
  exact ⟨hhidden, masterEquationPart (by omega) c hcme hV hhidden⟩

/-- **The property for split Chern-Simons theory** without short loops, where hidden faces
vanish. -/
theorem splitChernSimons_masterEquationPart {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hl : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0)
    (hr : ∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0)
    (hd : ∀ i j, B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0)
    (P : PolarisedManifold 2) (hV : (Interaction.splitChernSimons P.M B e).IsUnimodular)
    (gf : GaugeFixing P) (c : ResidualBases gf)
    (hhidden : HiddenFacesVanish (Interaction.splitChernSimons P.M B e) c.gaugeData) :
    FeynmanStateConverges (Interaction.splitChernSimons P.M B e) c.gaugeData P.orientation
        P.boundaryOrientation ∧
      BoundaryFacesAreSmooth (Interaction.splitChernSimons P.M B e) c.gaugeData
        P.boundaryOrientation ∧
      (∀ F ∈ formalFunctionals ((c.gaugeData.boundaryData gf.propagator).variables ι) StateRing,
        IsWordSymmetric (c.gaugeData.boundaryData gf.propagator) F →
        boundaryOperator (Interaction.splitChernSimons P.M B e)
            (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation
          (boundaryOperator (Interaction.splitChernSimons P.M B e)
            (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F) = 0) ∧
      SatisfiesModifiedQME (Interaction.splitChernSimons P.M B e) c.gaugeData
        P.boundaryOrientation (feynmanState (Interaction.splitChernSimons P.M B e) c.gaugeData
          P.orientation P.boundaryOrientation) :=
  masterEquationPart (by norm_num) c (satisfiesCME_splitChernSimons B e hsymm hinv hl hr hd)
    hV hhidden

end FieldTheoryResults.BVBFV
