/-
States of interacting BF-like theories with their normalising factor, and their gluing.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# States of BF-like theories and their gluing

The state of a gauge fixing is the torsion factor times the sum over Feynman graphs. Two states
are equivalent when they differ by a sign, a conjugation of the boundary operator, which may
rescale constants only by given scalars, and an exact term; the boundary operator is to square to
zero. States of two pieces glue by the pairing along the seam followed by the fibre BV integral.

## Main definitions

* `QuantisationTheory.BVBFV.IsNormalisedFeynmanState`: the state `T_M exp (i S_eff / ħ)`.
* `QuantisationTheory.BVBFV.AreEquivalentUpToSign`: equivalence of normalised states.
* `QuantisationTheory.BVBFV.BoundaryOperatorSquaresToZero`: `Ω² = 0` on boundary functionals.
* `QuantisationTheory.BVBFV.IsGluedFeynmanState`: pairing along the seam and BV pushforward.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι : Type}

section States

variable [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n} {gf gf' : GaugeFixing P}

/-- The series `Ψ` is the **normalised state** of the interaction `V` for the bases `c'` of a
gauge fixing, read in the coordinates on residual fields given by the bases `c`: the torsion
factor `T_M`, one power for each component, of the coordinates of `c`, times the sum over Feynman
graphs of `c'`, its residual variables substituted by those of `c`.  When the graphs converge, this
is the torsion factor times the exponential of the sum over the connected graphs:
`Supplements.isNormalisedFeynmanState_iff_exp`.

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.38
Convention: no graphs with an edge at one vertex, absent for unimodular `V` (p. 51); the torsion half-density is taken up to sign as a monomial in `ħ`; the exponential of connected graphs is the sum over all graphs, counted by vertices in a formal variable; a linear change of coordinates changes a half-density only in its factor, so the factor is that of `c`. -/
def IsNormalisedFeynmanState (V : Interaction n P.M ι) (c : ResidualBases gf)
    (c' : ResidualBases gf') (Ψ : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ (e : ℤ) (z : ℂ),
    FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
    Ψ = constantCoefficient z e • comap (c.transition ι c')
      (feynmanState V c'.gaugeData P.orientation P.boundaryOrientation)

end States

section Equivalence

variable [Fintype ι] {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- The normalised states `Ψ`, of the gauge fixing of `c`, and `Ψ'`, of the gauge fixing `gf'`, in
the coordinates of `c`, are **equivalent up to a sign**: for a sign `ε` and an operator `u`
conjugating the boundary operator of the first into that of the second, whose value on the constant
one lies in `Z` on no fields, `ε Ψ' - (u ⊗ 1) Ψ` is `(ħ² Δ + Ω') ξ` for a functional `ξ` of
degree `-1`.  This holds for the two ends of a path of states that follows the source's infinitesimal
rule: `QuantisationTheory.BVBFV.areEquivalentUpToSign_of_infinitesimalRule`.  Among the states of a
theory the relation is, with all scalars allowed, symmetric and transitive:
`QuantisationTheory.BVBFV.IsNormalisedFeynmanState.areEquivalentUpToSign_symm`,
`QuantisationTheory.BVBFV.IsNormalisedFeynmanState.areEquivalentUpToSign_trans`.

See more: cmr-perturbative-quantum-gauge p.23
See more: cmr-perturbative-quantum-gauge p.9
Convention: torsion and Berezinians fix the constant up to sign; the infinitesimal rule is written for its integrated operator `u`, which starts with the identity; `Z` is the set of scalars it may give to one: `{1}` for BF, any series where a framing factor occurs. -/
def AreEquivalentUpToSign (c : ResidualBases gf) (gf' : GaugeFixing P) (V : Interaction n P.M ι)
    (Z : Set StateRing) (Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ (ε : StateRing)
    (u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing)
    (ξ : List (c.gaugeData.variables ι).Point → StateRing),
    (ε = 1 ∨ ε = -1) ∧
    IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u ∧
    u one [] ∈ Z ∧
    ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing ∧ IsWordSymmetric c.gaugeData ξ ∧
    HasDegree (-1) ξ ∧
    ε • Ψ' - extendToResidual c.gaugeData gf'.propagator u Ψ =
      masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ

/-- The boundary operator of the interaction `V` and the gauge fixing of `c` **squares to zero**:
`Ω (Ω F) = 0` for every formal functional `F` of the composite fields on `∂M` that is symmetric in
their letters. For `d ≥ 2` it does whenever `V` is a unimodular solution of the classical master
equation and its hidden faces vanish: `QuantisationTheory.BVBFV.boundaryOperatorSquaresToZero`.

See more: cmr-perturbative-quantum-gauge p.22
See more: cmr-perturbative-quantum-gauge p.63
Convention: a condition on `V` and the gauge fixing, not a claim; the functionals are those on which the boundary operator acts, symmetric in the letters of composite fields; the bases of `c` play no part. -/
def BoundaryOperatorSquaresToZero (V : Interaction n P.M ι) (c : ResidualBases gf) : Prop :=
  ∀ F ∈ formalFunctionals ((c.gaugeData.boundaryData gf.propagator).variables ι) StateRing,
    IsWordSymmetric (c.gaugeData.boundaryData gf.propagator) F →
      boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation
        (boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F) = 0

end Equivalence

section Gluing

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The series `Ψ` is a **glued state** of the series `Ψ₁` and `Ψ₂` of the pieces: their pairing
along the seam integrated over the residual fields of both pieces to those of the glued manifold,
embedded by a compatible identification, with the Gaussian factor of the fibre integral. For a
unimodular interaction the state of a consequent gauge fixing is one
(`FurtherTheorems.BVBFVGluing.ConsequentGaugeFixing.isGluedFeynmanState`).

See more: cmr-perturbative-quantum-gauge p.43
See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.9
Convention: principal parts are paired, all that gluing needs (pp. 51, 53); the gauge fixing of `c` is any one, the source's consequent one being `ConsequentGaugeFixing`; the seam lies in the `B`-part of the first piece; the Gaussian integral is normalised; the identification and the linear Lagrangian are not recorded. -/
def IsGluedFeynmanState [Fintype ι] {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
    {gf : GaugeFixing P}
    (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
    (Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
    (Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing)
    (Ψ : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
    IsCompatibleIdentification G b₁ b₂ b Φ ∧
    ∃ (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
      (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing) (e : ℤ) (z : ℂ),
      IsCompositeSeamPairing G Ψ₁ Ψ₂ F ∧
      (∃ L, FieldTheoryResults.BVBFV.IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
        c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ (HahnSeries.single e z)) ∧
      Ψ = constantCoefficient z e • Ψ₀

end Gluing

end QuantisationTheory.BVBFV

end
