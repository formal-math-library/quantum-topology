/-
General BF-like theories on manifolds with boundary: statements.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FurtherTheorems.BVBFVGluing
import Canon.FurtherTheorems.BVBFVGluing.Mechanics
import Canon.FurtherTheorems.BVBFVGluing.OperatorDegree
import Canon.FurtherTheorems.BVBFVGluing.PositionState
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Canon.FieldTheoryResults.BVBFV.QuantumTheory

/-!
# General BF-like theories on manifolds with boundary

A BF-like theory perturbs copies of abelian BF theory, `∫ B dA`, by an interaction `∫ V(A, B)`
without derivatives.  Two-dimensional Yang–Mills theory and the Poisson sigma model of a
polynomial Poisson structure are such theories, next to BF theories themselves.

* `FurtherTheorems.BVBFVGluing.boundaryOperator_squaresToZero`: the boundary operator has square zero.
* `FurtherTheorems.BVBFVGluing.state_add_coboundary_of_gaugeChange`: another gauge fixing changes the
  state by a coboundary.
* `FurtherTheorems.BVBFVGluing.isGluedFeynmanState_of_pieces`: the state of a glued manifold is the
  pairing of the states of the pieces, pushed forward to its residual fields.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

/-- **The boundary operator of a BF-like theory squares to zero** (Cattaneo, Mnev, Reshetikhin).

* Let `M` be a compact oriented manifold of dimension `d = n + 1` whose boundary is split into a
  part in the `A`-representation and one in the `B`-representation.  Let `V` be an interaction that
  solves the classical master equation and is unimodular, and take a gauge fixing for which the
  faces where more than two bulk vertices collapse in the interior contribute zero.  Then the
  boundary operator `Ω = Ω₀ + Ω_pert`, whose perturbation is made of integrals over the
  configurations that collapse at the boundary, satisfies `Ω² = 0`.
* In first-order quantum mechanics the boundary fields `qⁱ` and `pᵢ` have degree zero.  On the
  functionals of such fields every operator of degree one is zero, so `Ω = 0`.

For `d = 1` the first part supposes that the faces where two bulk vertices collapse cancel, too.
This cannot be left out: over some manifold of dimension one there is an interaction with all the
other properties whose boundary operator does not square to zero
(`exists_not_boundaryOperatorSquaresToZero`).

Catalogue: qt-thm-w-part-bv-bfv-gluing-1
See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.61
See more: cmr-perturbative-quantum-gauge p.62
Convention: the second part is quantum mechanics, where `Ω = 0` by degree reasons (p.61); in the first, for d = 1 alone, the faces of two vertices are assumed to cancel, since without this the claim fails as we read it: multiple edges vanish for d > 1 only (p.62); see `exists_not_boundaryOperatorSquaresToZero`. -/
theorem boundaryOperator_squaresToZero :
    (∀ {n : ℕ} (P : PolarisedManifold n) {ι : Type} [Fintype ι] [DecidableEq ι]
      (gf : GaugeFixing P) (c : ResidualBases gf) (V : Interaction n P.M ι), V.SatisfiesCME →
      V.IsUnimodular → HiddenFacesVanishBeyondTwo V c.gaugeData →
      (n = 0 → TwoVertexFacesVanish V c.gaugeData) → BoundaryOperatorSquaresToZero V c) ∧
    ∀ {F : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℝ R]
      (Ω : (List F.Point → R) → List F.Point → R), (∀ i, F.degree i = 0) → IsOfDegree 1 Ω →
      ∀ f ∈ formalFunctionals F R, Ω f = 0 :=
  sorry

/-- **A change of the gauge fixing changes the state by a coboundary** (Cattaneo, Mnev,
Reshetikhin).

Let `V` be an interaction on a compact oriented manifold `M` of dimension `d = n + 1` with polarised
boundary that solves the classical master equation and is unimodular.  Take a gauge fixing for which
the faces where more than two bulk vertices collapse in the interior contribute zero.  Change the
representatives of the residual fields and the propagator, the latter by a form that is smooth on
all of `M × M`.  Then the state `ψ` becomes `ψ + (ħ² Δ + Ω) φ` for some functional `φ` of the
residual and boundary fields.

For `d = 1` the faces where two bulk vertices collapse are supposed to cancel, too.  This cannot be
left out: for some theory on an interval with all the other properties the formula is false
(`exists_not_state_add_coboundary`).

If `d ≥ 2` and no monomial of `V` has two fields `B`, as in BF theories, the gauge fixing may change
in any way, for example with the metric of `M`.  If the singularity of the propagator on the
diagonal changes, so does the operator `Ω`: the new one is conjugate to the old one by an operator
`u`.  The new state is `u ψ` plus a coboundary, up to a sign.

In first-order quantum mechanics on an interval:

* with `q` given at one end and `p` at the other there are no residual fields.  Then the propagator
  is unique, so that the state does not change;
* with `q` given at both ends the gauge fixing is a one-form `v dt` of integral one.  Another one
  changes the state by `ħ² Δ φ` with `φ = ∑ zⁱ φᵢ` and `Δ = -∑ ∂²/∂zⁱ∂z⁺ᵢ`, where `z` and `z⁺` are
  the residual fields.

Catalogue: qt-thm-w-part-bv-bfv-gluing-2
See more: cmr-perturbative-quantum-gauge p.10
See more: cmr-perturbative-quantum-gauge p.62
See more: cmr-perturbative-quantum-gauge p.63
See more: cmr-perturbative-quantum-gauge p.66
Convention: for d = 1 alone the faces of two vertices are assumed to cancel, since without this the claim fails as we read it, see `exists_not_state_add_coboundary`; with another singularity on the diagonal `Ω` changes (p.62), so the formula, which has one `Ω`, is about changes that keep it, and the others are treated for at most one `B` in each monomial; the states are read in one system of coordinates on the residual fields. -/
theorem state_add_coboundary_of_gaugeChange :
    (∀ {n : ℕ} (P : PolarisedManifold n) {ι : Type} [Fintype ι] [DecidableEq ι]
      (V : Interaction n P.M ι) (_ : V.SatisfiesCME) (_ : V.IsUnimodular) (gf gf' : GaugeFixing P)
      (c : ResidualBases gf) (c' : ResidualBases gf') (_ : HiddenFacesVanishBeyondTwo V c.gaugeData)
      (_ : n = 0 → TwoVertexFacesVanish V c.gaugeData),
      let TwoPointForm := (x : P.M × P.M) →
        TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin n]→L[ℝ] ℝ
      let η : GaugeFixing P → TwoPointForm := fun g => g.propagator
      let W := ResidualSpace.ofBases c
      let Fields := compositeSpace n P.N ι W.Res P.aPart W.deg
      let Functional := List Fields.Point → PowerSeries (LaurentPolynomial ℂ)
      let D : Functional → Functional := W.master V
      (∃ γ : TwoPointForm, Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
        ∀ x, x.1 ≠ x.2 → η gf' x = η gf x + γ x) →
      ∀ ψ : Functional, IsNormalisedFeynmanState V c c ψ →
        ∃ φ ∈ formalFunctionals Fields (PowerSeries (LaurentPolynomial ℂ)),
          IsNormalisedFeynmanState V c c' (ψ + D φ)) ∧
    (∀ {n : ℕ} (_ : 1 ≤ n) (P : PolarisedManifold n) {ι : Type} [Fintype ι] [DecidableEq ι]
      (V : Interaction n P.M ι) (_ : V.SatisfiesCME) (_ : V.IsUnimodular)
      (_ : ∀ t p p', (V.field t p).isRight → (V.field t p').isRight → p = p')
      (gf gf' : GaugeFixing P) (c : ResidualBases gf) (c' : ResidualBases gf')
      (ψ ψ' : List (c.gaugeData.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)),
      IsNormalisedFeynmanState V c c ψ → IsNormalisedFeynmanState V c c' ψ' →
        AreEquivalentUpToSign c gf' V Set.univ ψ ψ') ∧
    (∀ P : PolarisedManifold 0, (∀ k, Subsingleton (P.cohomologyA k)) →
      ∀ (gf gf' : GaugeFixing P) (x : P.M × P.M), x.1 ≠ x.2 → gf'.propagator x = gf.propagator x) ∧
    ∀ {κ : Type} [Fintype κ] (H : MvPolynomial (κ ⊕ κ) ℂ) {t₁ t₂ : ℝ} {v v' : ℝ → ℝ}, t₁ < t₂ →
      Continuous v → Continuous v' → ∫ t in t₁..t₂, v t = 1 → ∫ t in t₁..t₂, v' t = 1 →
        ∃ φ : κ → MvPowerSeries (Fin 3 × κ) (PowerSeries (LaurentPolynomial ℂ)),
          (∀ i, IsPositionFunction (φ i)) ∧ positionState H v' t₁ t₂ = positionState H v t₁ t₂ -
            PowerSeries.C (hbarMonomial 1 2) • ∑ i, MvPowerSeries.pderiv _ (2, i) (φ i) :=
  sorry

/-- **The gluing axiom for BF-like theories** (Cattaneo, Mnev, Reshetikhin).

* Let the manifold `M` of dimension `d = n + 1 ≥ 2` be glued from `M₁` and `M₂` along `Σ`, and let
  `V` be an interaction on `M` that solves the classical master equation and is unimodular.  The
  pieces map smoothly to `M`, so that `V` restricts to them.  Take gauge fixings of the pieces and
  the states `ψ₁` and `ψ₂` of the restrictions of `V`.  Then `M` has
  a consequent gauge fixing, with representatives of the residual fields and a propagator made from
  those of the pieces, and for every such gauge fixing the state of `M` is `ψ_M = P_* (ψ₁ * ψ₂)`:
  the states of the pieces are paired along `Σ` and integrated over the fibres of
  `P : V₁ × V₂ → V_M`, the projection of the residual fields.
* In first-order quantum mechanics, where `d = 1`, let the interval `[t₁, t₃]` be cut at `t₂`.  Its
  state is the pairing of the states of `[t₁, t₂]` and `[t₂, t₃]`.  There are no residual fields.

Catalogue: qt-thm-w-part-bv-bfv-gluing-3
See more: cmr-perturbative-quantum-gauge p.10
See more: cmr-perturbative-quantum-gauge p.51
See more: cmr-perturbative-quantum-gauge p.66
Convention: `ψ_M` is the state for the gauge fixing consequent on those of the pieces (p.51); for `d = 1` only quantum mechanics on an interval is treated, with `q` given at its start and `p` at its end, as on p.66. -/
theorem isGluedFeynmanState_of_pieces :
    (∀ {n : ℕ} (_ : 1 ≤ n) {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}
      [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) (_ : V.SatisfiesCME)
      (_ : V.IsUnimodular),
      ∃ (f₁ : C^∞⟮𝓡∂ (n + 1), P₁.M; 𝓡∂ (n + 1), P.M⟯)
        (f₂ : C^∞⟮𝓡∂ (n + 1), P₂.M; 𝓡∂ (n + 1), P.M⟯),
        ⇑f₁ = G.fold ∘ Sum.inl ∧ ⇑f₂ = G.fold ∘ Sum.inr ∧
        ∀ {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P}
          (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) (c : ResidualBases g),
          let Functionals := fun {Q : PolarisedManifold n} {h : GaugeFixing Q}
              (b : ResidualBases h) =>
            List (compositeSpace n Q.N ι b.gaugeData.Res b.gaugeData.aPart b.gaugeData.deg).Point →
              PowerSeries (LaurentPolynomial ℂ)
          Nonempty (ConsequentGaugeFixing G g₁ g₂) ∧
            ∀ (k : ConsequentGaugeFixing G g₁ g₂) (ψ₁ : Functionals c₁) (ψ₂ : Functionals c₂),
              IsNormalisedFeynmanState (pullbackInteraction V f₁) c₁ c₁ ψ₁ →
              IsNormalisedFeynmanState (pullbackInteraction V f₂) c₂ c₂ ψ₂ →
                (∃ ψ : Functionals c, k.IsState c V ψ) ∧
                ∀ ψ : Functionals c, k.IsState c V ψ →
                  IsGluedFeynmanState G c₁ c₂ c ψ₁ ψ₂ ψ) ∧
    ∀ {κ : Type} [Fintype κ] (H : MvPolynomial (κ ⊕ κ) ℂ) {t₁ t₂ t₃ : ℝ}, t₁ < t₂ → t₂ < t₃ →
      IsMechanicsPairing (mechanicsState H t₁ t₂) (mechanicsState H t₂ t₃)
        (mechanicsState H t₁ t₃) :=
  sorry

end FurtherTheorems.BVBFVGluing
