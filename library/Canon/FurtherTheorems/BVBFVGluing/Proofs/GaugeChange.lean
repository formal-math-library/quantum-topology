/-
A change of the gauge fixing changes the state by a coboundary: the proof.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.PositionState
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.UniquePropagator
import Canon.FurtherTheorems.BVBFVGluing.Proofs.GaugeChange.Coboundary
import Canon.FurtherTheorems.BVBFVGluing.Proofs.GaugeChange.SingleTarget
import Canon.FurtherTheorems.BVBFVGluing.Statements

/-!
# A change of the gauge fixing changes the state by a coboundary: proof

Two gauge fixings are joined by a path of propagators and representatives, along which the state
moves by values of the operator of the master equation.  If the propagators have different
singularities on the diagonal, this operator moves by a conjugation.

## Main results

* `FurtherTheorems.BVBFVGluing.state_add_coboundary_of_gaugeChange_proved`.
* `FurtherTheorems.BVBFVGluing.areEquivalentUpToSign_of_gaugeChange`: any other gauge fixing of a BF
  theory gives an equivalent state.
-/

open scoped Manifold

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

/-- If no monomial of the interaction has two `B`-fields, as in BF theories, then every other gauge
fixing gives an equivalent state.  The path of gauge fixings now moves the singularity of the
propagator, too, and the operator of the master equation is conjugated
(`exists_conjugation_transportedBases`); the faces of a marked edge give a factor times the state
(`markedInteriorSum_of_single_target`). -/
theorem areEquivalentUpToSign_of_gaugeChange {n : ℕ} (hn : 1 ≤ n) (P : PolarisedManifold n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) (hV : V.SatisfiesCME)
    (hu : V.IsUnimodular)
    (hB : ∀ t p p', (V.field t p).isRight → (V.field t p').isRight → p = p')
    {gf gf' : GaugeFixing P} (c : ResidualBases gf) (c' : ResidualBases gf')
    {ψ ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (hψ : IsNormalisedFeynmanState V c c ψ) (hψ' : IsNormalisedFeynmanState V c c' ψ') :
    AreEquivalentUpToSign c gf' V (Set.univ : Set StateRing) ψ ψ' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact areEquivalentUpToSign_of_single_target hB hV hu hψ hψ'

/-- **A change of the gauge fixing changes the state by a coboundary.**

Route: the source gives the velocity of the state along a path of data and refers to the methods of
the master equation for its proof.  Here, too, the velocity is a value of `ħ² Δ + Ω`
(`hasDerivAt_state_flow`, for `d = 1` `hasDerivAt_state_flow_of_all`), by the master equation of the
states with test coordinates added, which comes from Stokes' theorem on the configurations
(`configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue`).  Along the path the faces in
the interior contribute zero (`hiddenFacesVanish_add_smooth`).  In place of an integral over the
path the primitive solves a system of linear equations (`sub_mem_range_of_hasDerivAt`).  The path
exists since the difference of the propagators is a sum of products of primitives and a derivative
(`IsComplexForms.exists_primitives_eq`, for `d = 1` `exists_primitives_eq_of_points`).

If the singularity of the propagator changes, see `areEquivalentUpToSign_of_gaugeChange`.

For quantum mechanics the source computes the states.  Without residual fields two propagators agree
by the homotopy formula (`propagator_eq_of_subsingleton`).  Otherwise the derivative of an
expectation value by the value `∫ v` at a time is a derivative by `z⁺`
(`pderiv_inl_endVertices`). -/
theorem state_add_coboundary_of_gaugeChange_proved :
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
            PowerSeries.C (hbarMonomial 1 2) • ∑ i, MvPowerSeries.pderiv _ (2, i) (φ i) := by
  refine ⟨?_, fun hn P _ _ _ V hV hu hB _ _ c c' _ _ hψ hψ' =>
      areEquivalentUpToSign_of_gaugeChange hn P V hV hu hB c c' hψ hψ',
    fun P hP gf gf' x hx => propagator_eq_of_subsingleton hP gf gf' hx,
    fun H t₁ t₂ v v' _ _ _ _ _ => exists_positionState_eq_sub H v v' t₁ t₂⟩
  intro n P ι _ _ V hV hu gf gf' c c' hf h2 TwoPointForm η W Fields Functional D ⟨γ, hγ, he⟩ ψ hψ
  obtain ⟨ζ, hζ, h⟩ := exists_coboundary_of_smooth hV hu hf h2 hγ he
  exact exists_isNormalisedFeynmanState_add c' hζ h hψ

end FurtherTheorems.BVBFVGluing
