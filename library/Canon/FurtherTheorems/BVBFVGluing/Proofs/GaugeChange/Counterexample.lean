/-
A change of the gauge fixing that changes the state by no coboundary.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.BasesChange
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.PointFibre
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.State

/-!
# In dimension one the faces of two vertices matter for a change of the gauge fixing

On the interval with both ends in the `A`-representation there is an interaction whose states for
two gauge fixings differ by no coboundary.

## Main results

* `FurtherTheorems.BVBFVGluing.exists_not_state_add_coboundary`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.BVBFVGluing

open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

/-- If a normalised state plus a functional is the normalised state of another gauge fixing, then
the functional is the torsion factor times the difference of the sums over graphs. -/
theorem eq_smul_sub_of_isNormalisedFeynmanState_add {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    [Fintype ι] {V : Interaction n P.M ι} {gf gf' : GaugeFixing P} {c : ResidualBases gf}
    {c' : ResidualBases gf'} {e : ℤ} {z : ℂ} (hz : z ≠ 0)
    (ht : IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z))
    {ξ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c' (constantCoefficient z e • comap (c.transition ι c)
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) + ξ)) :
    ξ = constantCoefficient z e •
      ((show List (c.gaugeData.variables ι).Point → StateRing from feynmanState V
        (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation) -
        feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨e', z', ht', hsum⟩ := eq_smul_transported h
  have heq := torsionFactor_change c c ht ht'
  rw [basisFactor_self, one_pow, Complex.ofReal_one, HahnSeries.single_zero_one, one_mul] at heq
  obtain rfl : e' = e := by
    by_contra hne
    have he := congrArg (fun s : LaurentSeries ℂ => s.coeff e) heq
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (Ne.symm hne)] at he
    exact hz he.symm
  obtain rfl := HahnSeries.single_injective _ heq
  rw [comap_transition_feynmanState_transported c c V] at hsum
  rw [smul_sub]
  exact eq_sub_of_add_eq' hsum

open GaugeDependence IntervalPropagator IntervalWitness in
/-- **In dimension one the faces where two vertices collapse are a condition of their own** for a
change of the gauge fixing: some interaction has all the other properties, and for two gauge fixings
whose propagators differ by a smooth function the states differ by no value of `ħ² Δ + Ω`.  This
operator takes different values on the two states (`GaugeDependence.interiorFaceSum_marks`) where
its square vanishes (`coeff_two_masterOperator_masterOperator`). -/
theorem exists_not_state_add_coboundary :
    ∃ (P : PolarisedManifold 0) (gf gf' : GaugeFixing P) (c : ResidualBases gf)
      (c' : ResidualBases gf') (k : ℕ) (V : Interaction 0 P.M (Fin k)),
      V.SatisfiesCME ∧ V.IsUnimodular ∧ HiddenFacesVanishBeyondTwo V c.gaugeData ∧
        (∃ γ : P.PairForm 0, Manifold.IsSmoothForm ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) γ ∧
          ∀ x, x.1 ≠ x.2 → gf'.propagator x = gf.propagator x + γ x) ∧
        ∃ ψ, IsNormalisedFeynmanState V c c ψ ∧
          ∀ φ ∈ formalFunctionals (c.gaugeData.variables (Fin k)) StateRing,
            ¬ IsNormalisedFeynmanState V c c'
              (ψ + masterOperator V c.gaugeData P.boundaryOrientation φ) := by
  have ht : IsTorsionFactor basesTwo (Fintype.card (Fin 6))
      (HahnSeries.single (6 : ℤ) (phase 1 1 IntervalEdge.bettiBoth ^ 6)) :=
    ⟨IntervalEdge.bettiBoth, IntervalEdge.basesBoth one_ne_zero, 1, basesTwo_match,
      isRelativeTorsion_two, by simp [torsionOrder, Finset.sum_range_succ, IntervalEdge.bettiBoth]⟩
  have hz : phase 1 1 IntervalEdge.bettiBoth ^ 6 ≠ 0 := pow_ne_zero _ (mul_ne_zero
    ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
    ((Complex.cpow_ne_zero_iff).2 (Or.inl (by simp))))
  exact ⟨space, gaugeA, gauge false, basesTwo, transportedBases basesTwo (gauge false), 6,
    interaction, TwoVertexNeeded.satisfiesCME_interaction, TwoVertexNeeded.isUnimodular_interaction,
    hiddenFacesVanishBeyondTwo_of_integral fun j x hx τ Q hQ q v => hiddenFaceIntegral_succ_eq_zero
      gaugeA.isPropagator.1 hx hQ v,
    ⟨-SecondGauge.bump, isSmoothForm_neg_bump, fun x _ => sub_eq_add_neg _ _⟩, _, ⟨_, _, ht, rfl⟩,
    fun φ hφ h => masterOperator_ne hφ hz 6 (eq_smul_sub_of_isNormalisedFeynmanState_add hz ht h)⟩

end FurtherTheorems.BVBFVGluing
