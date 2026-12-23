/-
Pushforwards of states to cohomological residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Representation
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.PlainLagrangian
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Canon.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Pushforwards of states to cohomological residual fields

Over a Lagrangian subspace that is the same for every component, the pushforward of a state to
cohomological residual fields exists and is the sum over graphs of a gauge fixing, times the torsion
factor.

## Main results

* `StatementNotions.BVBFV.exists_feynmanState_of_isPushforward`
* `StatementNotions.BVBFV.exists_isPushforward_componentSubspace`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [hd : DecidableEq ι]
  {W : ResidualSpace P} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {g : GaugeFixing P}

omit [Fintype ι] hd in
/-- A vector lies in a subspace that is the same for every component if its parts do. -/
theorem mem_componentSubspace {ρ : Type} {K : Bool → Submodule ℝ (ρ → ℝ)} (v : Bool × ι × ρ → ℝ) :
    v ∈ componentSubspace ι K ↔ ∀ b i, (fun r => v (b, i, r)) ∈ K b := by
  simp only [componentSubspace, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- **The pushforward of a state to cohomological residual fields** is a sum over graphs of a gauge
fixing with the same propagator up to a smooth form, times the torsion factor. -/
theorem exists_feynmanState_of_isPushforward (hV : V.toInteraction.IsUnimodular)
    {c : ResidualBases g} {M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ}
    {K : Bool → Submodule ℝ (W.Res → ℝ)} {Ψ : List (W.fields ι).Point → StateRing}
    (hΨ : W.IsState V Ψ) {Φ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing}
    (hΦ : W.IsPushforward (ResidualSpace.ofBases c) M (componentSubspace ι K) Ψ Φ) :
    ∃ (f : GaugeFixing P) (z : ℂ) (e : ℤ), (∃ γ : P.PairForm n,
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ f.propagator = W.propagator + γ) ∧
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      Φ = constantCoefficient z e • feynmanState V.toInteraction (transportedBases c f).gaugeData
        P.orientation P.boundaryOrientation := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  obtain ⟨hM, -, Ψ₀, z₀, d₀, hL, rfl⟩ := isPushforward_iff.1 hΦ
  have hz0 := Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hz
  have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz0] at hL'
  obtain ⟨K', hK', h⟩ := exists_state_reducedSpace_eq hV hM mem_componentSubspace hL'
  refine ⟨reducedFixing hM hK', z * z₀, e + d₀, ⟨kernelShift W K', isSmoothForm_kernelShift W K',
    rfl⟩, ?_, ?_⟩
  · rw [← HahnSeries.single_mul_single]
    exact (isTorsionFactor_ofBases_iff (c := c) ι).1
      (isTorsionFactor_mul_fibreConstant hM hz ⟨_, hL'⟩)
  · have h' := h.trans (feynmanState_reducedBases hM hK' V.toInteraction).symm
    have h2 : Ψ₀ = (PowerSeries.C (hbarMonomial z e) : StateRing) •
        (PowerSeries.C (hbarMonomial z⁻¹ (-e)) : StateRing) • Ψ₀ := by
      rw [monomial_smul_smul, inv_mul_cancel₀ hz0, neg_add_cancel]
      simp [hbarMonomial]
    rw [h2, monomial_smul_smul]
    exact congrArg ((PowerSeries.C (hbarMonomial (z * z₀) (e + d₀)) : StateRing) • ·) h'

/-- **A state can be pushed forward to any cohomological residual fields**, over a Lagrangian
subspace that is the same for every component. -/
theorem exists_isPushforward_componentSubspace (hV : V.toInteraction.IsUnimodular)
    {κ : LaurentSeries ℂ} (hκ : W.IsTorsionFactor ι κ) (c : ResidualBases g) :
    ∃ (M : Bool → (ResidualSpace.ofBases c).Res → W.Res → ℝ) (K : Bool → Submodule ℝ (W.Res → ℝ))
      (Ψ : List (W.fields ι).Point → StateRing)
      (Φ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing),
      W.IsState V Ψ ∧ W.IsPushforward (ResidualSpace.ofBases c) M (componentSubspace ι K) Ψ Φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨e, z, hz, rfl⟩ := Supplements.ResidualTorsion.exists_eq_single hκ
  obtain ⟨S⟩ := exists_splitting hM
  obtain ⟨κ₀, h⟩ := S.exists_isFibreIntegral_state (ι := ι) hV hM
  obtain ⟨d₀, z₀, rfl⟩ : ∃ d₀ z₀, κ₀ = HahnSeries.single d₀ z₀ := by
    obtain ⟨m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
    exact ⟨_, _, h⟩
  have hK : Submodule.span ℝ (range (S.line (ι := ι))) = componentSubspace ι S.lagrangian :=
    Submodule.ext fun v => (S.mem_span_line_iff v).trans (mem_componentSubspace v).symm
  rw [hK] at h
  exact ⟨M, _, _, _, isState_iff.2 ⟨z, e, hκ, rfl⟩, isPushforward_iff.2
    ⟨hM, Submodule.smul_mem _ _ (state_mem_formalFunctionals V.toInteraction W), _, z₀, d₀,
      h.smul (hbarMonomial z e), rfl⟩⟩

end StatementNotions.BVBFV

end
