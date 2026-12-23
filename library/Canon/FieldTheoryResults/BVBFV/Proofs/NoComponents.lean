/-
States of field theories without components.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.NoComponents
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition

/-!
# States without components

Over a Lie algebra that is zero fields have no components: the state is the torsion factor, and
pushforwards are the states themselves.

## Main results

* `StatementNotions.BVBFV.eq_of_isPushforwardState_of_isEmpty`
* `StatementNotions.BVBFV.isStateChange_self_of_isEmpty`
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [IsEmpty ι]
  {V : Interaction n P.M ι} [IsEmpty V.Monomial] {W W' : ResidualSpace P}

omit [IsEmpty ι] in
/-- Without components the full state is one. -/
theorem state_nil_of_isEmpty : W.state V [] = 1 := by
  refine (mul_nil _ _).trans ?_
  rw [exp_nil, one_mul]
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | k
  · rw [coeff_zero_feynmanState_empty, PowerSeries.coeff_one, if_pos rfl]
  · rw [feynmanState, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg k.succ_ne_zero,
      Fintype.sum_empty, smul_zero]

/-- **Without components a pushforward of a state is the state.** -/
theorem eq_of_isPushforwardState_of_isEmpty {M : Bool → W'.Res → W.Res → ℝ}
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState V W W' M φ) (hψ : IsNormalisedState V W' ψ) : φ = ψ := by
  obtain ⟨κ, κ₀, Ψ, f, hM, hκ, hΨ, hf, rfl⟩ := hφ
  obtain ⟨κ', f', hκ', hf', rfl⟩ := hψ
  obtain rfl : κ' = κ * κ₀ :=
    isTorsionFactor_unique hκ' (isTorsionFactor_mul_fibreConstant hM hκ hΨ)
  have := isEmpty_point (n := n) (ι := ι) (N := P.N) (ρ := W'.Res) (s := P.aPart) (deg := W'.deg)
  have he : Ψ [] = W'.state V [] := by
    rw [(eq_one_of_isFibreIntegral hΨ).2, state_nil_of_isEmpty, state_nil_of_isEmpty]
  refine congrArg _ (funext fun l => ?_)
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x => this.elim x
  refine HahnSeries.ext (funext fun e => ?_)
  rw [(hf [] e).2, (hf' [] e).2, he]

/-- Without components the operators of the master equation are zero. -/
theorem operators_eq_zero_of_isEmpty (η : P.PairForm n)
    (F : List (W'.gaugeData.variables ι).Point → StateRing) :
    boundaryOperator V { W'.gaugeData with eta := η } P.boundaryOrientation F = 0 ∧
      masterOperator V { W'.gaugeData with eta := η } P.boundaryOrientation F = 0 := by
  have := isEmpty_point (n := n) (ι := ι) (N := P.N) (ρ := W'.Res) (s := P.aPart) (deg := W'.deg)
  have h : boundaryOperator V { W'.gaugeData with eta := η } P.boundaryOrientation F = 0 := by
    funext l
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun x => this.elim x
    refine PowerSeries.ext fun K => ?_
    simp [boundaryOperator, boundaryDeRhamOperator, boundaryDeRhamAux,
      perturbativeBoundaryOperator, collapseTerm]
  refine ⟨h, funext fun l => ?_⟩
  rw [masterOperator, h]
  simp [residualLaplacian]

/-- **Without components a state that changes changes into itself.** -/
theorem isStateChange_self_of_isEmpty (hn : n ≠ 0) {η η' : P.PairForm n}
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsStateChange V W' η η' φ ψ) : IsStateChange V W' η η' φ φ := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, IsBoundaryEndomorphism V W' η Ω := by
    obtain ⟨⟨Ω, -, -, -, hΩ, -⟩, -⟩ := h
    exact ⟨Ω, hΩ⟩
  exact (isStateChange_congr V W' (η := η) (η₁ := η) (η' := η) (η₂ := η') (fun _ => rfl) fun F =>
    (operators_eq_zero_of_isEmpty η F).1.trans (operators_eq_zero_of_isEmpty η' F).1.symm).1
      (isStateChange_refl hn (fun t => isEmptyElim t) hΩ h.mem.1 h.closed.1)

end StatementNotions.BVBFV
