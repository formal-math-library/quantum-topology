/-
States equivalent through a conjugation of the boundary operator.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReducedWitness
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentOperators
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# States equivalent through a conjugation

A conjugation of boundary operators, extended to all variables, carries the one operator `ħ² Δ + Ω`
to the other.  So two equivalences of states compose.

## Main definitions

* `StatementNotions.BVBFV.AreEquivalentThrough`: equivalence of states through a given conjugation.

## Main results

* `StatementNotions.BVBFV.AreEquivalentThrough.trans`
* `StatementNotions.BVBFV.exists_areEquivalentThrough_of_unit`: constants go into the conjugation.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf₁ gf' : GaugeFixing P} {ι : Type}
  {c : ResidualBases gf} {V : Interaction n P.M ι}

-- extensions for two gauge data agree only by unfolding their matchers
set_option smartUnfolding false in
/-- `u ⊗ 1` does not see the representatives. -/
theorem extendToResidual_transportedBases
    (u : (List ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData c.gaugeData.eta).variables ι).Point → StateRing)
    (F : List (c.gaugeData.variables ι).Point → StateRing) :
    extendToResidual (transportedBases c gf₁).gaugeData gf'.propagator u F =
      extendToResidual c.gaugeData c.gaugeData.eta u F :=
  rfl

/-- **A conjugation times a series starting with one** is a conjugation. -/
theorem isBoundaryConjugation_smul
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u)
    {a : StateRing} (ha : PowerSeries.constantCoeff a = 1) :
    IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation
      fun F => a • u F := by
  intro F hF hFw
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hu F hF hFw
  refine ⟨Submodule.smul_mem _ a h₁, fun pre post inA v₁ v₂ x y q α =>
      (congrArg (a * ·) (h₂ pre post inA v₁ v₂ x y q α)).trans (mul_left_comm a _ _),
    fun F' hF' hF'w => (congrArg (a • ·) (h₃ F' hF' hF'w)).trans (smul_add _ _ _), fun b => ?_,
    fun m hm l hl => (congrArg (a * ·) (h₅ m hm l hl)).trans (mul_zero a), fun l => ?_, ?_⟩
  · exact (congrArg (a • ·) (h₄ b)).trans (smul_comm _ _ _)
  · show PowerSeries.coeff 0 (a * u F l) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, ha, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h₆ l]
  · exact (congrArg (a • ·) h₇).trans (StateScaling.boundaryOperator_smul _ _).symm

/-- The value of a conjugation on the constant one starts with one. -/
theorem constantCoeff_conjugation_one
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u) :
    PowerSeries.constantCoeff (u one []) = 1 := by
  obtain ⟨-, -, -, -, -, h₆, -⟩ := hu one one_mem fun _ _ _ _ _ _ _ _ _ => by simp [one]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h₆]
  simp [one]

variable [Fintype ι] {Ψ Ψ₁ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- The functionals `Ψ`, for the gauge fixing of `c`, and `Ψ'`, for `gf'`, in the coordinates of
`c` are **equivalent through** the conjugation `u`: `u ⊗ 1` takes the one to the other, but for an
exact term. -/
def AreEquivalentThrough (c : ResidualBases gf) (gf' : GaugeFixing P) (V : Interaction n P.M ι)
    (u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing)
    (Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing) : Prop :=
  IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u ∧
  ∃ ξ : List (c.gaugeData.variables ι).Point → StateRing,
    IsSymmetricFunctional (G := c.gaugeData) ξ ∧ HasDegree (-1) ξ ∧
    Ψ' - extendToResidual c.gaugeData gf'.propagator u Ψ =
      masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ

/-- Equivalent states may be multiplied by the same series. -/
theorem AreEquivalentThrough.smul
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hΨ : IsSymmetricFunctional Ψ) (h : AreEquivalentThrough c gf' V u Ψ Ψ') (a : StateRing) :
    AreEquivalentThrough c gf' V u (a • Ψ) (a • Ψ') := by
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  refine ⟨hu, a • ξ, hξ.smul a, fun l hl => mul_eq_zero_of_right a (hd l hl), ?_⟩
  rw [StateScaling.masterOperator_smul, ← he, smul_sub,
    StateScaling.extendToResidual_smul hu a hΨ.1 hΨ.2]

/-- **A constant starting with one goes into the conjugation.** -/
theorem exists_areEquivalentThrough_of_unit
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation c.gaugeData gf'.propagator V P.boundaryOrientation u)
    {z : StateRing} (hz : PowerSeries.constantCoeff z = 1)
    {ξ : List (c.gaugeData.variables ι).Point → StateRing}
    (hξ : IsSymmetricFunctional (G := c.gaugeData) ξ) (hξd : HasDegree (-1) ξ)
    (h : z • Ψ' - extendToResidual c.gaugeData gf'.propagator u Ψ =
      masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ξ) :
    ∃ a : StateRing, a * z = 1 ∧ AreEquivalentThrough c gf' V (fun F => a • u F) Ψ Ψ' := by
  obtain ⟨w, rfl⟩ : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.2 (hz ▸ isUnit_one)
  set a : StateRing := ↑w⁻¹ with ha₀
  have ha : PowerSeries.constantCoeff a = 1 := by
    have := congrArg PowerSeries.constantCoeff w.inv_mul
    rwa [map_mul, hz, mul_one, map_one] at this
  refine ⟨a, w.inv_mul, isBoundaryConjugation_smul hu ha, a • ξ, hξ.smul a,
    fun l hl => mul_eq_zero_of_right a (hξd l hl), ?_⟩
  rw [StateScaling.masterOperator_smul, ← h, smul_sub, smul_smul, ha₀, Units.inv_mul, one_smul]
  exact congrArg (Ψ' - ·) (funext fun l => mul_left_comm _ a _)

/-- **Equivalence of states is transitive**, and the conjugations compose. -/
theorem AreEquivalentThrough.trans (hn : n ≠ 0)
    {u₁ : (List ((c.gaugeData.boundaryData gf₁.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf₁.propagator).variables ι).Point → StateRing}
    {u₂ : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hΨ : IsSymmetricFunctional Ψ) (hΨ₁ : IsSymmetricFunctional Ψ₁)
    (h₁ : AreEquivalentThrough c gf₁ V u₁ Ψ Ψ₁)
    (h₂ : AreEquivalentThrough (transportedBases c gf₁) gf' V u₂ Ψ₁ Ψ') :
    AreEquivalentThrough c gf' V (u₂ ∘ u₁) Ψ Ψ' := by
  obtain ⟨hu₁, ξ₁, hs, hξ₁d, he₁⟩ := h₁
  obtain ⟨hu₂, (ξ₂ : List (c.gaugeData.variables ι).Point → StateRing), hξ₂, hξ₂d, he₂⟩ := h₂
  have hs₂ : IsSymmetricFunctional (G := c.gaugeData) ξ₂ := hξ₂
  have hu₁' : IsBoundaryConjugation { c.gaugeData with eta := gf.propagator } gf₁.propagator V
    P.boundaryOrientation u₁ := hu₁
  have hu₂' : IsBoundaryConjugation { c.gaugeData with eta := gf₁.propagator } gf'.propagator V
    P.boundaryOrientation u₂ := hu₂
  rw [extendToResidual_with_eta (η' := c.gaugeData.eta), ← one_smul StateRing Ψ₁] at he₁
  have hl := (congrArg (Ψ' - ·) (extendToResidual_transportedBases (c := c) (gf₁ := gf₁)
    (gf' := gf') u₂ Ψ₁)).symm
  have hr := masterOperator_withForms_eq (V := V) (G := c.gaugeData) gf'.propagator
    (transportedBases c gf₁).gaugeData.chi (transportedBases c gf₁).gaugeData.chiDual
      P.boundaryOrientation ξ₂
  have hlr := (congrArg (· - _) (one_smul StateRing Ψ')).trans ((hl.trans he₂).trans hr)
  have he := smul_sub_extendToResidual_comp (G := c.gaugeData) hu₂' hn P.isClopen_aPart hu₁' hΨ hΨ₁
    hs hξ₁d he₁ hlr
  rw [mul_one, one_smul, one_smul, ← masterOperator_gaugeData_add V hn] at he
  exact ⟨isBoundaryConjugation_comp hu₁ hu₂',
    ξ₂ + extendToResidual c.gaugeData c.gaugeData.eta u₂ ξ₁,
    hs₂.add (isSymmetricFunctional_extendToResidual hu₂' hs), fun l hl =>
      (congrArg₂ (· + ·) (hξ₂d l hl) (hasDegree_extendToResidual hu₂' hs hξ₁d l hl)).trans
        (add_zero 0), (congrArg (Ψ' - ·) (extendToResidual_with_eta _ _)).trans he⟩

end StatementNotions.BVBFV
