/-
The quantum master equation in terms of exponentials.
-/
import Canon.Lemmas.Checks.ExponentialFlow.GradedSeries
import Canon.Lemmas.Checks.ExponentialFlow.IntoModule
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz
import Canon.Lemmas.FurtherTheory.BV.RegularisedBracket

/-!
# The quantum master equation and exponentials

An interaction `I` with compact supports solves the quantum master equation
`Q I + ħ Δ_K I + ½ {I, I}_K = 0` exactly if `(Q + ħ Δ_K) exp (I / ħ) = 0`.

## Main definitions

* `Checks.ExponentialFlow.quantumOperator`: the operator `Q + Δ_K` on observables of degree zero.

## Main results

* `Checks.ExponentialFlow.masterEquation_iff_expSeries`: the two forms of the equation agree.
-/

open BVTheory Finset PowerSeries
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {Q : FieldOp E} {K : Kernel E 2}
  (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
  (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)

include hQ in
/-- The derivation of an observable of degree zero has degree one. -/
theorem observableDerivation_jet_mem (X : Observables E) :
    observableDerivation Q (jet X) ∈ observableJets E 1 :=
  mem_observableJets.2 ((isClassicalObservable_jet X).observableDerivation hQ).coeff

include hK hKe in
/-- The contraction of an observable of degree zero with a kernel of degree one has degree one. -/
theorem observableContract_jet_mem (X : Observables E) :
    observableContract K (jet X) ∈ observableJets E 1 :=
  mem_observableJets.2 ((isClassicalObservable_jet X).observableContract hK hKe).coeff

/-- The operator `Q + Δ_K` from the observables of degree zero to those of degree one. -/
def quantumOperator : Observables E →ₗ[ℝ] GradedObservables E 1 where
  toFun X := ⟨observableDerivation Q (jet X) + observableContract K (jet X),
    Submodule.add_mem _ (observableDerivation_jet_mem hQ X) (observableContract_jet_mem hK hKe X)⟩
  map_add' X Y := gradedJet_injective <| by
    show observableDerivation Q (jet X + jet Y) + observableContract K (jet X + jet Y) = _
    rw [observableDerivation_add, observableContract_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c X := gradedJet_injective <| by
    show observableDerivation Q (c • jet X) + observableContract K (c • jet X) = _
    rw [observableDerivation_smul, observableContract_smul, ← smul_add]
    rfl

/-- The Taylor coefficients of the image. -/
theorem gradedJet_quantumOperator (X : Observables E) :
    gradedJet (quantumOperator hQ hK hKe X) =
      observableDerivation Q (jet X) + observableContract K (jet X) :=
  rfl

/-- On smooth arrays the operator is `Q` and the BV Laplacian. -/
theorem gradedJet_quantumOperator_apply (X : Observables E) {m : ℕ} {w : Kernel E m}
    (hw : IsSmoothKernel w) : gradedJet (quantumOperator hQ hK hKe X) m w =
      opDerivation Q (jet X m) w + bvLaplacian K (jet X (2 + m)) w := by
  rw [gradedJet_quantumOperator, Pi.add_apply, Pi.add_apply, observableDerivation,
    opDerivationSmooth_apply _ _ hw, FurtherTheory.BV.bvLaplacian_eq_contract (p := 0)
      (A := fun _ => jet X) hK hKe (fun _ => isClassicalObservable_jet X) 0 m hw, zpow_zero,
    one_smul]

/-- **The failure of `Q + Δ_K` to be a derivation** is the cross contraction with `K`. -/
theorem gradedJet_operatorFailure (X Y : Observables E) :
    gradedJet (operatorFailure (quantumOperator hQ hK hKe) X Y) =
      observableCross K (jet X) (jet Y) := by
  have hX := isClassicalObservable_jet X
  have hY := isClassicalObservable_jet Y
  have hDX := isClassicalObservable_gradedJet (quantumOperator hQ hK hKe X)
  have h₁ := observableDerivation_observableMul hQ hX hY
  have h₂ := observableContract_observableMul hK hKe hX hY
  have h₃ := observableMul_comm hY hDX
  rw [gradedJet_quantumOperator, observableMul_add_left] at h₃
  rw [zpow_zero, one_smul] at h₁
  rw [mul_zero, zpow_zero, one_smul] at h₂
  rw [zero_mul, Int.negOnePow_zero, one_smul] at h₃
  rw [operatorFailure, map_sub, map_sub, gradedJet_smul, gradedJet_smul, gradedJet_quantumOperator,
    gradedJet_quantumOperator, gradedJet_quantumOperator, jet_mul, h₁, h₂, h₃,
    observableMul_add_right (jet_mem X) (observableDerivation_jet_mem hQ Y)
      (observableContract_jet_mem hK hKe Y)]
  abel

/-- This failure is a derivation in the first argument. -/
theorem operatorFailure_mul (X Y Z : Observables E) :
    operatorFailure (quantumOperator hQ hK hKe) (X * Y) Z =
      X • operatorFailure (quantumOperator hQ hK hKe) Y Z +
        Y • operatorFailure (quantumOperator hQ hK hKe) X Z := by
  have h := observableCross_observableMul_left hK (isClassicalObservable_jet X)
    (isClassicalObservable_jet Y) (isClassicalObservable_jet Z)
  rw [zero_mul, zpow_zero, one_smul] at h
  refine gradedJet_injective ?_
  rw [gradedJet_operatorFailure, jet_mul, h, map_add, gradedJet_smul, gradedJet_smul,
    gradedJet_operatorFailure, gradedJet_operatorFailure]

variable {A : Series E} (hA : IsInteraction A)
  (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ) {r i m : ℕ}

/-- The left hand side of the quantum master equation, in terms of the power series of the
interaction. -/
theorem gradedJet_operatorVelocity (h : 2 * i + m = r + 2) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    gradedJet (operatorVelocity (quantumOperator hQ hK hKe)
        (rescaled (coefficients hA hAc)) r) m w =
      opDerivation Q (A i m) w + hbarShift (fun _ => bvLaplacian K) A i m w +
        (1 / 2 : ℝ) * regularisedBracket K A A i m w := by
  have hA' : ∀ j, IsClassicalObservable Set.univ 0 (A j) := fun j =>
    isClassicalObservable_jet (coefficients hA hAc j)
  rw [operatorVelocity, map_add, map_smul, map_sum, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, gradedJet_quantumOperator_apply _ _ _ _ hw]
  simp only [gradedJet_operatorFailure]
  rw [sum_observableCross_rescaled K hA hAc h hw, seriesCross_eq_jets K A A i hw,
    FurtherTheory.BV.regularisedBracket_eq_cross hK hKe hA' hA' i m hw, add_zero, zpow_zero,
    one_mul, jet_coeff_rescaled _ h]
  congr 2
  rcases i with _ | i
  · rw [jet_coeff_rescaled_of_ne _ fun j hj => by omega]
    simp [bvLaplacian, contract, hbarShift]
  · rw [jet_coeff_rescaled (i := i) _ (by omega)]
    rfl

/-- The other Taylor coefficients of this series are zero. -/
theorem gradedJet_operatorVelocity_of_ne (h : ∀ i, 2 * i + m ≠ r + 2) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    gradedJet (operatorVelocity (quantumOperator hQ hK hKe)
      (rescaled (coefficients hA hAc)) r) m w = 0 := by
  rw [operatorVelocity, map_add, map_smul, map_sum, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, gradedJet_quantumOperator_apply _ _ _ _ hw]
  simp only [gradedJet_operatorFailure]
  rw [sum_observableCross_rescaled_of_ne K hA hAc h, jet_coeff_rescaled_of_ne _ h,
    jet_coeff_rescaled_of_ne _ fun j hj => h (j + 1) (by omega)]
  simp [opDerivation, bvLaplacian, contract]

/-- An observable of degree one has no constant term. -/
theorem gradedJet_one_zero (X : GradedObservables E 1) {w : Kernel E 0} (hw : IsTestKernel w) :
    gradedJet X 0 w = 0 :=
  (mem_observableJets.1 (gradedJet_mem X) 0).2.2.2 w hw fun x α h => by
    simp [FieldBundle.wordDegree] at h

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
include hA in
/-- The first coefficient of the quantum master equation is always zero. -/
theorem masterEquation_zero_one (w : Kernel E 1) :
    opDerivation Q (A 0 1) w + hbarShift (fun _ => bvLaplacian K) A 0 1 w +
      (1 / 2 : ℝ) * regularisedBracket K A A 0 1 w = 0 := by
  have h1 : A 0 1 = 0 := hA.apply_of_lt 1 (by norm_num)
  have h2 : seriesCross K A A 0 1 = 0 := seriesCross_eq_zero hA fun j l hjl => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 0 := by omega
    exact hA.apply_zero 0
  simp [h1, h2, opDerivation, hbarShift, regularisedBracket]

include hQ hK hKe in
/-- **The quantum master equation says that `(Q + ħ Δ_K) exp (I / ħ) = 0`**, for an interaction `I`
with compact supports: with `ħ = z²` and the fields multiplied by `z`, all coefficients of the
exponential of `I / ħ` are taken to zero by `Q + Δ_K`. -/
theorem masterEquation_iff_expSeries :
    (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w →
      opDerivation Q (A i m) w + hbarShift (fun _ => bvLaplacian K) A i m w +
        (1 / 2 : ℝ) * regularisedBracket K A A i m w = 0) ↔
    ∀ r m (w : Kernel E m), IsTestKernel w →
      opDerivation Q (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) m) w +
        bvLaplacian K (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) (2 + m)) w =
          0 := by
  have hext : ∀ X : GradedObservables E 1,
      X = 0 ↔ ∀ m (w : Kernel E m), IsTestKernel w → gradedJet X m w = 0 := fun X => by
    refine ⟨fun h m w _ => by simp [h], fun h => gradedJet_injective (funext fun m => ?_)⟩
    exact (mem_observableJets.1 (gradedJet_mem X) m).1.ext_of_testKernel
      (mem_observableJets.1 (gradedJet_mem 0) m).1 fun w hw => (h m w hw).trans (by simp)
  have key := forall_apply_coeff_expSeries_eq_zero_iff (operatorFailure_mul hQ hK hKe)
    (constantCoeff_rescaled hA hAc)
  simp only [hext] at key
  have h₁ : (∀ r m (w : Kernel E m), IsTestKernel w →
      opDerivation Q (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) m) w +
        bvLaplacian K (jet (coeff r (expSeries (rescaled (coefficients hA hAc)))) (2 + m)) w = 0) ↔
      ∀ r m (w : Kernel E m), IsTestKernel w → gradedJet (quantumOperator hQ hK hKe
        (coeff r (expSeries (rescaled (coefficients hA hAc))))) m w = 0 :=
    forall₄_congr fun r m w hw => by rw [gradedJet_quantumOperator_apply _ _ _ _ hw.1]
  rw [h₁, key]
  refine ⟨fun h r m w hw => ?_, fun h i m hm w hw => ?_⟩
  · by_cases hr : ∃ i, 2 * i + m = r + 2
    · obtain ⟨i, hi⟩ := hr
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact gradedJet_one_zero _ hw
      · rw [gradedJet_operatorVelocity hQ hK hKe hA hAc hi hw.1, h i m hm w hw]
    · exact gradedJet_operatorVelocity_of_ne hQ hK hKe hA hAc (fun i hi => hr ⟨i, hi⟩) hw.1
  · by_cases hr : ∃ r, 2 * i + m = r + 2
    · obtain ⟨r, hr⟩ := hr
      rw [← gradedJet_operatorVelocity hQ hK hKe hA hAc hr hw.1, h r m w hw]
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 1 := by
        by_contra hne
        exact hr ⟨2 * i + m - 2, by omega⟩
      exact masterEquation_zero_one hA w

end Checks.ExponentialFlow
