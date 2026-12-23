/-
Translations of the quantum observables of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Homotopy
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Invariant
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Action
import Canon.Lemmas.FieldTheory.FormTheory.Actions
import Canon.Lemmas.FieldTheory.FormTheory.QuantumContraction

/-!
# Translations of quantum observables of forms

The translations act smoothly on the quantum observables of a free theory of forms on `ℝⁿ`.  The
action is trivial up to homotopy, by contractions with constant vector fields.

## Main results

* `BVTheory.PairedForms.exists_quantum_translationAction`
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Set Filter

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N))

/-- The scales of radius `exp (-j)` tend to zero. -/
theorem tendsToZero_scale_neg : TendsToZero fun j : ℕ => X.scale (-j) :=
  X.tendsToZero_scale (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- The contractions with constant vector fields trivialise the derivatives along the axes. -/
theorem scaleDifferential_derivation_const (i : Fin n) {p : ℤ} {Y : Series X.fields}
    (hY : ∀ l, IsClassicalObservable univ p (Y l)) (σ : ℝ) (l : ℕ) :
    scaleDifferential X.deRham (X.regularised σ) 0
        (fun l => X.derivation (fun _ => -EuclideanSpace.single i 1) (Y l)) l +
      X.derivation (fun _ => -EuclideanSpace.single i 1)
        (scaleDifferential X.deRham (X.regularised σ) 0 Y l) = derivJet i (Y l) := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · refine (X.scaleDifferential_derivation contDiff_const hY σ l hw).trans ?_
    rw [X.lieDeriv_single, sum_const_regularised, (isFieldOperator_partialDeriv (fun _ => rfl)
      i).neg_sum_applyAt_neg (hY l) hw, coderivation_partialDeriv i (hY l)]
    rcases l with _ | l
    · exact add_zero _
    · have h0 : insertKernel (0 : Kernel X.fields 2) w = 0 := funext₂ fun _ _ => zero_mul _
      simp [shiftSeq, observableContract, onSmooth_apply _ hw, contract, h0,
        ((hY l).isDistribution _).map_zero]
  · simp [scaleDifferential, derivation, affineDerivation, derivJet, onSmooth_of_not _ hw]

variable {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn n)}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries X.gaugeFixing}
  {mul : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}
  {d : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}

/-- **The translations act smoothly on the quantum observables, trivially up to homotopy.** -/
theorem exists_quantum_translationAction (hF : X.quantisation.IsObservablesAlgebra F e mul d) :
    ∃ τ : F.TranslationAction fun U p =>
        {φ | ∃ ψ ∈ X.quantisation.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)},
      Nonempty τ.TrivialisingHomotopy := by
  have hI : X.quantisation.IsTranslationInvariant X.isFlat_gaugeFixing.isTranslationInvariant :=
    fun _ _ => rfl
  obtain ⟨τ, -, hτ⟩ := hI.exists_translationAction
    (X.isFlat_gaugeFixing.translate_scale (Real.exp_pos (-(0 : ℕ)))) hF
  obtain ⟨H, -⟩ := Quantisation.exists_trivialisingHomotopy hF X.tendsToZero_scale_neg τ hτ
    (fun i => X.isScaleDerivation_derivation contDiff_const
      (X.sum_const_propagator (-EuclideanSpace.single i 1)))
    (fun _ _ _ _ hY => X.derivation_derivation contDiff_const contDiff_const hY)
    (X.isRegularisedKernel_regularised _)
    fun i _ _ hY l => X.scaleDifferential_derivation_const i hY _ l
  exact ⟨τ, ⟨H⟩⟩

end BVTheory.PairedForms
