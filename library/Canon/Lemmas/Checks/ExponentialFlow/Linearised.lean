/-
The linearised renormalisation group flow through exponentials.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Characterisation
import Canon.Lemmas.Checks.ExponentialFlow.GradedSeries
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Stable

/-!
# The formula for the flow of observables

The linearised flow with a propagator `P` along an interaction `A` with compact supports takes the
observable `O` to the observable `R` exactly if `B + ε R = ħ log (exp (ħ ∂_P) exp ((A + ε O) / ħ))`
modulo constants for an interaction `B`, where `ε² = 0`.  In other words `exp (ħ ∂_P)` takes
`exp (A / ħ)` to `exp (B / ħ)` and `O exp (A / ħ)` to `R exp (B / ħ)`, up to a constant factor.  On
a compact manifold all interactions have compact supports.

## Main results

* `Checks.ExponentialFlow.isObservableFlow_iff_expSeries`: the two descriptions agree.
-/

open BVTheory Finset PowerSeries Filter
open scoped Manifold ContDiff Nat

noncomputable section

universe u

namespace Checks.ExponentialFlow

section Path

variable {R V : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup V] [Module ℝ V] [Module R V]
  [Module Rᵐᵒᵖ V] [IsCentralScalar R V] [IsScalarTower ℝ R V]

/-- The value of a polynomial with coefficients in the algebra. -/
theorem valueAt_map_inclusion (p : Polynomial R) (t : ℝ) :
    valueAt t (p.map (inclusion R V : R →+* TrivSqZeroExt R V)) = inclusion R V (valueAt t p) := by
  rw [valueAt_eq_sum (N := p.natDegree + 1)
      ((Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_self _)),
    valueAt_eq_sum (Nat.lt_succ_self _), map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_map]; rfl

end Path

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {d : ℤ}

/-- The coefficients of a series as observables. -/
def seriesObservables {O : Series E} (h : ∀ i m, O i m ∈ observableTerms E m Set.univ d) (i : ℕ) :
    GradedObservables E d :=
  ⟨O i, mem_observableJets.2 (h i)⟩

variable {P : Kernel E 2} {γ η : ℝ → Series E}

/-- **Along the linearised flow the coefficients are polynomials in the time.** -/
theorem exists_gradedPolynomial (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t i m, η t i m ∈ observableTerms E m Set.univ d)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
      (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) (r : ℕ) :
    ∃ q : Polynomial (TrivSqZeroExt (Observables E) (GradedObservables E d)), ∀ t,
      valueAt t q = TrivSqZeroExt.inr (rescaledObservable (seriesObservables (hη t)) r) ∧
      valueAt t (timeDerivative q) = TrivSqZeroExt.inr (rescaledObservable
        (seriesObservables (flowOperator_mem hP (hγ t) (hη t))) r) := by
  obtain ⟨N, hN⟩ := exists_observablePath_eq_sum E r r
  let L : ℕ → Polynomial ℝ := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  have hval : ∀ (q : ℕ → Polynomial ℝ) (t : ℝ), valueAt t (∑ k ∈ range (N + 1),
      (q k).map (algebraMap ℝ (TrivSqZeroExt (Observables E) (GradedObservables E d))) *
        Polynomial.C (TrivSqZeroExt.inr (rescaledObservable (seriesObservables (hη k)) r))) =
      TrivSqZeroExt.inr (∑ k ∈ range (N + 1),
        (q k).eval t • rescaledObservable (seriesObservables (hη k)) r) := fun q t => by
    rw [map_sum, TrivSqZeroExt.inr_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_mul, valueAt_map_algebraMap, valueAt_C, ← Algebra.smul_def, TrivSqZeroExt.inr_smul]
  have hsum : ∀ (c : ℕ → ℝ) {O : Series E} (hO : ∀ i m, O i m ∈ observableTerms E m Set.univ d),
      (∀ j ≤ r, ∀ l ≤ r, O j l = ∑ k ∈ range (N + 1), c k • η k j l) →
      ∑ k ∈ range (N + 1), c k • rescaledObservable (seriesObservables (hη k)) r =
        rescaledObservable (seriesObservables hO) r := fun c O hO h => by
    refine gradedJet_injective (funext fun m => ?_)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    by_cases h' : ∃ i, 2 * i + m = r
    · obtain ⟨i, hi⟩ := h'
      simp only [gradedJet_rescaledObservable _ hi]
      exact (h i (by omega) m (by omega)).symm
    · have h0 := fun i hi => h' ⟨i, hi⟩
      simp [gradedJet_rescaledObservable_of_ne _ h0]
  refine ⟨∑ k ∈ range (N + 1),
      (L k).map (algebraMap ℝ (TrivSqZeroExt (Observables E) (GradedObservables E d))) *
        Polynomial.C (TrivSqZeroExt.inr (rescaledObservable (seriesObservables (hη k)) r)),
    fun t => ⟨?_, ?_⟩⟩
  · rw [hval, hsum _ (hη t) fun j hj l hl => (hN P γ η d hP hγ hd hη hdη t j hj l hl).1]
  · have hder : timeDerivative (∑ k ∈ range (N + 1),
        (L k).map (algebraMap ℝ (TrivSqZeroExt (Observables E) (GradedObservables E d))) *
          Polynomial.C (TrivSqZeroExt.inr (rescaledObservable (seriesObservables (hη k)) r))) =
        ∑ k ∈ range (N + 1), (Polynomial.derivative (L k)).map
          (algebraMap ℝ (TrivSqZeroExt (Observables E) (GradedObservables E d))) *
          Polynomial.C (TrivSqZeroExt.inr (rescaledObservable (seriesObservables (hη k)) r)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [timeDerivative, LinearMap.restrictScalars_apply, Polynomial.derivative_mul,
          Polynomial.derivative_C, mul_zero, add_zero, Polynomial.derivative_map]
    rw [hder, hval, hsum _ (flowOperator_mem hP (hγ t) (hη t))
      fun j hj l hl => (hN P γ η d hP hγ hd hη hdη t j hj l hl).2]

/-- **The path of the linearised flow as a power series**, with the interaction in the algebra of
observables and the observable in the module. -/
theorem exists_extendedSeries_of_path (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hγc : ∀ t i k, HasCompactSupportIn (γ t i k) Set.univ)
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t i m, η t i m ∈ observableTerms E m Set.univ d)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
      (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) :
    ∃ (F : (Polynomial (TrivSqZeroExt (Observables E) (GradedObservables E d)))⟦X⟧)
      (C : ℝ → ℝ⟦X⟧), constantCoeff F = 0 ∧ C 0 = 0 ∧ (∀ t, constantCoeff (C t) = 0) ∧
      (∀ t, seriesAt t F = PowerSeries.map (inclusion (Observables E) (GradedObservables E d) :
          Observables E →+* TrivSqZeroExt (Observables E) (GradedObservables E d))
            (rescaled (coefficients (hγ t) (hγc t)) +
              PowerSeries.map (algebraMap ℝ (Observables E)) (C t)) +
          moduleSeries (Observables E) (rescaledObservable (seriesObservables (hη t)))) ∧
      ∀ t, seriesAt t (onCoeff timeDerivative F) =
        onCoeff (extended (contraction hP) (gradedContraction hP)) (seriesAt t F) +
          (1 / 2 : ℝ) • failure (onCoeff (extended (contraction hP) (gradedContraction hP)))
            (seriesAt t F) (seriesAt t F) := by
  obtain ⟨F, C, hF, h0, hC, hFt, hv⟩ := exists_series_of_path hP hγ hγc hd
  choose q hq using exists_gradedPolynomial hP hγ hd hη hdη
  let ι : Observables E →+* TrivSqZeroExt (Observables E) (GradedObservables E d) :=
    inclusion (Observables E) (GradedObservables E d)
  have hmap : ∀ t (G : (Polynomial (Observables E))⟦X⟧),
      seriesAt t (PowerSeries.map (Polynomial.mapRingHom ι) G) =
        PowerSeries.map ι (seriesAt t G) := fun t G => by
    ext r : 1
    rw [coeff_seriesAt, coeff_map, coeff_map, coeff_seriesAt]
    exact valueAt_map_inclusion _ t
  have hmod : ∀ t (p : ℕ → Polynomial (TrivSqZeroExt (Observables E) (GradedObservables E d)))
      (g : ℕ → GradedObservables E d), (∀ r, valueAt t (p r) = TrivSqZeroExt.inr (g r)) →
      seriesAt t (X * PowerSeries.mk p) = moduleSeries (Observables E) g := fun t p g h => by
    rw [map_mul, moduleSeries]
    congr 1
    · exact PowerSeries.map_X _
    · ext r : 1
      rw [coeff_seriesAt, coeff_mk, coeff_mk, h]
  have hFt' : ∀ t, seriesAt t (PowerSeries.map (Polynomial.mapRingHom ι) F + X * PowerSeries.mk q) =
      PowerSeries.map ι (seriesAt t F) +
        moduleSeries (Observables E) (rescaledObservable (seriesObservables (hη t))) := fun t => by
    rw [map_add, hmap, hmod t q _ fun r => (hq r t).1]
  refine ⟨PowerSeries.map (Polynomial.mapRingHom ι) F + X * PowerSeries.mk q, C, ?_, h0, hC,
    fun t => by rw [hFt', hFt], fun t => ?_⟩
  · rw [map_add, map_mul, constantCoeff_X, zero_mul, add_zero, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map, coeff_zero_eq_constantCoeff_apply, hF, map_zero]
  have hder : onCoeff timeDerivative
      (PowerSeries.map (Polynomial.mapRingHom ι) F + X * PowerSeries.mk q) =
      PowerSeries.map (Polynomial.mapRingHom ι) (onCoeff timeDerivative F) +
        X * PowerSeries.mk fun r => timeDerivative (q r) := by
    ext r : 1
    rw [coeff_onCoeff, map_add, map_add, map_add, coeff_map, coeff_map, coeff_onCoeff]
    congr 1
    · exact (Polynomial.derivative_map (coeff r F) ι)
    · rcases r with _ | r
      · simp
      · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk]
  rw [hder, map_add, hmap, hmod t _ _ fun r => (hq r t).2, hFt', velocity_add_moduleSeries, hv]
  refine congrArg (fun g => _ + moduleSeries (Observables E) g) (funext fun r => ?_)
  rw [← rescaledObservable_flowOperator hP (hγ t) (hγc t) _ fun i => ?_]
  · refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [hFt, map_add, coeff_map, moduleFailure_add_algebraMap (isSecondOrder_contraction hP)]
  · rfl

/-- **The exponentials along a path of the linearised flow.** -/
theorem exists_constants_of_path (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hγc : ∀ t i k, HasCompactSupportIn (γ t i k) Set.univ)
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t i m, η t i m ∈ observableTerms E m Set.univ d)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
      (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) :
    ∃ C : ℝ⟦X⟧, constantCoeff C = 0 ∧
      (∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
          (coeff r (expSeries (rescaled (coefficients (hγ 0) (hγc 0))))) =
        coeff r (expSeries (rescaled (coefficients (hγ 1) (hγc 1)) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C))) ∧
      ∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (gradedContraction hP ^ k)
          (∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients (hγ 0) (hγc 0)))) •
            rescaledObservable (seriesObservables (hη 0)) p.2) =
        ∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients (hγ 1) (hγc 1)) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C)) •
            rescaledObservable (seriesObservables (hη 1)) p.2 := by
  obtain ⟨F, C, hF, h0, hC, hFt, hv⟩ := exists_extendedSeries_of_path hP hγ hγc hd hη hdη
  have hf : ∀ t, constantCoeff (rescaled (coefficients (hγ t) (hγc t)) +
      PowerSeries.map (algebraMap ℝ (Observables E)) (C t)) = 0 := fun t => by
    rw [map_add, constantCoeff_rescaled, zero_add, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hC, map_zero]
  have key := eventually_sum_coeff_expSeries_eq
    (isSecondOrder_extended_contraction (d := d) hP) hF hv
  refine ⟨C 1, hC 1, fun r => ?_, fun r => ?_⟩
  · filter_upwards [key r] with N hN
    have h := congrArg TrivSqZeroExt.fst hN
    simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul, fst_extended_pow, hFt,
      fst_coeff_expSeries (hf _)] at h
    rwa [h0, map_zero, add_zero] at h
  · filter_upwards [key (r + 1)] with N hN
    have h := congrArg TrivSqZeroExt.snd hN
    simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, snd_extended_pow, hFt,
      snd_coeff_expSeries (hf _)] at h
    rwa [h0, map_zero, add_zero] at h

/-- **The flow of observables is `B + ε R = ħ log (exp (ħ ∂_P) exp ((A + ε O) / ħ))` modulo
constants, with `ε² = 0`**, for an interaction `A` with compact supports.  With `ħ = z²` and the
fields multiplied by `z`, the flow along `A` takes the observable `O` to the observable `R` exactly
if there are an interaction `B` with compact supports and constants `C` such that the exponential of
`∂_P` takes `exp (A / ħ)` to `exp (B / ħ + C)` and `exp (A / ħ) O` to `exp (B / ħ + C) R`. -/
theorem isObservableFlow_iff_expSeries (hP : IsContractionKernel P) {A O R : Series E}
    (hA : IsInteraction A) (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ)
    (hO : ∀ i m, O i m ∈ observableTerms E m Set.univ d)
    (hR : ∀ i m, R i m ∈ observableTerms E m Set.univ d) :
    IsObservableFlow P A O R ↔ ∃ (B : Series E) (hB : IsInteraction B)
      (hBc : ∀ i k, HasCompactSupportIn (B i k) Set.univ) (C : ℝ⟦X⟧), constantCoeff C = 0 ∧
      (∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
          (coeff r (expSeries (rescaled (coefficients hA hAc)))) =
        coeff r (expSeries (rescaled (coefficients hB hBc) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C))) ∧
      ∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (gradedContraction hP ^ k)
          (∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hA hAc))) •
            rescaledObservable (seriesObservables hO) p.2) =
        ∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hB hBc) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C)) •
            rescaledObservable (seriesObservables hR) p.2 := by
  have forward : ∀ {R : Series E} (hR : ∀ i m, R i m ∈ observableTerms E m Set.univ d),
      IsObservableFlow P A O R → ∃ (B : Series E) (hB : IsInteraction B)
      (hBc : ∀ i k, HasCompactSupportIn (B i k) Set.univ) (C : ℝ⟦X⟧), constantCoeff C = 0 ∧
      (∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
          (coeff r (expSeries (rescaled (coefficients hA hAc)))) =
        coeff r (expSeries (rescaled (coefficients hB hBc) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C))) ∧
      ∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (gradedContraction hP ^ k)
          (∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hA hAc))) •
            rescaledObservable (seriesObservables hO) p.2) =
        ∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hB hBc) +
          PowerSeries.map (algebraMap ℝ (Observables E)) C)) •
            rescaledObservable (seriesObservables hR) p.2 := fun {R} hR h => by
    have h' := h
    obtain ⟨γ, -, hγ0, hγ, -, -, -, hd, -⟩ := h'
    obtain ⟨η, rfl, rfl, hη, hdη⟩ := h.exists_path hP hγ0 hγ hd hO
    subst hγ0
    have hγc := hasCompactSupportIn_of_path hP hγ hd hAc
    exact ⟨γ 1, hγ 1, hγc 1, exists_constants_of_path hP hγ hγc hd hη hdη⟩
  refine ⟨forward hR, fun ⟨B, hB, hBc, C, hC, h₁, h₂⟩ => ?_⟩
  obtain ⟨R', hR', hR'm⟩ := exists_isObservableFlow hP
    ((isRGFlow_iff_expSeries hP hA hAc hB hBc).2 ⟨C, hC, h₁⟩) hO
  obtain ⟨B', hB', hBc', C', hC', h₁', h₂'⟩ := forward hR'm hR'
  have e : expSeries (rescaled (coefficients hB hBc) +
      PowerSeries.map (algebraMap ℝ (Observables E)) C) =
      expSeries (rescaled (coefficients hB' hBc') +
        PowerSeries.map (algebraMap ℝ (Observables E)) C') := PowerSeries.ext fun r =>
    let ⟨_, hN⟩ := ((h₁ r).and (h₁' r)).exists
    hN.1.symm.trans hN.2
  have h0 : constantCoeff (rescaled (coefficients hB hBc) +
      PowerSeries.map (algebraMap ℝ (Observables E)) C) = 0 := by
    rw [map_add, constantCoeff_rescaled, zero_add, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hC, map_zero]
  have h₃ := eq_of_sum_smul_eq (coeff_zero_expSeries h0) fun r =>
    let ⟨_, hN⟩ := ((h₂ r).and (h₂' r)).exists
    hN.1.symm.trans (by rw [hN.2, e])
  have h₄ := eq_of_rescaledObservable_eq h₃
  have h₅ : R = R' := funext fun i => congrArg gradedJet (congrFun h₄ i)
  rwa [h₅]

end Checks.ExponentialFlow
