/-
The renormalisation group flow through exponentials.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Path
import Canon.Lemmas.Checks.ExponentialFlow.Velocity
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ExistsInteraction

/-!
# The renormalisation group flow through exponentials

The flow with a propagator `P` takes an interaction `A` with compact supports to
`ħ log (exp (ħ ∂_P) exp (A / ħ))` modulo constants.  With `ħ = z²` and the fields multiplied by `z`
the exponents are power series in `z` without constant term, and `ħ ∂_P` becomes `∂_P`.

## Main results

* `Checks.ExponentialFlow.hasCompactSupportIn_of_path`: the flow keeps compact supports.
* `Checks.ExponentialFlow.exists_series_of_path`: a path of the flow as a power series.
* `Checks.ExponentialFlow.exists_constants_of_isRGFlow`: the exponential of `∂_P` takes the
  exponential of `A / ħ` to that of `B / ħ` plus constants.
-/

open BVTheory Finset PowerSeries Filter
open scoped Manifold ContDiff Nat

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M}

/-- Observables with equal values on test kernels are equal. -/
theorem observables_ext {X Y : Observables E}
    (h : ∀ m (w : Kernel E m), IsTestKernel w → jet X m w = jet Y m w) : X = Y :=
  jet_injective (funext fun m => (mem_observableJets.1 (jet_mem X) m).1.ext_of_testKernel
    (mem_observableJets.1 (jet_mem Y) m).1 (h m))

/-- The value of an observable at the zero field. -/
def valueAtZero : Observables E →ₗ[ℝ] ℝ where
  toFun X := jet X 0 fun _ _ => 1
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- The Taylor coefficient of degree zero is given by the value at the zero field. -/
theorem jet_zero_apply (X : Observables E) (w : Kernel E 0) :
    jet X 0 w = valueAtZero X * observableOne E 0 w := by
  have h : w = w Fin.elim0 Fin.elim0 • (fun _ _ => 1 : Kernel E 0) := by
    funext x α
    rw [Subsingleton.elim x Fin.elim0, Subsingleton.elim α Fin.elim0]
    simp
  conv_lhs => rw [h]
  rw [(mem_observableJets.1 (jet_mem X) 0).1.map_smul_all, mul_comm]
  rfl

/-- The Taylor coefficients of a constant. -/
theorem jet_algebraMap (c : ℝ) (m : ℕ) (w : Kernel E m) :
    jet (algebraMap ℝ (Observables E) c) m w = c * observableOne E m w := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, jet_one]
  rfl

variable {P : Kernel E 2} {γ : ℝ → Series E}

/-- **The flow keeps compact supports.** -/
theorem hasCompactSupportIn_of_path (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (h0 : ∀ i k, HasCompactSupportIn (γ 0 i k) Set.univ) (t : ℝ) (i k : ℕ) :
    HasCompactSupportIn (γ t i k) Set.univ := by
  obtain ⟨γ', h, hγ', hmem, hd'⟩ := exists_interactionPath hP (hγ 0) fun i k =>
    ⟨(hγ 0).isDistribution i k, h0 i k, (hγ 0).isSymmetric i k, (hγ 0).isOfDegree i k⟩
  rw [interactionPath_unique hγ hγ' hd hd' h.symm t]
  exact (hmem t i k).2.1

/-- **Along the flow the coefficients are polynomials in the time.** -/
theorem exists_polynomial (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hγc : ∀ t i k, HasCompactSupportIn (γ t i k) Set.univ)
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) (r : ℕ) :
    ∃ p : Polynomial (Observables E), ∀ t,
      valueAt t p = coeff r (rescaled (coefficients (hγ t) (hγc t))) := by
  choose N hN using exists_natDegree_interactionPath (E := E)
  let N₀ := (weightIndices (r + 2)).sup N
  let L : ℕ → Polynomial ℝ := Lagrange.basis (range (N₀ + 1)) fun r : ℕ => (r : ℝ)
  refine ⟨∑ k ∈ range (N₀ + 1), (L k).map (algebraMap ℝ (Observables E)) *
    Polynomial.C (coeff r (rescaled (coefficients (hγ k) (hγc k)))), fun t => ?_⟩
  have hval (k : ℕ) : valueAt t ((L k).map (algebraMap ℝ (Observables E)) *
      Polynomial.C (coeff r (rescaled (coefficients (hγ k) (hγc k))))) =
      (L k).eval t • coeff r (rescaled (coefficients (hγ k) (hγc k))) := by
    rw [map_mul, Algebra.smul_def, valueAt_map_algebraMap, valueAt_C]
  rw [map_sum, Finset.sum_congr rfl fun k _ => hval k]
  refine observables_ext fun m w hw => ?_
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∃ i, 2 * i + m = r + 2
  · obtain ⟨i, hi⟩ := h
    simp only [jet_coeff_rescaled _ hi, jet_coefficients]
    obtain ⟨Q, hQ, hQe⟩ := hN (i, m) P γ hP hγ hd w hw
    simp only [show ∀ t, γ t i m w = Q.eval t from hQe]
    exact (eval_eq_sum_basis (hQ.trans (Finset.le_sup (mem_weightIndices hi.le))) t).symm
  · have h0 := fun i hi => h ⟨i, hi⟩
    simp [jet_coeff_rescaled_of_ne _ h0]

/-- The Taylor coefficients of positive degree of the derivative in the time are those of the
velocity, and that of degree zero is zero. -/
theorem jet_valueAt_timeDerivative (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hγc : ∀ t i k, HasCompactSupportIn (γ t i k) Set.univ)
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) {r : ℕ} {p : Polynomial (Observables E)}
    (hp : ∀ t, valueAt t p = coeff r (rescaled (coefficients (hγ t) (hγc t)))) (t : ℝ) {m : ℕ}
    {w : Kernel E m} (hw : IsTestKernel w) :
    jet (valueAt t (timeDerivative p)) m w =
      if m = 0 then 0 else
        jet (coeff r (velocity hP (rescaled (coefficients (hγ t) (hγc t))))) m w := by
  let value : Observables E →ₗ[ℝ] ℝ :=
    { toFun := fun X => jet X m w
      map_add' := fun X Y => by simp
      map_smul' := fun c X => by simp }
  have h₁ : HasDerivAt (fun s => jet (valueAt s p) m w)
      (jet (valueAt t (timeDerivative p)) m w) t := hasDerivAt_valueAt value p t
  by_cases h : ∃ i, 2 * i + m = r + 2
  · obtain ⟨i, hi⟩ := h
    simp only [hp, jet_coeff_rescaled _ hi, jet_coefficients] at h₁
    split_ifs with hm
    · subst hm
      simp only [(hγ _).apply_zero, Pi.zero_apply] at h₁
      exact h₁.unique (hasDerivAt_const t 0)
    · rw [jet_velocity hP (hγ t) (hγc t) hi hw.1]
      exact h₁.unique (hd i m (Nat.pos_of_ne_zero hm) w hw t)
  · have h0 := fun i hi => h ⟨i, hi⟩
    simp only [hp, jet_coeff_rescaled_of_ne _ h0, Pi.zero_apply] at h₁
    rw [h₁.unique (hasDerivAt_const t 0), jet_velocity_of_ne hP (hγ t) (hγc t) h0, Pi.zero_apply,
      ite_self]

/-- Constant summands do not change the velocity. -/
theorem velocity_add_constants (hP : IsContractionKernel P) (f : (Observables E)⟦X⟧) (C : ℝ⟦X⟧) :
    velocity hP (f + PowerSeries.map (algebraMap ℝ (Observables E)) C) = velocity hP f := by
  have hD := isSecondOrder_contraction (E := E) hP
  ext r
  simp only [velocity, map_add, coeff_onCoeff, coeff_smul, coeff_failure, coeff_map,
    hD.map_algebraMap, hD.failure_add_algebraMap, add_zero]

/-- The velocity at a series without constant term has no constant term. -/
theorem coeff_zero_velocity (hP : IsContractionKernel P) {f : (Observables E)⟦X⟧}
    (hf : constantCoeff f = 0) : coeff 0 (velocity hP f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply] at hf
  rw [velocity, map_add, coeff_onCoeff, coeff_smul, coeff_failure, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hf, failure, mul_zero, map_zero, zero_mul, sub_zero, sub_zero, smul_zero,
    add_zero]

/-- **A path of the flow as a power series**: with constants added that start at zero it has
polynomials in the time as coefficients and moves with the velocity of the second order flow. -/
theorem exists_series_of_path (hP : IsContractionKernel P) (hγ : ∀ t, IsInteraction (γ t))
    (hγc : ∀ t i k, HasCompactSupportIn (γ t i k) Set.univ)
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) :
    ∃ (F : (Polynomial (Observables E))⟦X⟧) (C : ℝ → ℝ⟦X⟧), constantCoeff F = 0 ∧ C 0 = 0 ∧
      (∀ t, constantCoeff (C t) = 0) ∧
      (∀ t, seriesAt t F = rescaled (coefficients (hγ t) (hγc t)) +
        PowerSeries.map (algebraMap ℝ (Observables E)) (C t)) ∧
      ∀ t, seriesAt t (onCoeff timeDerivative F) = velocity hP (seriesAt t F) := by
  have hp (r : ℕ) : ∃ p : Polynomial (Observables E), (r = 0 → p = 0) ∧ ∀ t,
      valueAt t p = coeff r (rescaled (coefficients (hγ t) (hγc t))) := by
    rcases r with _ | r
    · exact ⟨0, fun _ => rfl, fun t => by simp [constantCoeff_rescaled]⟩
    · obtain ⟨p, hp⟩ := exists_polynomial hP hγ hγc hd (r + 1)
      exact ⟨p, fun h => absurd h r.succ_ne_zero, hp⟩
  choose p hp0 hp using hp
  have hseries (t : ℝ) :
      seriesAt t (PowerSeries.mk p) = rescaled (coefficients (hγ t) (hγc t)) := by
    ext r
    rw [coeff_seriesAt, coeff_mk, hp]
  have hQ (r : ℕ) : ∃ Q : Polynomial ℝ, (r = 0 → Q = 0) ∧ Q.eval 0 = 0 ∧ ∀ t,
      Q.derivative.eval t =
        valueAtZero (coeff r (velocity hP (rescaled (coefficients (hγ t) (hγc t))))) := by
    rcases r with _ | r
    · exact ⟨0, fun _ => rfl, by simp, fun t => by
        simp [coeff_zero_velocity hP (constantCoeff_rescaled (hγ t) (hγc t))]⟩
    · obtain ⟨q, hq⟩ := exists_valueAt_eq (contraction hP) (PowerSeries.mk p) (r + 1)
      obtain ⟨Q, hQ, -⟩ := exists_primitive (mapCoeff valueAtZero q)
      refine ⟨Q - Polynomial.C (Q.eval 0), fun h => absurd h r.succ_ne_zero, by simp, fun t => ?_⟩
      have h₁ := valueAt_mapCoeff valueAtZero q t
      rw [hq, hseries] at h₁
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, hQ, velocity, ← h₁]
      simp [valueAt]
  choose Q hQ0 hQe hQd using hQ
  have hFt (t : ℝ) : seriesAt t (PowerSeries.mk fun r =>
      p r + (Q r).map (algebraMap ℝ (Observables E))) = rescaled (coefficients (hγ t) (hγc t)) +
        PowerSeries.map (algebraMap ℝ (Observables E)) (PowerSeries.mk fun r => (Q r).eval t) := by
    ext r
    rw [coeff_seriesAt, coeff_mk, map_add, hp, valueAt_map_algebraMap, map_add, coeff_map, coeff_mk]
  refine ⟨PowerSeries.mk fun r => p r + (Q r).map (algebraMap ℝ (Observables E)),
    fun t => PowerSeries.mk fun r => (Q r).eval t, ?_, ?_, fun t => ?_, hFt, fun t => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hp0 0 rfl, hQ0 0 rfl, Polynomial.map_zero,
      add_zero]
  · ext r
    rw [coeff_mk, hQe, map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hQ0 0 rfl, Polynomial.eval_zero]
  · rw [hFt, velocity_add_constants]
    ext r
    rw [coeff_seriesAt, coeff_onCoeff, coeff_mk, map_add, map_add]
    have hder : valueAt t (timeDerivative ((Q r).map (algebraMap ℝ (Observables E)))) =
        algebraMap ℝ (Observables E) ((Q r).derivative.eval t) := by
      rw [← valueAt_map_algebraMap, ← Polynomial.derivative_map]
      rfl
    rw [hder, hQd]
    refine observables_ext fun m w hw => ?_
    rw [map_add, Pi.add_apply, Pi.add_apply, jet_valueAt_timeDerivative hP hγ hγc hd (hp r) t hw,
      jet_algebraMap]
    rcases m with _ | m
    · rw [if_pos rfl, zero_add, jet_zero_apply]
    · rw [if_neg m.succ_ne_zero]
      exact (congrArg (_ + ·) (mul_zero _)).trans (add_zero _)

/-- **The flow is `ħ log (exp (ħ ∂_P) exp (A / ħ))` modulo constants**, for interactions with
compact supports: with `ħ = z²` and the fields multiplied by `z`, the exponential of `∂_P` takes the
exponential of `A / ħ` to that of `B / ħ` plus constants; in each power of `z` the exponential of
`∂_P` has finitely many terms. -/
theorem exists_constants_of_isRGFlow (hP : IsContractionKernel P) {A B : Series E}
    (hA : IsInteraction A) (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ)
    (hB : IsInteraction B) (hBc : ∀ i k, HasCompactSupportIn (B i k) Set.univ)
    (h : IsRGFlow P A B) :
    ∃ C : ℝ⟦X⟧, constantCoeff C = 0 ∧ ∀ r, ∀ᶠ N in atTop,
      ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
        (coeff r (expSeries (rescaled (coefficients hA hAc)))) =
      coeff r (expSeries (rescaled (coefficients hB hBc) +
        PowerSeries.map (algebraMap ℝ (Observables E)) C)) := by
  obtain ⟨γ, rfl, rfl, hγ, hd⟩ := h
  obtain ⟨F, C, hF, h0, hC, hFt, hv⟩ :=
    exists_series_of_path hP hγ (hasCompactSupportIn_of_path hP hγ hd hAc) hd
  refine ⟨C 1, hC 1, fun r => ?_⟩
  have := eventually_sum_coeff_expSeries_eq (isSecondOrder_contraction hP) hF hv r
  rwa [hFt, hFt, h0, map_zero, add_zero] at this

end Checks.ExponentialFlow
