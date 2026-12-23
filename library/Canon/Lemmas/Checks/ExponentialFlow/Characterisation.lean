/-
The renormalisation group flow is given by exponentials.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Flow

/-!
# The formula for the renormalisation group flow

The flow with a propagator `P` takes an interaction `A` with compact supports to the interaction `B`
exactly if `B = ħ log (exp (ħ ∂_P) exp (A / ħ))` modulo constants.  On a compact manifold all
interactions have compact supports.

## Main results

* `Checks.ExponentialFlow.isRGFlow_iff_expSeries`: the two descriptions of the flow agree.
-/

open BVTheory Finset PowerSeries Filter
open scoped Manifold ContDiff Nat

noncomputable section

universe u

namespace Checks.ExponentialFlow

/-- Power series without constant term are determined by their exponentials. -/
theorem expSeries_injOn {R : Type*} [CommRing R] [Algebra ℝ R] :
    Set.InjOn (expSeries (R := R)) {f | constantCoeff f = 0} := by
  intro f hf g hg h
  have hX : ∀ f : R⟦X⟧, constantCoeff f = 0 → X ∣ f := fun f => X_dvd_iff.mpr
  have key : ∀ r, X ^ r ∣ f - g := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      refine X_pow_dvd_iff.mpr fun s hs => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · exact X_pow_dvd_iff.mp ih s hs
      have hpow : ∀ n, n ≠ 1 → coeff s (f ^ n - g ^ n) = 0 := fun n hn => by
        rcases n with _ | _ | n
        · simp
        · exact absurd rfl hn
        · rw [← Commute.geom_sum₂_mul (Commute.all f g), mul_comm]
          refine (X_pow_dvd_iff (n := s + 1)).mp ?_ s s.lt_succ_self
          rw [pow_succ]
          refine mul_dvd_mul ih (Finset.dvd_sum fun i hi => ?_)
          rcases i with _ | i
          · exact Dvd.dvd.mul_left (dvd_pow (hX g hg) (by omega)) _
          · exact Dvd.dvd.mul_right (dvd_pow (hX f hf) (by omega)) _
      have h' := congrArg (coeff s) h
      rw [coeff_expSeries hf (N := s + 2) (by omega), coeff_expSeries hg (N := s + 2) (by omega),
        ← sub_eq_zero, ← map_sub, expSum, expSum, ← Finset.sum_sub_distrib, map_sum,
        Finset.sum_eq_single 1 (fun n _ hn => by rw [← smul_sub, coeff_smul, hpow n hn, smul_zero])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h)] at h'
      simpa using h'
  ext r
  have := X_pow_dvd_iff.mp (key (r + 1)) r r.lt_succ_self
  rwa [map_sub, sub_eq_zero] at this

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P : Kernel E 2}

/-- **The renormalisation group flow is `ħ log (exp (ħ ∂_P) exp (A / ħ))` modulo constants**, for
interactions with compact supports: with `ħ = z²` and the fields multiplied by `z`, the flow takes
the interaction `A` to the interaction `B` exactly if the exponential of `∂_P` takes the exponential
of `A / ħ` to that of `B / ħ` plus constants. -/
theorem isRGFlow_iff_expSeries (hP : IsContractionKernel P) {A B : Series E} (hA : IsInteraction A)
    (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ) (hB : IsInteraction B)
    (hBc : ∀ i k, HasCompactSupportIn (B i k) Set.univ) :
    IsRGFlow P A B ↔ ∃ C : ℝ⟦X⟧, constantCoeff C = 0 ∧ ∀ r, ∀ᶠ N in atTop,
      ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
        (coeff r (expSeries (rescaled (coefficients hA hAc)))) =
      coeff r (expSeries (rescaled (coefficients hB hBc) +
        PowerSeries.map (algebraMap ℝ (Observables E)) C)) := by
  refine ⟨exists_constants_of_isRGFlow hP hA hAc hB hBc, fun ⟨C, hC, h⟩ => ?_⟩
  obtain ⟨B', hB', hIc⟩ := exists_isRGFlow hP hA hAc
  have hI : IsInteraction B' := by
    obtain ⟨γ, -, rfl, hγ, -⟩ := hB'
    exact hγ 1
  obtain ⟨C', hC', h'⟩ := exists_constants_of_isRGFlow hP hA hAc hI hIc hB'
  have h0 : ∀ {D : Series E} (hD : IsInteraction D)
      (hDc : ∀ i k, HasCompactSupportIn (D i k) Set.univ) {c : ℝ⟦X⟧}, constantCoeff c = 0 →
      constantCoeff (rescaled (coefficients hD hDc) +
        PowerSeries.map (algebraMap ℝ (Observables E)) c) = 0 := fun hD hDc c hc => by
    rw [map_add, constantCoeff_rescaled, zero_add, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hc, map_zero]
  have e := expSeries_injOn (h0 hB hBc hC) (h0 hI hIc hC') <| PowerSeries.ext fun r =>
    let ⟨_, hN⟩ := ((h r).and (h' r)).exists
    hN.1.symm.trans hN.2
  suffices B' = B by rwa [← this]
  funext i m
  rcases m with _ | m
  · rw [hI.apply_zero, hB.apply_zero]
  by_cases hr : ∃ r, 2 * i + (m + 1) = r + 2
  · obtain ⟨r, hr⟩ := hr
    have hm : ∀ c : ℝ, jet (algebraMap ℝ (Observables E) c) (m + 1) = 0 := fun c =>
      funext fun w => (jet_algebraMap c _ w).trans (mul_zero c)
    have := congrArg (fun f => jet (coeff r f) (m + 1)) e
    simp only [map_add, Pi.add_apply, coeff_map, hm, add_zero, jet_coeff_rescaled _ hr,
      jet_coefficients] at this
    exact this.symm
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ m = 0 := by
      by_contra h
      exact hr ⟨2 * i + m - 1, by omega⟩
    rw [hI.apply_of_lt 1 (by norm_num), hB.apply_of_lt 1 (by norm_num)]

end Checks.ExponentialFlow
