import Canon.Lemmas.EichlerIntegral.QuantumModular

/-!
# Radial values of Eichler integrals of periodic functions on `ℤ`

An odd periodic function of even period gives an Eichler integral of weight `1/2`, an even one
that changes sign under multiplication by a square root of `1` one of weight `3/2`; in both cases
the radial values exist and are quantum modular.

## Main results

* `EichlerIntegral.exists_tendsto_eichler_odd`
* `EichlerIntegral.exists_quantum_modular_odd`
-/

noncomputable section

open Complex Filter Topology
open scoped MatrixGroups

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {χ : ℤ → ℂ}

/-- A function on `ℤ` read on the representatives of `ℤ/M`. -/
def periodicLift (M : ℕ) (χ : ℤ → ℂ) (r : ZMod M) : ℂ := χ r.val

/-- The function on residues has the values of the periodic function. -/
theorem periodicLift_intCast (hper : Function.Periodic χ M) (n : ℤ) :
    periodicLift M χ (n : ZMod M) = χ n := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n = ((n : ZMod M).val : ℤ) + k * M := by
    refine ⟨n / M, ?_⟩
    rw [ZMod.val_intCast, mul_comm, Int.emod_add_mul_ediv]
  conv_rhs => rw [hk]
  exact ((hper.int_mul k) _).symm

/-- An odd periodic function lies in the space of weight one half. -/
theorem periodicLift_mem_of_odd (hper : Function.Periodic χ M) (hodd : ∀ n, χ (-n) = -χ n) :
    periodicLift M χ ∈ space M 0 (-1) := by
  have key : ∀ r : ZMod M, periodicLift M χ (-r) = -periodicLift M χ r := fun r => by
    have h := periodicLift_intCast hper (-(r.val : ℤ))
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, hodd] at h
    exact h
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [key]
    ring
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul, key]

/-- The series of the function on residues is that of the periodic function. -/
theorem series_periodicLift (j : ℕ) (hper : Function.Periodic χ M) (τ : ℂ) :
    series j (periodicLift M χ) τ =
      ∑' n : ℕ, (n : ℂ) ^ j * χ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * τ / M) := by
  refine tsum_congr fun n => ?_
  have h := periodicLift_intCast hper (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]

/-- The radial values of the weight `1/2` Eichler integral exist, along every path in a cone. -/
theorem exists_tendsto_eichler_odd (hM : Even M) (hper : Function.Periodic χ M)
    (hodd : ∀ n, χ (-n) = -χ n) (x : ℚ) :
    ∃ v : ℂ, Tendsto (fun t : ℝ => ∑' n : ℕ,
      χ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / M)) (𝓝[>] 0) (𝓝 v) := by
  refine ⟨radialValue 0 (periodicLift M χ) x, ?_⟩
  have h := tendsto_series_radialValue (j := 0) (u := -1) (x := x) zero_le_one hM
    ⟨0, by norm_num⟩ (periodicLift_mem_of_odd hper hodd)
    (l := 𝓝[>] (0 : ℝ)) (τ := fun t : ℝ => (x : ℂ) + t * I)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le,
        add_im, ← ofReal_ratCast, ofReal_im, zero_add]
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      exact ⟨ht, by linarith⟩)
  simpa [series_periodicLift 0 hper] using h

/-- **Quantum modularity of weight `1/2`.**  If `χ` is not zero, the multipliers form a
multiplier system. -/
theorem exists_quantum_modular_odd (hM : Even M) (hper : Function.Periodic χ M)
    (hodd : ∀ n, χ (-n) = -χ n) {f : ℚ → ℂ}
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ,
      χ n * cexp (Real.pi * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / M)) (𝓝[>] 0) (𝓝 (f x))) :
    ∃ ε : SL(2, ℤ) → ℂ, (∀ γ, IsOfFinOrder (ε γ)) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma (2 * M), ∃ h : ℝ → ℂ,
        AnalyticOnNhd ℝ h {y | moebDen γ y ≠ 0} ∧ ∀ x : ℚ, moebDen γ x ≠ 0 →
          f x - ε γ * halfWeight γ (x : ℂ) * f (moeb γ x) = h x) ∧
      ((∃ n, χ n ≠ 0) → ∀ A ∈ CongruenceSubgroup.Gamma (2 * M),
        ∀ B ∈ CongruenceSubgroup.Gamma (2 * M), ∀ x : ℝ, moebDen B x ≠ 0 →
          moebDen (A * B) x ≠ 0 → ε (A * B) * halfWeight (A * B) (x : ℂ) =
            ε A * ε B * halfWeight A ((moeb B x : ℝ) : ℂ) * halfWeight B (x : ℂ)) := by
  obtain ⟨ε, hε, h, hlaw⟩ := exists_quantum_modular (j := 0) (u := -1) zero_le_one hM ⟨0, by norm_num⟩
    (periodicLift_mem_of_odd hper hodd) (f := f) fun x => by
      simpa [series_periodicLift 0 hper] using hf x
  refine ⟨ε, hε, fun γ hγ => by simpa using h γ hγ, fun ⟨n, hn⟩ A hA B hB x hxB hxAB => ?_⟩
  have h0 : periodicLift M χ ≠ 0 := fun h0 => hn (by
    rw [← periodicLift_intCast hper n, h0, Pi.zero_apply])
  simpa using hlaw h0 A hA B hB x hxB hxAB

end EichlerIntegral
