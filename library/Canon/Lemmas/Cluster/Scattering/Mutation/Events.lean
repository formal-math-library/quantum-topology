/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Agree

/-!
# Single crossings under a shear

Two crossings of corresponding normals whose series agree below a layer agree there, and in the
layer they differ by the linear term. The same holds for a crossing without partner whose series is
trivial below the layer, compared with the identity.

## Main statements

* `Cluster.coeff_ratPower_sub`;
* `Cluster.coeff_wallAutomorphism_sub_shearExtend`;
* `Cluster.coeff_wallAutomorphism_sub_one`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

/-- Powers of series that agree below a degree differ there linearly. -/
theorem coeff_ratPower_sub {K : Type*} [Field K] [CharZero K] {f g : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (r : ℚ) {j : ℕ}
    (hj : 0 < j) (h : ∀ i < j, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    PowerSeries.coeff j (ratPower f r) - PowerSeries.coeff j (ratPower g r) =
      (r : K) * (PowerSeries.coeff j f - PowerSeries.coeff j g) := by
  have hsum : ∀ u : PowerSeries K, PowerSeries.constantCoeff u = 1 →
      PowerSeries.coeff j (ratPower u r) = ∑ e ∈ Finset.range (j + 1),
        (Ring.choose r e : ℚ) • PowerSeries.coeff j ((u - 1) ^ e) := by
    intro u hu
    rw [ratPower, PowerSeries.coeff_subst' (hasSubst_sub_one hu),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) fun e he => ?_]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [Rat.smul_def]
    · rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      by_contra hc
      refine he ?_
      have hX : PowerSeries.X ∣ u - 1 := PowerSeries.X_dvd_iff.2 (by rw [map_sub, hu]; simp)
      have := PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hX e) j (by omega)
      simp [this]
  rw [hsum f hf, hsum g hg, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · simp [Rat.smul_def, mul_sub]
  · intro e _ he
    rcases e with - | - | e
    · simp
    · exact absurd rfl he
    rw [← smul_sub, ← map_sub]
    have hX : ∀ u : PowerSeries K, PowerSeries.constantCoeff u = 1 → PowerSeries.X ∣ u - 1 :=
      fun u hu => PowerSeries.X_dvd_iff.2 (by rw [map_sub, hu]; simp)
    have hfg : PowerSeries.X ^ j ∣ f - g := PowerSeries.X_pow_dvd_iff.2 fun i hi => by
      rw [map_sub, h i hi, sub_self]
    have hgeom : PowerSeries.X ∣
        ∑ i ∈ Finset.range (e + 2), (f - 1) ^ i * (g - 1) ^ (e + 2 - 1 - i) :=
      Finset.dvd_sum fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact dvd_mul_of_dvd_right (dvd_pow (hX g hg) (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_pow (hX f hf) hi0.ne') _
    have hdvd : PowerSeries.X ^ (j + 1) ∣ (f - 1) ^ (e + 2) - (g - 1) ^ (e + 2) := by
      rw [← geom_sum₂_mul, sub_sub_sub_cancel_right, pow_succ']
      exact mul_dvd_mul hgeom hfg
    rw [PowerSeries.X_pow_dvd_iff.1 hdvd j (Nat.lt_succ_self j), smul_zero]
  · intro h1
    simp at h1
    omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {K : Type*} [Field K]
  [CharZero K] {k : ex} {c : ι → ℕ}

/-- The coefficient of a crossing at the parameter `1` at a multiple of its normal. -/
theorem coeff_wallAutomorphism_one_nsmul {n : ex →₀ ℕ} (hn : n ≠ 0) {f : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 1) {σ : SignType} (hσ : σ ≠ 0) (m : ι → ℤ) (i : ℕ) :
    MvPowerSeries.coeff (i • n) (wallAutomorphism (1 : Kˣ) n f σ m) =
      PowerSeries.coeff i (ratPower f ((-(σ : ℤ) * wallHeight n m : ℤ) : ℚ)) := by
  rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul _ hn,
    crossingSeries_one_eq_ratPower hf _ hσ, one_zpow, Units.val_one, one_mul]

/-- The height of a reflected degree at a sheared exponent. -/
theorem wallHeight_shearDegree (hck : c k = 0) {n : ex →₀ ℕ} (h : n k ≤ shearBound c n)
    (m : ι → ℤ) :
    wallHeight (shearDegree k c 0 n) (shearPoint (k : ι) c m) = wallHeight n m := by
  have hr := intPairing_shearCovector (k : ι) c (wallNormal n) fun i => (m i : ℝ)
  rw [shearPoint_intCast, intPairing_intCast, intPairing_intCast, ← wallNormal_shearDegree hck h,
    dotProduct_comm, dotProduct_comm (wallNormal n)] at hr
  exact Int.cast_injective hr

/-- Corresponding crossings with series that agree below the layer `D`: their discrepancy is zero
below it, and in it the linear term at a multiple of the normal. -/
theorem coeff_wallAutomorphism_sub_shearExtend (hck : c k = 0) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (hQ : n k ≤ shearBound c n) (hoff : 0 < offDegree k n) {f g : PowerSeries K}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    {σ : SignType} (hσ : σ ≠ 0) {D : ℕ}
    (hlow : ∀ i, 0 < i → offDegree k (i • n) < D →
      PowerSeries.coeff i f = PowerSeries.coeff i g)
    (m : ι → ℤ) :
    (∀ j, 0 < j → offDegree k (j • n) ≤ D →
      MvPowerSeries.coeff (j • n) (wallAutomorphism (1 : Kˣ) n f σ m) -
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (wallAutomorphism (1 : Kˣ)
            (shearDegree k c 0 n) g σ (shearPoint (k : ι) c m))) (j • n) =
        -(((σ : ℤ) * wallHeight n m : ℤ) : K) * (PowerSeries.coeff j f - PowerSeries.coeff j g)) ∧
    ∀ ν : ex →₀ ℕ, (∀ j, 0 < j → ν ≠ j • n) →
      MvPowerSeries.coeff ν (wallAutomorphism (1 : Kˣ) n f σ m) =
        shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (wallAutomorphism (1 : Kˣ)
          (shearDegree k c 0 n) g σ (shearPoint (k : ι) c m))) ν := by
  have hn' : shearDegree k c 0 n ≠ 0 := fun e => hn (by
    have := congrArg (shearDegree k c 0) e
    rwa [shearDegree_shearDegree hck (by simpa using hQ), shearDegree_zero] at this)
  refine ⟨fun j hj hD => ?_, fun ν hν => ?_⟩
  · rw [shearExtend, if_pos (by
      simp only [Finsupp.smul_apply, smul_eq_mul, shearBound_nsmul, add_zero]
      exact Nat.mul_le_mul_left _ hQ), shearDegree_nsmul,
      coeff_wallAutomorphism_one_nsmul hn hf hσ, coeff_wallAutomorphism_one_nsmul hn' hg hσ,
      wallHeight_shearDegree hck hQ, coeff_ratPower_sub hf hg _ hj fun i hi => ?_]
    · rw [Rat.cast_intCast]
      simp only [Int.cast_mul, Int.cast_neg, neg_mul]
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [hf, hg]
      · refine hlow i hi0 ?_
        rw [offDegree_nsmul] at hD ⊢
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hoff) hD
  · rcases eq_or_ne ν 0 with rfl | hν0
    · rw [shearExtend_zero, coeff_wallAutomorphism_zero _ hn hf,
        coeff_wallAutomorphism_zero _ hn' hg]
    rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero _ _ _ _ fun i e =>
      (Nat.eq_zero_or_pos i).elim (fun h => hν0 (by rw [e, h, zero_smul])) fun h => hν i h e,
      shearExtend]
    split_ifs with hle
    · rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero _ _ _ _ fun i e => ?_]
      have := congrArg (shearDegree k c 0) e
      rw [shearDegree_shearDegree hck hle, shearDegree_nsmul,
        shearDegree_shearDegree hck (by simpa using hQ)] at this
      exact (Nat.eq_zero_or_pos i).elim (fun h => hν0 (by rw [this, h, zero_smul])) fun h =>
        hν i h this
    · rfl

/-- A crossing with a series trivial below the layer `D`, compared with the identity. -/
theorem coeff_wallAutomorphism_sub_one {n : ex →₀ ℕ} (hn : n ≠ 0) (hoff : 0 < offDegree k n)
    {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 1) {σ : SignType} (hσ : σ ≠ 0) {D : ℕ}
    (hlow : ∀ i, 0 < i → offDegree k (i • n) < D → PowerSeries.coeff i f = 0) (m : ι → ℤ) :
    (∀ j, 0 < j → offDegree k (j • n) ≤ D →
      MvPowerSeries.coeff (j • n) (wallAutomorphism (1 : Kˣ) n f σ m) =
        -(((σ : ℤ) * wallHeight n m : ℤ) : K) * PowerSeries.coeff j f) ∧
    ∀ ν : ex →₀ ℕ, (∀ j, 0 < j → ν ≠ j • n) →
      MvPowerSeries.coeff ν (wallAutomorphism (1 : Kˣ) n f σ m) =
        MvPowerSeries.coeff ν (1 : MvPowerSeries ex K) := by
  classical
  refine ⟨fun j hj hD => ?_, fun ν hν => ?_⟩
  · have h := coeff_ratPower_sub hf (map_one (PowerSeries.constantCoeff (R := K)))
      ((-(σ : ℤ) * wallHeight n m : ℤ) : ℚ) hj fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp [hf]
        · rw [PowerSeries.coeff_one, if_neg hi0.ne', hlow i hi0]
          rw [offDegree_nsmul] at hD ⊢
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hoff) hD
    rw [one_ratPower, PowerSeries.coeff_one, if_neg hj.ne', sub_zero, sub_zero] at h
    rw [coeff_wallAutomorphism_one_nsmul hn hf hσ, h, Rat.cast_intCast]
    simp only [Int.cast_mul, Int.cast_neg, neg_mul]
  · rcases eq_or_ne ν 0 with rfl | hν0
    · rw [coeff_wallAutomorphism_zero _ hn hf, MvPowerSeries.coeff_one, if_pos rfl]
    rw [MvPowerSeries.coeff_one, if_neg hν0, wallAutomorphism,
      coeff_monomialAutomorphism_eq_zero _ _ _ _ fun i e =>
        (Nat.eq_zero_or_pos i).elim (fun h => hν0 (by rw [e, h, zero_smul])) fun h => hν i h e]

end Cluster
