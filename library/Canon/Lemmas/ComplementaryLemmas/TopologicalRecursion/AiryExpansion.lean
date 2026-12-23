/-
The first corrections of the wave function and of the kernel on the Airy curve.
-/
import Canon.Lemmas.ComplementaryLemmas.TopologicalRecursion.PathIntegral

/-!
# First corrections on the Airy curve

On the Airy curve `x = z²`, `y = z` the correlators of lowest order are
`W_3^(0) = dz₀ dz₁ dz₂ / (2 z₀² z₁² z₂²)` and `W_1^(1) = dz / (16 z⁴)`.  Their integrals
`(1/3!) ∫∫∫ W_3^(0) + ∫ W_1^(1)` are the coefficient of `1/N` in the exponent of the kernel and of
the wave function.  With the plus sign, these are the first corrections of the Airy kernel and of
the Airy function: `-5 / (48 z³)` for the path from the pole `z = ∞`.

## Main results

* `ComplementaryLemmas.Airy.integral_add_integral`: the coefficient for a path `a ⇝ b` on the curve.
* `ComplementaryLemmas.Airy.integral_add_integral_pole`: the coefficient `-5 w³ / 48` for a path from the
  pole, in the coordinate `w = 1 / z`.
* `ComplementaryLemmas.Airy.tendsto_airyEquation`, `ComplementaryLemmas.Airy.airyEquation_iff`: the Airy equation
  fixes the first correction to `-5/48`.
* `ComplementaryLemmas.Airy.kernelCorrection_eq`: the first correction of the Airy kernel.
-/

noncomputable section

namespace ComplementaryLemmas.Airy

open Filter TopologicalRecursion PathIntegral Set
open scoped Topology

variable {U : Set ℂ} {a b : U}

/-- The coefficient of `1/N` on the Airy curve in the coordinate `z`, for a path that avoids the
branch point: `(1/3!) ∫∫∫ W_3^(0) + ∫ W_1^(1) = (1/a - 1/b)³/12 + (1/a³ - 1/b³)/48`. -/
theorem integral_add_integral {W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ}
    (h3 : ∀ z : Fin 3 → ℂ, (∀ i, z i ≠ 0) → W 0 3 z = 1 / (2 * ∏ i, z i ^ 2))
    (h1 : ∀ z : Fin 1 → ℂ, z 0 ≠ 0 → W 1 1 z = 1 / (16 * z 0 ^ 4))
    (γ : Path a b) (hγ : IsPrimitivePath γ) (h0 : ∀ t, (γ t : ℂ) ≠ 0) :
    (Nat.factorial 3 : ℂ)⁻¹ * iteratedPathIntegral γ 3 (W 0 3) +
        iteratedPathIntegral γ 1 (W 1 1) =
      ((a : ℂ)⁻¹ - (b : ℂ)⁻¹) ^ 3 / 12 + (((a : ℂ)⁻¹) ^ 3 - ((b : ℂ)⁻¹) ^ 3) / 48 := by
  have hcont : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ n)⁻¹) (range fun t => (γ t : ℂ)) :=
    fun n => (continuous_pow n).continuousOn.inv₀ <| by
      rintro _ ⟨t, rfl⟩
      exact pow_ne_zero n (h0 t)
  have e2 : pathIntegral γ (fun z => (z ^ 2)⁻¹) = (a : ℂ)⁻¹ - (b : ℂ)⁻¹ := by
    rw [(hγ _ (fun z => -z⁻¹) (hcont 2) fun t => ?_).2]
    · ring
    · exact (hasDerivAt_inv (h0 t)).neg.congr_deriv (neg_neg _)
  have e4 : pathIntegral γ (fun z => (z ^ 4)⁻¹) = (((a : ℂ)⁻¹) ^ 3 - ((b : ℂ)⁻¹) ^ 3) / 3 := by
    rw [(hγ _ (fun z => -(z⁻¹ ^ 3 / 3)) (hcont 4) fun t => ?_).2]
    · ring
    · refine (((hasDerivAt_inv (h0 t)).pow 3).div_const 3).neg.congr_deriv ?_
      push_cast
      ring
  rw [iteratedPathIntegral_congr γ 3 (w := fun z => 1 / 2 * ∏ i, (z i ^ 2)⁻¹) fun s => by
      rw [h3 _ fun i => h0 (s i), Finset.prod_inv_distrib]
      ring,
    iteratedPathIntegral_prod γ (fun z => (z ^ 2)⁻¹), e2,
    iteratedPathIntegral_congr γ 1 (w := fun z => 1 / 16 * ∏ i, (z i ^ 4)⁻¹) fun s => by
      rw [h1 _ (h0 (s 0)), Fin.prod_univ_one]
      ring,
    iteratedPathIntegral_prod γ (fun z => (z ^ 4)⁻¹), e4]
  norm_num [Nat.factorial]
  ring

/-- The coefficient of `1/N` on the Airy curve for a path from the pole, in the coordinate
`w = 1 / z`, where `W_3^(0) = -dw₀ dw₁ dw₂ / 2` and `W_1^(1) = -w² dw / 16`: it is `-5 w³ / 48`,
which is `-5 / (48 z³)`. -/
theorem integral_add_integral_pole {W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ}
    (h3 : ∀ w : Fin 3 → ℂ, W 0 3 w = -(1 / 2)) (h1 : ∀ w : Fin 1 → ℂ, W 1 1 w = -(w 0 ^ 2 / 16))
    (γ : Path a b) (hγ : IsPrimitivePath γ) (ha : (a : ℂ) = 0) :
    (Nat.factorial 3 : ℂ)⁻¹ * iteratedPathIntegral γ 3 (W 0 3) +
        iteratedPathIntegral γ 1 (W 1 1) = -(5 / 48) * (b : ℂ) ^ 3 := by
  have e0 : pathIntegral γ (fun _ => 1) = b := by
    rw [(hγ _ (fun z => z) continuousOn_const fun t => hasDerivAt_id _).2, ha, sub_zero]
  have e2 : pathIntegral γ (fun z => z ^ 2) = (b : ℂ) ^ 3 / 3 := by
    rw [(hγ _ (fun z => z ^ 3 / 3) (continuous_pow 2).continuousOn fun t => ?_).2, ha]
    · ring
    · exact ((hasDerivAt_pow 3 _).div_const 3).congr_deriv (by norm_num)
  rw [iteratedPathIntegral_congr γ 3 (w := fun z => -(1 / 2) * ∏ i, (fun _ => 1) (z i))
      fun s => by simp [h3],
    iteratedPathIntegral_prod γ (fun _ => 1), e0,
    iteratedPathIntegral_congr γ 1 (w := fun z => -(1 / 16) * ∏ i, z i ^ 2) fun s => by
      rw [h1, Fin.prod_univ_one]
      ring,
    iteratedPathIntegral_prod γ (fun z => z ^ 2), e2]
  norm_num [Nat.factorial]
  ring

/-- The derivative in `x = z²` of the exponent `-(2/3) N z³ - (1/2) log z + k / (N z³)`. -/
def exponentDeriv (k N z : ℂ) : ℂ :=
  -(N * z) - 1 / (4 * z ^ 2) - 3 * k / (2 * N * z ^ 5)

/-- `exponentDeriv` is the derivative in `x = z²`, that is `1 / (2z)` times the derivative in `z`,
of the exponent `-(2/3) N z³ - (1/2) log z + k / (N z³)`; the logarithm enters by a primitive `L`
of `1 / z`. -/
theorem hasDerivAt_exponent (k N : ℂ) {z : ℂ} (hz : z ≠ 0) {L : ℂ → ℂ}
    (hL : HasDerivAt L z⁻¹ z) :
    HasDerivAt (fun t => -(2 / 3) * N * t ^ 3 - L t / 2 + k / N * t⁻¹ ^ 3)
      (exponentDeriv k N z * (2 * z)) z := by
  refine ((((hasDerivAt_pow 3 z).const_mul (-(2 / 3) * N)).sub (hL.div_const 2)).add
    (((hasDerivAt_inv hz).pow 3).const_mul (k / N))).congr_deriv ?_
  rw [exponentDeriv, show (3 - 1 : ℕ) = 2 from rfl]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [div_zero, mul_zero, zero_mul, neg_zero]
    field_simp
    ring
  · push_cast
    field_simp
    ring

/-- The function `ψ = e^(-(2/3) N z³) z^(-1/2) (1 + k / (N z³) + ⋯)` in the Airy equation
`ψ'' = N² x ψ`, `x = z²`: for `u = ψ' / ψ` the equation is `u² + u' = N² x`, and to the given order
the difference of the two sides tends to `(3 k + 5/16) / z⁴` for `N → ∞`. -/
theorem tendsto_airyEquation (k : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun N : ℝ => exponentDeriv k N z ^ 2 + deriv (exponentDeriv k N) z / (2 * z) -
      (N : ℂ) ^ 2 * z ^ 2) atTop (𝓝 ((3 * k + 5 / 16) / z ^ 4)) := by
  have hinv : Tendsto (fun N : ℝ => ((N : ℂ))⁻¹) atTop (𝓝 0) := by
    refine ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).congr fun N => ?_
    exact Complex.ofReal_inv N
  have hlim : Tendsto (fun N : ℝ => (3 * k + 5 / 16) / z ^ 4 +
      (N : ℂ)⁻¹ * (9 / 2 * k / z ^ 7) + (N : ℂ)⁻¹ ^ 2 * (9 / 4 * k ^ 2 / z ^ 10)) atTop
      (𝓝 ((3 * k + 5 / 16) / z ^ 4 + 0 * (9 / 2 * k / z ^ 7) +
        0 ^ 2 * (9 / 4 * k ^ 2 / z ^ 10))) :=
    (tendsto_const_nhds.add (hinv.mul_const _)).add ((hinv.pow 2).mul_const _)
  rw [zero_mul, zero_pow two_ne_zero, zero_mul, add_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : HasDerivAt (exponentDeriv k N)
      (-N + 1 / (2 * z ^ 3) + 15 * k / (2 * N * z ^ 6)) z := by
    have h1 := (hasDerivAt_id' z).const_mul (N : ℂ) |>.neg
    have h2 := ((hasDerivAt_inv hz).pow 2).const_mul (1 / 4 : ℂ)
    have h3 := ((hasDerivAt_inv hz).pow 5).const_mul (3 * k / (2 * N))
    have h4 := ((h1.sub h2).sub h3)
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · rw [show (2 - 1 : ℕ) = 1 from rfl, show (5 - 1 : ℕ) = 4 from rfl]
      push_cast
      field_simp
      ring
    · simp only [exponentDeriv, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply]
      ring
  rw [hd.deriv, exponentDeriv]
  field_simp
  ring

/-- The Airy equation holds to first order exactly when the first correction is `-5/48`. -/
theorem airyEquation_iff (k : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun N : ℝ => exponentDeriv k N z ^ 2 + deriv (exponentDeriv k N) z / (2 * z) -
      (N : ℂ) ^ 2 * z ^ 2) atTop (𝓝 0) ↔ k = -(5 / 48) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := tendsto_nhds_unique h (tendsto_airyEquation k hz)
    rw [eq_comm, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hz)] at this
    linear_combination this / 3
  · have := tendsto_airyEquation k hz
    rw [h] at this ⊢
    convert this using 2
    norm_num

/-- The first correction of the Airy kernel `(ψ(x) φ'(x') - ψ'(x) φ(x')) / (x - x')`, `x = z²`,
`x' = w²`, for the decaying solution `ψ` and the growing solution `φ` of the Airy equation, whose
first corrections are `-5/48` and `5/48`, those of their derivatives being `7/48` and `-7/48`: it is
the coefficient of `integral_add_integral` for a path `w ⇝ z`. -/
theorem kernelCorrection_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z + w ≠ 0) :
    (w * (-(5 / 48) / z ^ 3 - 7 / 48 / w ^ 3) + z * (7 / 48 / z ^ 3 + 5 / 48 / w ^ 3)) / (z + w) =
      (w⁻¹ - z⁻¹) ^ 3 / 12 + (w⁻¹ ^ 3 - z⁻¹ ^ 3) / 48 := by
  field_simp
  ring

end ComplementaryLemmas.Airy
