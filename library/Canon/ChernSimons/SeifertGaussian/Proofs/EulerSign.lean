/-
The sl(2) reduction of the LMO invariant fails with the other sign of the Euler number.
-/
import Canon.ChernSimons.SeifertGaussian.Proofs

/-!
# The sign of the Euler number

The surgery formula of the page is for the unknot framed `-b` and `e₀ = b + ∑ qᵢ/pᵢ`.  With the
framing `b` and `e₀ = b - ∑ qᵢ/pᵢ` the last two factors would be those of `-e₀`.  These agree up to
the square of `ℏ`, but not in the next degree.

## Main result

* `ChernSimons.slWeightSeries_two_seifert_framing_refuted`: the other reading is false.
-/

open scoped Manifold
open PowerSeries Finset

noncomputable section

namespace ChernSimons

/-- The inverse of a rational series with constant term one, in low degrees. -/
theorem coeff_inv_of_constantCoeff_eq_one {φ : PowerSeries ℚ} (h : constantCoeff φ = 1) :
    coeff 0 φ⁻¹ = 1 ∧ coeff 1 φ⁻¹ = -coeff 1 φ ∧ coeff 2 φ⁻¹ = coeff 1 φ ^ 2 - coeff 2 φ ∧
      coeff 3 φ⁻¹ = 2 * coeff 1 φ * coeff 2 φ - coeff 1 φ ^ 3 - coeff 3 φ := by
  have hm : φ * φ⁻¹ = 1 := PowerSeries.mul_inv_cancel φ (by rw [h]; exact one_ne_zero)
  have h0 : constantCoeff φ⁻¹ = 1 := by simp [PowerSeries.constantCoeff_inv, h]
  have h1 := congrArg (coeff 1) hm
  have h2 := congrArg (coeff 2) hm
  have h3 := congrArg (coeff 3) hm
  rw [coeff_mul] at h1 h2 h3
  simp [Finset.Nat.antidiagonal_succ, h, h0] at h1 h2 h3
  have e1 : coeff 1 φ⁻¹ = -coeff 1 φ := by linarith
  rw [e1] at h2 h3
  have e2 : coeff 2 φ⁻¹ = coeff 1 φ ^ 2 - coeff 2 φ := by linarith [sq (coeff 1 φ)]
  rw [e2] at h3
  exact ⟨by rw [coeff_zero_eq_constantCoeff_apply, h0], e1, e2, by linear_combination h3⟩

/-- The first coefficients of the ratio of hyperbolic sines for fibres of orders `2`, `3`, `5`. -/
theorem coeff_sinhRatioSeries_poincare :
    coeff 0 (sinhRatioSeries ![2, 3, 5]) = 1 ∧
      coeff 1 (sinhRatioSeries ![2, 3, 5]) = -539 / 5400 ∧
      coeff 2 (sinhRatioSeries ![2, 3, 5]) = 982921 / 97200000 ∧
      coeff 3 (sinhRatioSeries ![2, 3, 5]) = -3764521619 / 3674160000000 := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := coeff_inv_of_constantCoeff_eq_one (φ := sinhSqrtSeries)
    (by simp [sinhSqrtSeries])
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [sinhRatioSeries, Fin.prod_univ_three, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, coeff_rescale, hi0, hi1, hi2, hi3] <;>
    norm_num [sinhSqrtSeries, coeff_mk, Nat.factorial, hi0, hi1, hi2, hi3,
      show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]

/-- **The sl(2) reduction of Seifert homology spheres, as we formalise it, fails in Lean for the other Euler number.**  The
claim of `ChernSimons.slWeightSeries_two_seifert` with the central unknot framed `b` and with
`e₀ = b - ∑ qᵢ/pᵢ` fails in Lean for the Poincaré sphere, `b = 1` and `pᵢ/qᵢ = 2, 3, 5`: the coefficients
of `ℏ³` in the last two factors are `240` and, in our formalisation, `-240`.

Route: the claim with the right sign, `slWeightSeries_two_seifert_proved`. -/
theorem slWeightSeries_two_seifert_framing_refuted :
    ¬ ∀ (b : ℤ) (n : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ), 1 ≤ n → (∀ i, 2 ≤ p i) →
      (∀ i, IsCoprime (p i : ℤ) (q i)) → (Pairwise fun i j => Nat.Coprime (p i) (p j)) →
      |(b : ℚ) - ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) = 1 →
      ∀ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
        T.IsZeroFramed → Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
          (Fin.cons b fun i => (p i : ℤ)) (Fin.cons 1 q) M.orientation →
        ∀ lam, Casson.IsCassonInvariant lam →
        ∀ (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
          (z : Jacobi.Space.Completed ℂ), Aarhus.IsValue M z →
          let e₀ : ℚ := b - ∑ i, (q i : ℚ) / p i
          Jacobi.slWeightSeries ℂ 2 z = PowerSeries.map (algebraMap ℚ ℂ)
            (halfSinhQuotient *
              rescale (3 * (2 * (lam M.carrier M.orientation hM : ℚ))) (PowerSeries.exp ℚ) *
              rescale (((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀)) (PowerSeries.exp ℚ) *
              gaussianBracket e₀ (sinhRatioSeries p)) := by
  intro hall
  have hp : ∀ i, 2 ≤ (![2, 3, 5] : Fin 3 → ℕ) i := by decide
  have hq : ∀ i, IsCoprime (((![2, 3, 5] : Fin 3 → ℕ) i : ℕ) : ℤ) ((![1, 1, 1] : Fin 3 → ℤ) i) :=
    fun i => by fin_cases i <;> exact isCoprime_one_right
  have hpp : Pairwise fun i j => Nat.Coprime ((![2, 3, 5] : Fin 3 → ℕ) i) (![2, 3, 5] j) := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  have hsum : ∑ i, ((![1, 1, 1] : Fin 3 → ℤ) i : ℚ) / ((![2, 3, 5] : Fin 3 → ℕ) i : ℚ) =
      31 / 30 := by
    norm_num [Fin.sum_univ_three, show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl,
      show (![1, 1, 1] : Fin 3 → ℤ) 2 = 1 from rfl]
  have hprod : ∏ i, ((![2, 3, 5] : Fin 3 → ℕ) i : ℚ) = 30 := by
    norm_num [Fin.prod_univ_three, show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]
  have hsq : ∑ i, (((![2, 3, 5] : Fin 3 → ℕ) i : ℚ) ^ 2)⁻¹ = 361 / 900 := by
    norm_num [Fin.sum_univ_three, show (![2, 3, 5] : Fin 3 → ℕ) 2 = 5 from rfl]
  have h := slWeightSeries_two_seifert_proved (-1) 3 (by norm_num) ![2, 3, 5] ![1, 1, 1] hp hq hpp
    (by rw [hsum, hprod]; norm_num [abs_of_pos])
  obtain ⟨⟨T, M, hT, hM⟩, hval, -⟩ := h
  obtain ⟨-, hS, ⟨z, hz⟩, ⟨lam, hlam⟩, htrue⟩ := hval T M hT hM
  have h1 := htrue lam hlam hS z hz
  have h2 := hall 1 3 ![2, 3, 5] ![1, 1, 1] (by norm_num) hp hq hpp
    (by rw [hsum, hprod]; norm_num [abs_of_neg]) T M hT hM lam hlam hS z hz
  simp only [hsum, hsq] at h1 h2
  have h3 := PowerSeries.map_injective _ (algebraMap ℚ ℂ).injective (h1.symm.trans h2)
  rw [mul_assoc, mul_assoc (halfSinhQuotient * _)] at h3
  have hunit : halfSinhQuotient *
      rescale (3 * (2 * (lam M.carrier M.orientation hS : ℚ))) (PowerSeries.exp ℚ) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (rescale _ _), coeff_rescale] at this
    simp [halfSinhQuotient, PowerSeries.constantCoeff_inv] at this
  have h4 := congrArg (coeff 3) (mul_left_cancel₀ hunit h3)
  obtain ⟨g0, g1, g2, g3⟩ := coeff_sinhRatioSeries_poincare
  norm_num [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_rescale, coeff_exp, gaussianBracket,
    g0, g1, g2, g3, Nat.factorial] at h4

end ChernSimons
