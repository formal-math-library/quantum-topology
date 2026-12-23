/-
A power series for the framing variable.
-/
import Canon.Lemmas.BareCurves.PlaneCircle
import Canon.Lemmas.Homfly.ClosedSkeinMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# A power series for the framing variable

The coefficients of a count are series in `z` whose coefficients are Laurent polynomials in the
framing variable.  An invertible power series in `z` can be put for this variable.

## Main results

* `PowerSeries.exists_extension`: series with series as coefficients.
* `BareCurves.exists_specialisation`: the framing variable and the skein of the solid torus.
-/

open SkeinCount
open Homfly hiding thickening
open scoped LaurentSeries PowerSeries

noncomputable section

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The value of the polynomial `p` at `X`, with series as coefficients, is divisible by `X ^ n` if
`p` is. -/
theorem coeff_eval₂_X_eq_zero (φ : R →+* S⟦X⟧) {p : Polynomial R} {n m : ℕ} (hm : m < n)
    (h : ∀ k < n, p.coeff k = 0) : coeff m (p.eval₂ φ X) = 0 := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 h
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  exact X_pow_dvd_iff.1 (dvd_mul_right _ _) m hm

/-- A series with series as coefficients has a sum. -/
theorem exists_extension (φ : R →+* S⟦X⟧) : ∃ ψ : R⟦X⟧ →+* S⟦X⟧, ∀ f : R⟦X⟧, ∀ n m : ℕ, m < n →
    coeff m (ψ f) = coeff m ((trunc n f).eval₂ φ X) := by
  let T (f : R⟦X⟧) : S⟦X⟧ := mk fun m => coeff m ((trunc (m + 1) f).eval₂ φ X)
  have hT (f : R⟦X⟧) (n m : ℕ) (hm : m < n) :
      coeff m (T f) = coeff m ((trunc n f).eval₂ φ X) := by
    rw [coeff_mk, ← sub_eq_zero, ← map_sub, ← Polynomial.eval₂_sub]
    refine coeff_eval₂_X_eq_zero φ m.lt_succ_self fun k hk => ?_
    rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc, if_pos hk, if_pos (by omega), sub_self]
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := fun f g => ?_, map_zero' := ?_,
            map_add' := fun f g => ?_ }, hT⟩
  all_goals ext n
  · rw [hT _ _ _ n.lt_succ_self, trunc_one, Polynomial.eval₂_one]
  · have h1 : coeff n (((trunc (n + 1) (f * g)) - trunc (n + 1) f * trunc (n + 1) g).eval₂ φ X) =
        0 := by
      refine coeff_eval₂_X_eq_zero φ n.lt_succ_self fun k hk => ?_
      rw [Polynomial.coeff_sub, coeff_trunc, if_pos hk, coeff_mul_eq_coeff_trunc_mul_trunc _ _ hk,
        ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
    rw [hT _ _ _ n.lt_succ_self, ← sub_eq_zero, ← h1, Polynomial.eval₂_sub, map_sub,
      Polynomial.eval₂_mul, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [hT f (n + 1) _ (by omega), hT g (n + 1) _ (by omega)]
  · rw [hT _ _ _ n.lt_succ_self, map_zero, Polynomial.eval₂_zero]
  · rw [map_add, hT _ _ _ n.lt_succ_self, hT _ _ _ n.lt_succ_self, hT _ _ _ n.lt_succ_self,
      map_add, Polynomial.eval₂_add, map_add]

end PowerSeries

namespace BareCurves

/-- **A power series can be put for the framing variable.** -/
theorem exists_specialisation {a : ℚ⸨X⸩ˣ} (ha : ∃ b : ℚ⟦X⟧ˣ, ((b : ℚ⟦X⟧) : ℚ⸨X⸩) = a) :
    ∃ σ : Scalars →+* ℚ⸨X⸩, (∀ n m : ℤ, σ (HahnSeries.single n (LaurentPolynomial.T m)) =
        HahnSeries.single n 1 * ((a ^ m : ℚ⸨X⸩ˣ) : ℚ⸨X⸩)) ∧
      (∀ x : ℚ⟦X⟧, σ (HahnSeries.ofPowerSeries ℤ _ (x.map LaurentPolynomial.C)) = x) ∧
      (∀ x N, (∀ n < N, x.coeff n = 0) → ∀ n < N, (σ x).coeff n = 0) ∧
      ∃ ρ : CountSkein Annulus.region →+ RingSkein a, ∀ c D,
        ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D := by
  obtain ⟨b, hb⟩ := ha
  let φ : LaurentPolynomial ℚ →+* ℚ⟦X⟧ := LaurentPolynomial.eval₂ PowerSeries.C b
  obtain ⟨ψ, hψ⟩ := PowerSeries.exists_extension φ
  have hψC (r : LaurentPolynomial ℚ) : ψ (PowerSeries.C r) = φ r := by
    ext n
    rw [hψ _ _ _ n.lt_succ_self, PowerSeries.trunc_C, Polynomial.eval₂_C]
  have hψX : ψ PowerSeries.X = PowerSeries.X := by
    ext n
    rw [hψ _ (n + 2) n (by omega), PowerSeries.trunc_X, Polynomial.eval₂_X]
  have hφ : φ.comp LaurentPolynomial.C = PowerSeries.C := RingHom.ext fun r => by
    rw [RingHom.comp_apply]
    exact LaurentPolynomial.eval₂_C _ _ _
  have hψmap (x : ℚ⟦X⟧) : ψ (x.map LaurentPolynomial.C) = x := by
    ext n
    rw [hψ _ _ _ n.lt_succ_self, PowerSeries.trunc_map, Polynomial.eval₂_map, hφ,
      Polynomial.eval₂_C_X_eq_coe, PowerSeries.coeff_coe_trunc_of_lt n.lt_succ_self]
  let ι := HahnSeries.ofPowerSeries ℤ ℚ
  have hu (y : Submonoid.powers (PowerSeries.X : (LaurentPolynomial ℚ)⟦X⟧)) :
      IsUnit ((ι.comp ψ) y) := by
    obtain ⟨_, n, rfl⟩ := y
    show IsUnit (ι (ψ (PowerSeries.X ^ n)))
    rw [map_pow, map_pow, hψX]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1) ?_)
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp
  let σ : Scalars →+* ℚ⸨X⸩ := IsLocalization.lift hu
  have hσ (f : (LaurentPolynomial ℚ)⟦X⟧) : σ (HahnSeries.ofPowerSeries ℤ _ f) = ι (ψ f) :=
    IsLocalization.lift_eq hu f
  have hσ1 (n : ℤ) : σ (HahnSeries.single n 1) = HahnSeries.single n 1 := by
    have h1 (n : ℕ) : σ (HahnSeries.single (n : ℤ) 1) = HahnSeries.single (n : ℤ) 1 := by
      rw [← HahnSeries.ofPowerSeries_X_pow, hσ, map_pow, hψX, HahnSeries.ofPowerSeries_X_pow]
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact h1 n
    · have h2 : (HahnSeries.single (n : ℤ) (1 : ℚ)) * σ (HahnSeries.single (-n : ℤ) 1) = 1 := by
        rw [← h1, ← map_mul, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
        exact map_one σ
      have h3 : HahnSeries.single (-n : ℤ) (1 : ℚ) * HahnSeries.single (n : ℤ) 1 = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul]
        rfl
      rw [← one_mul (σ _), ← h3, mul_assoc, h2, mul_one]
  have hσT (n m : ℤ) : σ (HahnSeries.single n (LaurentPolynomial.T m)) =
      HahnSeries.single n 1 * ((a ^ m : ℚ⸨X⸩ˣ) : ℚ⸨X⸩) := by
    have h1 : (HahnSeries.single n (LaurentPolynomial.T m) : Scalars) = HahnSeries.single n 1 *
        HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (LaurentPolynomial.T m)) := by
      rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero,
        one_mul]
    have h2 : Units.map (ι : ℚ⟦X⟧ →* ℚ⸨X⸩) b = a := Units.ext hb
    rw [h1, map_mul, hσ1, hσ, hψC, ← h2, ← map_zpow]
    exact congrArg (HahnSeries.single n 1 * ι ·) (LaurentPolynomial.eval₂_T _ _ _)
  refine ⟨σ, hσT, fun x => ?_, fun x N hx n hn => ?_, ?_⟩
  · rw [hσ, hψmap]
  · have h1 : x = HahnSeries.single N 1 *
        HahnSeries.ofPowerSeries ℤ _ (PowerSeries.mk fun k => x.coeff (N + k)) := by
      ext k : 2
      rw [← sub_add_cancel k N, HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
      split_ifs with hk
      · exact hx _ (by omega)
      · rw [PowerSeries.coeff_mk]
        congr 1
        omega
    rw [h1, map_mul, hσ1, hσ, ← sub_add_cancel n N, HahnSeries.coeff_single_mul_add, one_mul]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  · have h1 : ParamMap σ 1 framingVar⁻¹ (↑rootVar - ↑rootVar⁻¹) 1 a⁻¹
        ((LowDimensionalTopology.OoguriVafa.halfPower ℚ : ℚ⸨X⸩) -
          ((LowDimensionalTopology.OoguriVafa.halfPower ℚ)⁻¹ : ℚ⸨X⸩ˣ)) := by
      refine ⟨map_one σ, ?_, ?_⟩
      · refine (hσT 0 (-1)).trans ?_
        rw [zpow_neg_one]
        exact one_mul _
      · rw [rootVar_sub_inv, LowDimensionalTopology.OoguriVafa.halfPower_sub_inv, hσ1]
    exact ⟨(ClosedSkein.map h1).toAddMonoidHom, fun c D => by
      show ClosedSkein.map h1 (c • linkClass D) = _
      rw [LinearMap.map_smulₛₗ, ClosedSkein.map_mk]⟩

end BareCurves
