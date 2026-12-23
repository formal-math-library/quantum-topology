/-
Laurent polynomials in `v` as series at `v = (1 + X) ^ (1/2)`.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.ColourSum

/-!
# Laurent polynomials as series in `q - 1`

A Laurent polynomial in `v = q ^ (1/2)` is a series in `X = q - 1`, congruent to its value at
`v = ζ ^ (1/2)` to the order `p - 1`; the divisibility of Habiro's coefficient `c_p` by the
products of braces makes it a multiple of `X ^ k` and makes the value vanish for
`p ≤ 2 k + 1`.

## Main results

* `OhtsukiGauss.isCongr_bracketEval`
* `OhtsukiGauss.X_pow_dvd_laurentSeries`, `OhtsukiGauss.bracketEval_half_eq_zero`
-/

noncomputable section

open Finset CyclotomicAdic LaurentPolynomial OhtsukiLaplace Canon

namespace OhtsukiGauss

/-- The series `(1 + X) ^ (1/2)`, a unit. -/
def halfSeries : (PowerSeries ℚ)ˣ where
  val := qPow ((1 : ℚ) / 2)
  inv := qPow (-((1 : ℚ) / 2))
  val_inv := by
    rw [← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  inv_val := by
    rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

theorem halfSeries_zpow (n : ℤ) :
    ((halfSeries ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = qPow ((n : ℚ) / 2) := by
  induction n using Int.induction_on with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, show (halfSeries : PowerSeries ℚ) = qPow ((1 : ℚ) / 2) from
      rfl, ← PowerSeries.binomialSeries_add]
    push_cast
    ring_nf
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih,
      show ((halfSeries⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = qPow (-((1 : ℚ) / 2)) from rfl,
      ← PowerSeries.binomialSeries_add]
    push_cast
    ring_nf

/-- A Laurent polynomial in `v` as a series in `q - 1`. -/
def laurentSeries : ℤ[T;T⁻¹] →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) halfSeries

theorem constantCoeff_laurentSeries (f : ℤ[T;T⁻¹]) :
    PowerSeries.constantCoeff (laurentSeries f) =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) f : ℚ) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | C_mul_T n a => simp [laurentSeries, map_mul, eval₂_T, halfSeries_zpow]

theorem map_halfSeries_eq :
    Units.map (laurentSeries : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (R := ℤ) 1).unit =
      halfSeries := by
  ext1
  simp [laurentSeries]

/-- A multiple of `{2k+1}_k [k+1]` is a multiple of `X ^ k`. -/
theorem X_pow_dvd_laurentSeries {k : ℕ} {f : ℤ[T;T⁻¹]}
    (hf : qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) k *
      qNat (isUnit_T (R := ℤ) 1).unit (k + 1) ∣ f) :
    PowerSeries.X ^ k ∣ laurentSeries f := by
  refine dvd_trans ?_ (map_dvd laurentSeries ((dvd_mul_right _ _).trans hf))
  rw [map_qBraceProd, map_halfSeries_eq]
  have hX : PowerSeries.X ^ k = ∏ j ∈ range k, (PowerSeries.X : PowerSeries ℚ) := by simp
  rw [hX]
  refine prod_dvd_prod_of_dvd _ _ fun j _ => PowerSeries.X_dvd_iff.2 ?_
  simp [qBrace, halfSeries_zpow]

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- The value at `ζ ^ (1/2)` of a Laurent polynomial in `v` is congruent to its series. -/
theorem isCongr_bracketEval (hp2 : p ≠ 2) (f : ℤ[T;T⁻¹]) :
    IsCongr p ζ (p - 1) (laurentSeries f) (bracketEval (halfRoot hζ) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | C_mul_T n a =>
    have h := (isCongr_C (p := p) (ζ := ζ) (N := p - 1) (isPIntegral_intCast a)).mul
      (isCongr_addChar hζ (isPIntegral_half hp2 n))
    rw [cast_half hp2, ← halfRoot_zpow] at h
    simpa [laurentSeries, bracketEval, map_mul, eval₂_T, halfSeries_zpow] using h

/-- A multiple of `{2k+1}_k` vanishes at `ζ ^ (1/2)` for `k + 2 ≤ p ≤ 2 k + 1`. -/
theorem bracketEval_half_eq_zero {k : ℕ} (hk : p ≤ 2 * k + 1) (hk' : k + 2 ≤ p)
    {f : ℤ[T;T⁻¹]}
    (hf : qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) k *
      qNat (isUnit_T (R := ℤ) 1).unit (k + 1) ∣ f) :
    bracketEval (halfRoot hζ) f = 0 := by
  refine zero_dvd_iff.1 (dvd_trans (dvd_of_eq ?_)
    (map_dvd (bracketEval (halfRoot hζ)) ((dvd_mul_right _ _).trans hf)))
  rw [map_qBraceProd, eq_comm]
  refine prod_eq_zero (i := 2 * k + 1 - p) (mem_range.2 (by omega)) ?_
  rw [show Units.map (bracketEval (halfRoot hζ) : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 1).unit =
      halfRoot hζ by ext; simp [bracketEval],
    show ((2 * k + 1 : ℕ) : ℤ) - ((2 * k + 1 - p : ℕ) : ℤ) = ((p : ℕ) : ℤ) by omega,
    qBrace_halfRoot, Int.cast_natCast, ZMod.natCast_self]
  simp [brace]

end OhtsukiGauss
