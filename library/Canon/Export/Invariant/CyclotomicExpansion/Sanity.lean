import Canon.Export.Invariant.CyclotomicExpansion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of cyclotomic expansions

* the source's notion at `q = 1 + X`, finite expansions, and every sequence expands one series;
* the source's infinite examples, the series of `Σ(2,3,5)` and `Σ(2,3,7)`, with their first
  coefficients;
* expansions are not unique, and sequences and units that are no expansions.
-/

namespace Export.CyclotomicExpansionTest

open scoped LaurentPolynomial
open PowerSeries (X coeff constantCoeff)
open LaurentPolynomial (T)

/-- The series `1 + X` is a unit over the rationals, so the source's `q` exists. -/
theorem exists_oneAddX : ∃ q : (PowerSeries ℚ)ˣ, (q : PowerSeries ℚ) = 1 + X :=
  ⟨(PowerSeries.isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 + X : PowerSeries ℚ)).unit,
    IsUnit.unit_spec _⟩

/-- At `q = 1 + X` over the rationals, the source's notion: the coefficient of `Xᵏ` is that of
every partial sum with more than `k` terms. -/
theorem isCyclotomicExpansion_iff_coeff (q : (PowerSeries ℚ)ˣ)
    (hq : (q : PowerSeries ℚ) = 1 + X) (s : PowerSeries ℚ) (c : ℕ → ℤ[T;T⁻¹]) :
    IsCyclotomicExpansion q s c ↔ ∀ N k : ℕ, k < N → coeff k s =
      coeff k (∑ n ∈ Finset.range N,
        LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q (c n) *
          ∏ i ∈ Finset.range n, ((q : PowerSeries ℚ) ^ (i + 1) - 1)) := by
  simp only [IsCyclotomicExpansion, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]
  exact and_iff_right (by simp [hq])

/-- A sequence that is zero from the `N`-th term on expands the partial sum with `N` terms. -/
theorem isCyclotomicExpansion_of_eq_zero {R : Type*} [CommRing R] {q : (PowerSeries R)ˣ}
    (hq : constantCoeff (q : PowerSeries R) = 1) {s : PowerSeries R} {c : ℕ → ℤ[T;T⁻¹]} (N₀ : ℕ)
    (hc : ∀ n, N₀ ≤ n → c n = 0)
    (hs : s = ∑ n ∈ Finset.range N₀,
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries R)) q (c n) *
        ∏ i ∈ Finset.range n, ((q : PowerSeries R) ^ (i + 1) - 1)) :
    IsCyclotomicExpansion q s c := by
  refine ⟨hq, fun N => ?_⟩
  have hdvd : ∀ n, (X : PowerSeries R) ^ n ∣
      ∏ i ∈ Finset.range n, ((q : PowerSeries R) ^ (i + 1) - 1) := fun n => by
    have := Finset.prod_dvd_prod_of_dvd (fun _ => (X : PowerSeries R))
      (fun i => (q : PowerSeries R) ^ (i + 1) - 1)
      (fun i (_ : i ∈ Finset.range n) => PowerSeries.X_dvd_iff.2 (by simp [hq]))
    simpa using this
  rcases le_total N₀ N with h | h
  · rw [hs, ← Finset.sum_range_add_sum_Ico _ h, Finset.sum_eq_zero (s := Finset.Ico N₀ N)
      (fun n hn => by simp [hc n (Finset.mem_Ico.1 hn).1])]
    simp
  · rw [hs, ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    exact Finset.dvd_sum fun n hn => dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (Finset.mem_Ico.1 hn).1).trans (hdvd n)) _

/-- The series `1` has the expansion `1, 0, 0, …`, as the Ohtsuki series of the sphere. -/
theorem isCyclotomicExpansion_one (q : (PowerSeries ℚ)ˣ) (hq : (q : PowerSeries ℚ) = 1 + X) :
    IsCyclotomicExpansion q 1 (Pi.single 0 1) :=
  isCyclotomicExpansion_of_eq_zero (by simp [hq]) 1
    (fun n hn => Pi.single_eq_of_ne (by omega) _) (by simp)

/-- The first product is `q - 1 = X`. -/
theorem isCyclotomicExpansion_X (q : (PowerSeries ℚ)ˣ) (hq : (q : PowerSeries ℚ) = 1 + X) :
    IsCyclotomicExpansion q X (Pi.single 1 1) :=
  isCyclotomicExpansion_of_eq_zero (by simp [hq]) 2
    (fun n hn => Pi.single_eq_of_ne (by omega) _) (by simp [Finset.sum_range_succ, hq])

/-- The second product is `(q - 1) (q² - 1) = X² (2 + X)`. -/
theorem isCyclotomicExpansion_two (q : (PowerSeries ℚ)ˣ) (hq : (q : PowerSeries ℚ) = 1 + X) :
    IsCyclotomicExpansion q (X ^ 2 * (2 + X)) (Pi.single 2 1) :=
  isCyclotomicExpansion_of_eq_zero (by simp [hq]) 3
    (fun n hn => Pi.single_eq_of_ne (by omega) _)
    (by
      simp [Finset.sum_range_succ, Finset.prod_range_succ, hq]
      ring)

/-- Negative powers are powers of `q⁻¹`: the series `(1 + X)⁻¹` has the expansion `T⁻¹, 0, …`. -/
theorem isCyclotomicExpansion_inv (q : (PowerSeries ℚ)ˣ) (hq : (q : PowerSeries ℚ) = 1 + X) :
    IsCyclotomicExpansion q ↑q⁻¹ (Pi.single 0 (LaurentPolynomial.T (-1))) :=
  isCyclotomicExpansion_of_eq_zero (by simp [hq]) 1
    (fun n hn => Pi.single_eq_of_ne (by omega) _) (by simp)

/-- The expansion is not unique: `q - 1, -1, 0, …` expands the zero series, and is not zero. -/
theorem exists_ne_zero_isCyclotomicExpansion_zero (q : (PowerSeries ℚ)ˣ)
    (hq : (q : PowerSeries ℚ) = 1 + X) :
    ∃ c : ℕ → ℤ[T;T⁻¹], c ≠ 0 ∧ IsCyclotomicExpansion q 0 c := by
  refine ⟨Pi.single 0 (LaurentPolynomial.T 1 - 1) + Pi.single 1 (-1), fun h => ?_,
    isCyclotomicExpansion_of_eq_zero (by simp [hq]) 2 (fun n hn => ?_) ?_⟩
  · simpa using congrFun h 1
  · simp [Pi.single_eq_of_ne (show n ≠ 0 by omega), Pi.single_eq_of_ne (show n ≠ 1 by omega)]
  · simp [Finset.sum_range_succ, hq]

/-- The zero sequence does not expand `X`. -/
theorem not_isCyclotomicExpansion_X_zero (q : (PowerSeries ℚ)ˣ) :
    ¬ IsCyclotomicExpansion q X 0 := fun h => by
  simpa using PowerSeries.X_pow_dvd_iff.1 (h.2 2) 1 one_lt_two

/-- A sequence expands one series at most. -/
theorem eq_of_isCyclotomicExpansion {R : Type*} [CommRing R] {q : (PowerSeries R)ˣ}
    {s t : PowerSeries R} {c : ℕ → ℤ[T;T⁻¹]} (hs : IsCyclotomicExpansion q s c)
    (ht : IsCyclotomicExpansion q t c) : s = t :=
  PowerSeries.ext fun k => by
    have h := dvd_sub (hs.2 (k + 1)) (ht.2 (k + 1))
    rw [sub_sub_sub_cancel_right] at h
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      (PowerSeries.X_pow_dvd_iff.1 h k (Nat.lt_succ_self k)))

/-- Every sequence of Laurent polynomials expands a series. -/
theorem exists_isCyclotomicExpansion {R : Type*} [CommRing R] (q : (PowerSeries R)ˣ)
    (hq : constantCoeff (q : PowerSeries R) = 1) (c : ℕ → ℤ[T;T⁻¹]) :
    ∃ s, IsCyclotomicExpansion q s c := by
  set t : ℕ → PowerSeries R := fun n =>
    LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries R)) q (c n) *
      ∏ i ∈ Finset.range n, ((q : PowerSeries R) ^ (i + 1) - 1) with ht
  have hdvd : ∀ n, (X : PowerSeries R) ^ n ∣ t n := fun n => by
    refine dvd_mul_of_dvd_right ?_ _
    have := Finset.prod_dvd_prod_of_dvd (fun _ => (X : PowerSeries R))
      (fun i => (q : PowerSeries R) ^ (i + 1) - 1)
      (fun i (_ : i ∈ Finset.range n) => PowerSeries.X_dvd_iff.2 (by simp [hq]))
    simpa using this
  refine ⟨PowerSeries.mk fun k => coeff k (∑ n ∈ Finset.range (k + 1), t n), hq, fun N => ?_⟩
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  change coeff k (_ - ∑ n ∈ Finset.range N, t n) = 0
  rw [map_sub, PowerSeries.coeff_mk, ← Finset.sum_range_add_sum_Ico t (Nat.succ_le_of_lt hk),
    map_add, map_sum _ _ (Finset.Ico (k + 1) N), Finset.sum_eq_zero (s := Finset.Ico (k + 1) N)
      fun n hn => PowerSeries.X_pow_dvd_iff.1 (hdvd n) k (Finset.mem_Ico.1 hn).1]
  simp

/-- The unit `-1` is no admissible `q`: the sum would not converge. -/
theorem not_isCyclotomicExpansion_neg_one (s : PowerSeries ℚ) (c : ℕ → ℤ[T;T⁻¹]) :
    ¬ IsCyclotomicExpansion (-1 : (PowerSeries ℚ)ˣ) s c := by
  rintro ⟨h, -⟩
  norm_num at h

/-- Gaussian binomial coefficients are polynomials: the product `(t - 1) ⋯ (tⁿ - 1)` divides
`(t ^ (m + 1) - 1) ⋯ (t ^ (m + n) - 1)`. -/
theorem prod_dvd_prod_shift {A : Type*} [CommRing A] (t : A) (n : ℕ) : ∀ m : ℕ,
    ∏ i ∈ Finset.range n, (t ^ (i + 1) - 1) ∣ ∏ i ∈ Finset.range n, (t ^ (m + i + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have h : ∏ i ∈ Finset.range (n + 1), (t ^ (m + 1 + i + 1) - 1) =
          t ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), (t ^ (m + i + 1) - 1) +
            (∏ i ∈ Finset.range n, (t ^ (m + 1 + i + 1) - 1)) * (t ^ (n + 1) - 1) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => t ^ (m + i + 1) - 1)]
        have : ∏ i ∈ Finset.range n, (t ^ (m + (i + 1) + 1) - 1) =
            ∏ i ∈ Finset.range n, (t ^ (m + 1 + i + 1) - 1) :=
          Finset.prod_congr rfl fun i _ => by ring_nf
        rw [this]
        ring
      rw [h]
      refine dvd_add (dvd_mul_of_dvd_right ihm _) ?_
      rw [Finset.prod_range_succ (fun i => t ^ (i + 1) - 1)]
      exact mul_dvd_mul (ihn (m + 1)) dvd_rfl

/-- The terms `t ^ e (1 - t ^ (n + 1)) ⋯ (1 - t ^ (2 n + 1)) / (1 - t)` are multiples of the
products of the expansion. -/
theorem exists_coefficients (e : ℕ → ℤ) : ∃ c : ℕ → ℤ[T;T⁻¹], ∀ n,
    (1 - T 1) * (c n * ∏ i ∈ Finset.range n, (T 1 ^ (i + 1) - 1)) =
      T (e n) * ∏ i ∈ Finset.range (n + 1), (1 - T 1 ^ (n + i + 1)) := by
  suffices h : ∀ n, ∃ c : ℤ[T;T⁻¹],
      (1 - T 1) * (c * ∏ i ∈ Finset.range n, (T 1 ^ (i + 1) - 1)) =
        T (e n) * ∏ i ∈ Finset.range (n + 1), (1 - T 1 ^ (n + i + 1)) from
    ⟨fun n => (h n).choose, fun n => (h n).choose_spec⟩
  intro n
  obtain ⟨b, hb⟩ := prod_dvd_prod_shift (T 1 : ℤ[T;T⁻¹]) (n + 1) n
  obtain ⟨d, hd⟩ := sub_one_dvd_pow_sub_one (T 1 : ℤ[T;T⁻¹]) (n + 1)
  rw [Finset.prod_range_succ (fun i => (T 1 : ℤ[T;T⁻¹]) ^ (i + 1) - 1), hd] at hb
  refine ⟨(-1) ^ n * T (e n) * d * b, ?_⟩
  have h1 : ∏ i ∈ Finset.range (n + 1), (1 - (T 1 : ℤ[T;T⁻¹]) ^ (n + i + 1)) =
      (-1) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), ((T 1 : ℤ[T;T⁻¹]) ^ (n + i + 1) - 1) := by
    rw [← Finset.card_range (n + 1), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [h1, hb]
  ring

/-- The linear coefficient of a power of `1 + X`. -/
theorem coeff_one_zpow {q : (PowerSeries ℚ)ˣ} (hq : (q : PowerSeries ℚ) = 1 + X) (m : ℤ) :
    constantCoeff (↑(q ^ m) : PowerSeries ℚ) = 1 ∧
      coeff 1 (↑(q ^ m) : PowerSeries ℚ) = m := by
  have hmul : ∀ f g : PowerSeries ℚ, coeff 1 (f * g) =
      constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g := fun f g => by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  have hs : ∀ m : ℤ, (↑(q ^ (m + 1)) : PowerSeries ℚ) =
      (↑(q ^ m) : PowerSeries ℚ) * (1 + X) := fun m => by rw [zpow_add_one, Units.val_mul, hq]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hs, map_mul, hmul, ih.1, ih.2]
    simp [add_comm]
  | pred m ih =>
    have h := hs (-(m : ℤ) - 1)
    rw [sub_add_cancel] at h
    have h0 := congrArg constantCoeff h
    have h1 := congrArg (coeff 1) h
    rw [hmul] at h1
    simp only [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, mul_one, ih.1,
      ih.2] at h0 h1
    refine ⟨h0.symm, ?_⟩
    simp [← h0] at h1
    push_cast
    linarith

/-- Sums of the terms `q ^ e n (1 - q ^ (n + 1)) ⋯ (1 - q ^ (2 n + 1)) / (1 - q)` have a cyclotomic
expansion, with infinitely many terms. -/
theorem exists_isCyclotomicExpansion_terms (q : (PowerSeries ℚ)ˣ) (hq : (q : PowerSeries ℚ) = 1 + X)
    (e : ℕ → ℤ) (he : e 0 = 0) :
    ∃ (s : PowerSeries ℚ) (c : ℕ → ℤ[T;T⁻¹]), IsCyclotomicExpansion q s c ∧
      (∀ n : ℕ, (1 - T 1) * (c n * ∏ i ∈ Finset.range n, (T 1 ^ (i + 1) - 1)) =
        T (e n) * ∏ i ∈ Finset.range (n + 1), (1 - T 1 ^ (n + i + 1))) ∧
      coeff 0 s = 1 ∧ coeff 1 s = -6 ∧ coeff 2 s = 51 - 6 * e 1 := by
  obtain ⟨c, hc⟩ := exists_coefficients e
  obtain ⟨s, hs⟩ := exists_isCyclotomicExpansion q (by simp [hq]) c
  refine ⟨s, c, hs, hc, ?_⟩
  set t : ℕ → PowerSeries ℚ := fun n =>
    LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q (c n) *
      ∏ i ∈ Finset.range n, ((q : PowerSeries ℚ) ^ (i + 1) - 1) with ht
  have h : ∀ n, X * t n = -((↑(q ^ e n) : PowerSeries ℚ) *
      ∏ i ∈ Finset.range (n + 1), (1 - (q : PowerSeries ℚ) ^ (n + i + 1))) := fun n => by
    have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q) (hc n)
    simp only [map_mul, map_sub, map_prod, map_pow, map_one, LaurentPolynomial.eval₂_T,
      zpow_one] at this
    rw [ht, ← this, hq]
    ring
  have hcoeff : ∀ k, coeff k s = coeff k (∑ n ∈ Finset.range (k + 1), t n) := fun k =>
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      (PowerSeries.X_pow_dvd_iff.1 (hs.2 (k + 1)) k (Nat.lt_succ_self k)))
  have h0 : t 0 = 1 := mul_left_cancel₀ PowerSeries.X_ne_zero ((h 0).trans (by simp [hq, he]))
  have h1 : t 1 = -(X * ((6 + X * (9 + 5 * X + X ^ 2)) * (↑(q ^ e 1) : PowerSeries ℚ))) :=
    mul_left_cancel₀ PowerSeries.X_ne_zero ((h 1).trans (by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, hq]
      ring))
  have h2 : t 2 = X ^ 2 * ((60 + X * (270 + 590 * X + 805 * X ^ 2 + 747 * X ^ 3 + 485 * X ^ 4 +
      219 * X ^ 5 + 66 * X ^ 6 + 12 * X ^ 7 + X ^ 8)) * (↑(q ^ e 2) : PowerSeries ℚ)) :=
    mul_left_cancel₀ PowerSeries.X_ne_zero ((h 2).trans (by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, hq]
      ring))
  have hnum : ∀ k : ℕ, (OfNat.ofNat (k + 2) : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat (k + 2)) :=
    fun k => (map_ofNat PowerSeries.C (k + 2)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff, Finset.sum_range_one, h0]
    simp
  · rw [hcoeff, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hnum 4]
    simp [PowerSeries.coeff_succ_X_mul, coeff_one_zpow hq]
  · rw [hcoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2,
      hnum 4, hnum 7, hnum 58]
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', coeff_one_zpow hq, add_mul,
      mul_assoc]
    ring

/-- The source's infinite example for the Poincaré sphere `Σ(2,3,5)`: the `n`-th term is
`qⁿ (1 - q ^ (n + 1)) ⋯ (1 - q ^ (2 n + 1)) / (1 - q)`, and the series begins with
`1 - 6 (q - 1) + 45 (q - 1)²`. -/
theorem isCyclotomicExpansion_poincareSphere (q : (PowerSeries ℚ)ˣ)
    (hq : (q : PowerSeries ℚ) = 1 + X) :
    ∃ (s : PowerSeries ℚ) (c : ℕ → ℤ[T;T⁻¹]), IsCyclotomicExpansion q s c ∧
      (∀ n : ℕ, (1 - T 1) * (c n * ∏ i ∈ Finset.range n, (T 1 ^ (i + 1) - 1)) =
        T n * ∏ i ∈ Finset.range (n + 1), (1 - T 1 ^ (n + i + 1))) ∧
      coeff 0 s = 1 ∧ coeff 1 s = -6 ∧ coeff 2 s = 45 := by
  obtain ⟨s, c, h, hc, h0, h1, h2⟩ := exists_isCyclotomicExpansion_terms q hq (fun n => n) rfl
  exact ⟨s, c, h, hc, h0, h1, h2.trans (by norm_num)⟩

/-- The source's infinite example for the Brieskorn sphere `Σ(2,3,7)`: the `n`-th term is
`q ^ (-n (n + 2)) (1 - q ^ (n + 1)) ⋯ (1 - q ^ (2 n + 1)) / (1 - q)`, and the series begins with
`1 - 6 (q - 1) + 69 (q - 1)²`. -/
theorem isCyclotomicExpansion_brieskornSphere (q : (PowerSeries ℚ)ˣ)
    (hq : (q : PowerSeries ℚ) = 1 + X) :
    ∃ (s : PowerSeries ℚ) (c : ℕ → ℤ[T;T⁻¹]), IsCyclotomicExpansion q s c ∧
      (∀ n : ℕ, (1 - T 1) * (c n * ∏ i ∈ Finset.range n, (T 1 ^ (i + 1) - 1)) =
        T (-(n * (n + 2))) * ∏ i ∈ Finset.range (n + 1), (1 - T 1 ^ (n + i + 1))) ∧
      coeff 0 s = 1 ∧ coeff 1 s = -6 ∧ coeff 2 s = 69 := by
  obtain ⟨s, c, h, hc, h0, h1, h2⟩ :=
    exists_isCyclotomicExpansion_terms q hq (fun n => -(n * (n + 2))) (by simp)
  exact ⟨s, c, h, hc, h0, h1, h2.trans (by norm_num)⟩

end Export.CyclotomicExpansionTest
