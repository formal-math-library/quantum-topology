import Canon.GukovManolescu.Expansion
import Canon.Lemmas.GukovManolescu.FiniteSeries

/-!
# The growth of a series killed by an operator

A series in powers of `x^{1/2}`, odd under `x ↦ x⁻¹`, that a nonzero operator of the quantum torus
kills, has at `x^{k/2}` only exponents of `q` above `-C (k² + 1)`, for a constant `C`.

## Main results

* `Disproofs.GukovManolescu.exists_growth`

Lemma-level file: no notion of the library is defined here.
-/

open scoped LaurentPolynomial
open Polynomial _root_.GukovManolescu

noncomputable section

namespace Disproofs.GukovManolescu

/-- The coefficients of a Laurent polynomial in `T` read as a series. -/
theorem coeff_halfPowerSeries (p : ℚ[T;T⁻¹]) (k : ℤ) :
    (halfPowerSeries p).coeff ((k : ℚ) / 2) = p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m a =>
    have h1 : (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k = if m = k then a else 0 := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_apply
    rw [h1, halfPowerSeries_C_mul_T]
    split_ifs with h
    · rw [h, HahnSeries.coeff_single_same]
    · refine HahnSeries.coeff_single_of_ne fun e => h ?_
      exact_mod_cast ((div_left_inj' two_ne_zero).1 e).symm

/-- A Laurent polynomial other than `0` is a series other than `0`. -/
theorem halfPowerSeries_ne_zero {p : ℚ[T;T⁻¹]} (hp : p ≠ 0) : halfPowerSeries p ≠ 0 := fun h =>
  hp (by
    ext k
    rw [← coeff_halfPowerSeries, h]
    rfl)

/-- An exponent of a product is the sum of two exponents. -/
theorem exists_of_coeff_mul_ne_zero {f g : HahnSeries ℚ ℚ} {e : ℚ} (h : (f * g).coeff e ≠ 0) :
    ∃ a b, a + b = e ∧ f.coeff a ≠ 0 ∧ g.coeff b ≠ 0 := by
  rw [HahnSeries.coeff_mul] at h
  obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hp
  exact ⟨p.1, p.2, hp.2.2, hp.1, hp.2.1⟩

/-- The factor by which an operator of the quantum torus multiplies a coefficient. -/
def operatorCoeff (α : Polynomial (Polynomial ℚ[T;T⁻¹])) (i : ℕ) (m : ℤ) : HahnSeries ℚ ℚ :=
  ∑ j ∈ Finset.range (α.natDegree + 1),
    halfPowerSeries ((α.coeff j).coeff i) * HahnSeries.single ((j : ℚ) * m / 2) (1 : ℚ)

/-- The action of an operator, ordered by powers of `x`. -/
theorem exists_operatorAction_eq (α : Polynomial (Polynomial ℚ[T;T⁻¹])) :
    ∃ I : ℕ, (∀ i j, I ≤ i → (α.coeff j).coeff i = 0) ∧ ∀ (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ),
      operatorAction α φ k =
        ∑ i ∈ Finset.range I, operatorCoeff α i (k - 2 * i) * φ (k - 2 * i) := by
  set I := α.support.sup (fun j => (α.coeff j).natDegree) + 1 with hI
  have hdeg : ∀ j, (α.coeff j).natDegree < I := fun j => by
    by_cases hj : α.coeff j = 0
    · rw [hj, natDegree_zero]
      exact Nat.succ_pos _
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (α.coeff j).natDegree)
        (mem_support_iff.2 hj))
  refine ⟨I, fun i j hi => coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_le hi), fun φ k => ?_⟩
  rw [operatorAction, sum_over_range _ fun j => by simp]
  simp only [operatorCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_over_range' _ (fun i => by simp) I (hdeg j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rfl

/-- Multiplication by a power of `q` moves the exponents. -/
theorem coeff_mul_single_one (f : HahnSeries ℚ ℚ) (b e : ℚ) :
    (f * HahnSeries.single b (1 : ℚ)).coeff e = f.coeff (e - b) := by
  rw [HahnSeries.coeff_mul_single, mul_one]

/-- The coefficients of the factor of an operator. -/
theorem coeff_operatorCoeff (α : Polynomial (Polynomial ℚ[T;T⁻¹])) (i : ℕ) (m : ℤ) (e : ℚ) :
    (operatorCoeff α i m).coeff e = ∑ j ∈ Finset.range (α.natDegree + 1),
      (halfPowerSeries ((α.coeff j).coeff i)).coeff (e - j * m / 2) := by
  rw [operatorCoeff, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_single_one _ _ _

/-- One step of the recursion: the exponents of `φ m` are bounded by those of the earlier ones. -/
theorem le_of_recursion {B : ℕ → ℤ → HahnSeries ℚ ℚ} {φ : ℤ → HahnSeries ℚ ℚ} {I i₀ m : ℕ}
    {K c b : ℚ} (hI : i₀ < I) (hm : 2 * I ≤ m)
    (hrec : ∀ k : ℤ, ∑ i ∈ Finset.range I, B i (k - 2 * i) * φ (k - 2 * i) = 0)
    (hlow : ∀ i m, 0 ≤ m → ∀ e, (B i m).coeff e ≠ 0 → -K ≤ e)
    (hzero : ∀ i < i₀, ∀ m, B i m = 0) {e₀ : ℚ} (he₀ : e₀ ≤ c) (hlead : (B i₀ m).coeff e₀ ≠ 0)
    (ih : ∀ m' : ℕ, m' + 2 ≤ m → ∀ e, (φ m').coeff e ≠ 0 → b ≤ e) {e : ℚ}
    (he : (φ m).coeff e ≠ 0) : b - K - c ≤ e := by
  have hBne : B i₀ m ≠ 0 := fun h0 => hlead (by rw [h0]; rfl)
  have hφ : φ m ≠ 0 := fun h0 => he (by rw [h0]; rfl)
  have hord := HahnSeries.order_mul hBne hφ
  have hBle := HahnSeries.order_le_of_coeff_ne_zero hlead
  have hφle := HahnSeries.order_le_of_coeff_ne_zero he
  set x := (B i₀ m * φ m).order with hx
  have hxne : (B i₀ m * φ m).coeff x ≠ 0 := fun h0 =>
    mul_ne_zero hBne hφ (HahnSeries.coeff_order_eq_zero.1 h0)
  -- another term with the same exponent
  obtain ⟨i, hiI, hii₀, hi⟩ : ∃ i ∈ Finset.range I, i ≠ i₀ ∧ (B i
      ((m + 2 * i₀ : ℤ) - 2 * i) * φ ((m + 2 * i₀ : ℤ) - 2 * i)).coeff x ≠ 0 := by
    by_contra hcon
    have h1 := congrArg (fun f => HahnSeries.coeff f x) (hrec (m + 2 * i₀))
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h1
    rw [Finset.sum_eq_single i₀, add_sub_cancel_right] at h1
    · exact hxne h1
    · intro i hi hne
      by_contra hc
      exact hcon ⟨i, hi, hne, hc⟩
    · exact fun hi => absurd (Finset.mem_range.2 hI) hi
  have hlt : i₀ < i := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hi ?_) (Ne.symm hii₀)
    rw [hzero i hlt, zero_mul]
    rfl
  rw [Finset.mem_range] at hiI
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' + 2 * (i - i₀) = m := ⟨m - 2 * (i - i₀), by omega⟩
  rw [show (m + 2 * i₀ : ℤ) - 2 * i = (m' : ℤ) by omega] at hi
  obtain ⟨a, b', hab, ha, hb⟩ := exists_of_coeff_mul_ne_zero hi
  have h1 := hlow i m' (Nat.cast_nonneg m') a ha
  have h2 := ih m' (by omega) b' hb
  linarith

/-- A series with a recursion has exponents that grow at most quadratically. -/
theorem exists_growth_of_recursion {B : ℕ → ℤ → HahnSeries ℚ ℚ} {φ : ℤ → HahnSeries ℚ ℚ}
    {I i₀ N : ℕ} {K c : ℚ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hI : i₀ < I)
    (hrec : ∀ k : ℤ, ∑ i ∈ Finset.range I, B i (k - 2 * i) * φ (k - 2 * i) = 0)
    (hlow : ∀ i m, 0 ≤ m → ∀ e, (B i m).coeff e ≠ 0 → -K ≤ e)
    (hzero : ∀ i < i₀, ∀ m, B i m = 0)
    (hlead : ∀ m : ℕ, N ≤ m → ∃ e ≤ c * (m + 1), (B i₀ m).coeff e ≠ 0) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (m : ℕ) (e : ℚ), (φ m).coeff e ≠ 0 → -(C * (m ^ 2 + 1)) ≤ e := by
  set M := N + 2 * I + 2 with hM
  set A : ℚ := ∑ m ∈ Finset.range M, |(φ m).order| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmain : ∀ (m : ℕ) (e : ℚ), (φ m).coeff e ≠ 0 → -(A + (K + 2 * c) * m ^ 2) ≤ e := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro e he
    rcases lt_or_ge m M with hm | hm
    · have h1 := Finset.single_le_sum (f := fun m : ℕ => |(φ m).order|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hm)
      have h2 := neg_abs_le (φ m).order
      have h3 := HahnSeries.order_le_of_coeff_ne_zero he
      have h4 : 0 ≤ (K + 2 * c) * (m : ℚ) ^ 2 := by positivity
      linarith
    · obtain ⟨e₀, he₀, hl⟩ := hlead m (by omega)
      have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      refine le_trans ?_ (le_of_recursion (b := -(A + (K + 2 * c) * (m - 2) ^ 2)) hI (by omega)
        hrec hlow hzero he₀ hl (fun m' hm' e he => le_trans ?_ (ih m' (by omega) e he)) he)
      · nlinarith [mul_nonneg hK (sub_nonneg.2 hm2), mul_nonneg hc (sub_nonneg.2 hm2)]
      · have h3 : (m' : ℚ) ≤ m - 2 := by
          have : ((m' + 2 : ℕ) : ℚ) ≤ m := by exact_mod_cast hm'
          push_cast at this
          linarith
        have h4 : (m' : ℚ) ^ 2 ≤ (m - 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m') h3 2
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ K + 2 * c by positivity)
        linarith
  refine ⟨A + (K + 2 * c), by positivity, fun m e he => le_trans ?_ (hmain m e he)⟩
  have h1 : 0 ≤ A * (m : ℚ) ^ 2 := by positivity
  nlinarith

/-- The exponents of the coefficients of an operator are bounded below. -/
theorem exists_le_of_coeff_operator (α : Polynomial (Polynomial ℚ[T;T⁻¹])) :
    ∃ K : ℚ, 0 ≤ K ∧ ∀ i j e, (halfPowerSeries ((α.coeff j).coeff i)).coeff e ≠ 0 → -K ≤ e := by
  obtain ⟨I, hI, -⟩ := exists_operatorAction_eq α
  refine ⟨∑ j ∈ Finset.range (α.natDegree + 1), ∑ i ∈ Finset.range I,
    |(halfPowerSeries ((α.coeff j).coeff i)).order|,
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _, fun i j e he => ?_⟩
  have hne : (α.coeff j).coeff i ≠ 0 := fun h0 => he (by rw [h0, map_zero]; rfl)
  have hi : i ∈ Finset.range I := Finset.mem_range.2 (not_le.1 fun hi => hne (hI i j hi))
  have hj : j ∈ Finset.range (α.natDegree + 1) := by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero fun h0 => hne ?_))
    rw [h0, coeff_zero]
  have h1 := HahnSeries.order_le_of_coeff_ne_zero he
  have h2 := Finset.single_le_sum (f := fun i => |(halfPowerSeries ((α.coeff j).coeff i)).order|)
    (fun _ _ => abs_nonneg _) hi
  have h3 := Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range I,
    |(halfPowerSeries ((α.coeff j).coeff i)).order|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hj
  have h4 := neg_abs_le (halfPowerSeries ((α.coeff j).coeff i)).order
  linarith

/-- **A series killed by an operator has exponents that grow at most quadratically.** -/
theorem exists_growth {α : Polynomial (Polynomial ℚ[T;T⁻¹])} (hα : α ≠ 0)
    {φ : ℤ → HahnSeries ℚ ℚ} (hodd : ∀ k, φ (-k) = -φ k) (h : ∀ k, operatorAction α φ k = 0) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e := by
  classical
  obtain ⟨I, hI, hact⟩ := exists_operatorAction_eq α
  obtain ⟨K, hK0, hK⟩ := exists_le_of_coeff_operator α
  have hex : ∃ i, ∃ j, (α.coeff j).coeff i ≠ 0 := by
    by_contra hcon
    refine hα (Polynomial.ext fun j => Polynomial.ext fun i => ?_)
    by_contra hij
    exact hcon ⟨i, j, hij⟩
  obtain ⟨i₀, hex₀, hi₀⟩ := Nat.findX hex
  obtain ⟨j₀, hj₀, hj₀'⟩ := Nat.findX hex₀
  set a₀ := (halfPowerSeries ((α.coeff j₀).coeff i₀)).order with ha₀
  have hne₀ : (halfPowerSeries ((α.coeff j₀).coeff i₀)).coeff a₀ ≠ 0 := fun h0 =>
    halfPowerSeries_ne_zero hj₀ (HahnSeries.coeff_order_eq_zero.1 h0)
  have haK := hK i₀ j₀ a₀ hne₀
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (a₀ + K))
  have hmain : ∃ C : ℚ, 0 ≤ C ∧ ∀ (m : ℕ) (e : ℚ), (φ m).coeff e ≠ 0 → -(C * (m ^ 2 + 1)) ≤ e := by
    refine exists_growth_of_recursion (B := operatorCoeff α) (I := I) (i₀ := i₀) (N := N) (K := K)
      (c := |a₀| + j₀) hK0 (by positivity) (not_le.1 fun hle => hj₀ (hI i₀ j₀ hle))
      (fun k => (hact φ k).symm.trans (h k)) (fun i m hm e he => ?_) (fun i hi m => ?_)
      fun m hm => ⟨a₀ + j₀ * m / 2, ?_, ?_⟩
    · rw [coeff_operatorCoeff] at he
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      have h1 := hK i j _ hj
      have h2 : (0 : ℚ) ≤ m := by exact_mod_cast hm
      have h3 : (0 : ℚ) ≤ j * m / 2 := by positivity
      linarith
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [not_not.1 fun hc => hi₀ i hi ⟨j, hc⟩, map_zero, zero_mul]
    · have h1 : (0 : ℚ) ≤ |a₀| * m := by positivity
      have h2 : (0 : ℚ) ≤ j₀ * m := by positivity
      nlinarith [le_abs_self a₀, Nat.cast_nonneg (α := ℚ) j₀]
    · have hm' : 2 * (a₀ + K) < (m : ℚ) := hN.trans_le (by exact_mod_cast hm)
      rw [coeff_operatorCoeff, Finset.sum_eq_single j₀]
      · rwa [Int.cast_natCast, add_sub_cancel_right]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [not_not.1 (hj₀' j hlt), map_zero]
          rfl
        · by_contra hc
          have h1 := hK i₀ j _ hc
          have h2 : (j₀ : ℚ) + 1 ≤ j := by exact_mod_cast hgt
          rw [Int.cast_natCast] at h1
          nlinarith
      · intro hj
        refine absurd (Finset.mem_range.2 (Nat.lt_succ_of_le
          (le_natDegree_of_ne_zero fun h0 => hj₀ ?_))) hj
        rw [h0, coeff_zero]
  obtain ⟨C, hC, hmain⟩ := hmain
  refine ⟨C, hC, fun k e he => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hmain m e he
  · rw [hodd, HahnSeries.coeff_neg, neg_ne_zero] at he
    have := hmain m e he
    push_cast
    rwa [neg_sq]

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
