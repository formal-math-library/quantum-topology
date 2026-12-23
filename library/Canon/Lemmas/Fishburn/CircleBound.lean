import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum

/-!
# Coefficient bounds from the values on a circle

A coefficient of a polynomial is bounded by the mean of the norms of its values at equally
spaced points of a circle. For `(1 + w) ^ i - 1` the norm on the circle drops away from the
positive point by a factor that its first two terms control, and the resulting sums over the
points are compared with `∑ 1 / (1 + (j / a) ^ 2) ≤ 1 + 2 a`.

* `Fishburn.coeff_mul_pow_le_sum_norm`: the bound on a coefficient.
* `Fishburn.norm_one_add_pow_sub_one_le`: the loss away from the positive point.
* `Fishburn.sum_exp_neg_one_sub_cos_le`, `Fishburn.sum_inv_one_add_sq_center_le`: the sums.
-/

namespace Fishburn

open Finset Polynomial Real

/-- `∑ 1 / (1 + (j / a) ^ 2) ≤ 1 + 2 a`. -/
theorem sum_range_inv_one_add_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ range n, (1 + ((j : ℝ) / a) ^ 2)⁻¹ ≤ 1 + 2 * a := by
  have key : ∀ n : ℕ, ∑ j ∈ range (n + 1), (1 + ((j : ℝ) / a) ^ 2)⁻¹ ≤
      1 + 2 * a - 2 * a ^ 2 / (a + n) := by
    intro n
    induction n with
    | zero =>
      have : 2 * a ^ 2 / a = 2 * a := by field_simp
      simp [this]
    | succ n ih =>
      have h1 : (1 + ((n + 1 : ℕ) : ℝ) ^ 2 / a ^ 2)⁻¹ ≤
          2 * a ^ 2 / ((a + n) * (a + n + 1)) := by
        rw [show 1 + ((n + 1 : ℕ) : ℝ) ^ 2 / a ^ 2 =
          (a ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) / a ^ 2 by field_simp, inv_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (a - n - 1)),
          mul_nonneg (sq_nonneg a) (show (0 : ℝ) ≤ a + n + 1 by positivity)]
      have h2 : 2 * a ^ 2 / (a + n) - 2 * a ^ 2 / (a + (n + 1 : ℕ)) =
          2 * a ^ 2 / ((a + n) * (a + n + 1)) := by
        push_cast
        field_simp
        ring
      rw [sum_range_succ, div_pow]
      linarith
  rcases n with _ | n
  · simp
    linarith
  · exact (key n).trans (sub_le_self _ (by positivity))

/-- `∑ 1 / (1 + ((m - μ) / a) ^ 2) ≤ 2 + 4 a` over natural numbers `m`, for any centre `μ`. -/
theorem sum_inv_one_add_sq_center_le {a : ℝ} (ha : 0 < a) (μ : ℝ) (s : Finset ℕ) :
    ∑ m ∈ s, (1 + (((m : ℝ) - μ) / a) ^ 2)⁻¹ ≤ 2 + 4 * a := by
  classical
  have key : ∀ t : Finset ℕ, ((∀ m ∈ t, μ ≤ m) ∨ ∀ m ∈ t, (m : ℝ) < μ) →
      ∑ m ∈ t, (1 + (((m : ℝ) - μ) / a) ^ 2)⁻¹ ≤ 1 + 2 * a := by
    intro t ht
    set φ : ℕ → ℕ := fun m => ⌊|(m : ℝ) - μ|⌋₊ with hφd
    have hφ : Set.InjOn φ t := by
      intro x hx y hy h
      have hx0 := Nat.floor_le (abs_nonneg ((x : ℝ) - μ))
      have hx1 := Nat.lt_floor_add_one |(x : ℝ) - μ|
      have hy0 := Nat.floor_le (abs_nonneg ((y : ℝ) - μ))
      have hy1 := Nat.lt_floor_add_one |(y : ℝ) - μ|
      have hc : ((φ x : ℕ) : ℝ) = φ y := by exact_mod_cast h
      simp only [hφd] at hc
      rcases ht with ht | ht
      · have ax := abs_of_nonneg (sub_nonneg.2 (ht x hx))
        have ay := abs_of_nonneg (sub_nonneg.2 (ht y hy))
        have l1 : ((x : ℤ) : ℝ) < ((y + 1 : ℤ) : ℝ) := by push_cast; linarith
        have l2 : ((y : ℤ) : ℝ) < ((x + 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at l1 l2
        omega
      · have ax := abs_of_neg (sub_neg.2 (ht x hx))
        have ay := abs_of_neg (sub_neg.2 (ht y hy))
        have l1 : ((x : ℤ) : ℝ) < ((y + 1 : ℤ) : ℝ) := by push_cast; linarith
        have l2 : ((y : ℤ) : ℝ) < ((x + 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [Int.cast_lt] at l1 l2
        omega
    refine le_trans (sum_le_sum (g := fun m => (1 + ((φ m : ℝ) / a) ^ 2)⁻¹) fun m _ => ?_) ?_
    · refine inv_anti₀ (by positivity) (add_le_add le_rfl ?_)
      rw [← sq_abs (((m : ℝ) - μ) / a), abs_div, abs_of_pos ha]
      gcongr
      exact Nat.floor_le (abs_nonneg _)
    · rw [← sum_image (g := φ) (f := fun j : ℕ => (1 + ((j : ℝ) / a) ^ 2)⁻¹) hφ]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_range_sup_succ _) fun j _ _ => ?_)
        (sum_range_inv_one_add_sq_le ha _)
      positivity
  rw [← sum_filter_add_sum_filter_not s fun m : ℕ => μ ≤ m]
  have h1 := key (s.filter fun m : ℕ => μ ≤ m) (Or.inl fun m hm => (mem_filter.1 hm).2)
  have h2 := key (s.filter fun m : ℕ => ¬μ ≤ m)
    (Or.inr fun m hm => lt_of_not_ge (mem_filter.1 hm).2)
  linarith

/-- A coefficient is at most the mean of the norms at equally spaced points of a circle. -/
theorem coeff_mul_pow_le_sum_norm (p : ℝ[X]) {M N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hp : p.natDegree < M) (hN : N < M) :
    M * (p.coeff N * r ^ N) ≤ ∑ k ∈ range M,
      ‖aeval ((r : ℂ) * Complex.exp (2 * π * Complex.I / M) ^ k) p‖ := by
  set ω := Complex.exp (2 * π * Complex.I / M)
  have hM : M ≠ 0 := by omega
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M hM
  have hω0 : ω ≠ 0 := hω.ne_zero hM
  have hnorm : ‖ω‖ = 1 := hω.norm'_eq_one hM
  have key : ∑ k ∈ range M, aeval ((r : ℂ) * ω ^ k) p / (ω ^ N) ^ k =
      ((M * (p.coeff N * r ^ N) : ℝ) : ℂ) := by
    have h1 : ∀ k ∈ range M, aeval ((r : ℂ) * ω ^ k) p / (ω ^ N) ^ k =
        ∑ j ∈ range M, (p.coeff j : ℂ) * (r : ℂ) ^ j * (ω ^ j / ω ^ N) ^ k := by
      intro k _
      rw [aeval_eq_sum_range' hp, Finset.sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.real_smul, mul_pow, div_pow, ← pow_mul ω k j, mul_comm k j, pow_mul]
      ring
    rw [sum_congr rfl h1, sum_comm, sum_eq_single_of_mem N (Finset.mem_range.2 hN)]
    · rw [div_self (pow_ne_zero _ hω0)]
      push_cast
      simp [mul_comm]
    · intro j hj hjN
      have hne : ω ^ j / ω ^ N ≠ 1 := fun h =>
        hjN (hω.pow_inj (Finset.mem_range.1 hj) hN ((div_eq_one_iff_eq (pow_ne_zero _ hω0)).1 h))
      rw [← Finset.mul_sum, geom_sum_eq hne, div_pow, ← pow_mul, ← pow_mul, mul_comm j,
        mul_comm N, pow_mul, pow_mul, hω.pow_eq_one]
      simp
  calc M * (p.coeff N * r ^ N) ≤ ‖((M * (p.coeff N * r ^ N) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]
        exact le_norm_self _
    _ ≤ ∑ k ∈ range M, ‖aeval ((r : ℂ) * ω ^ k) p / (ω ^ N) ^ k‖ := key ▸ norm_sum_le _ _
    _ = _ := by simp [hnorm]

/-- If `1 ≥ (1 + r) ^ i - 1` and `i ≥ 2`, then on the circle of radius `r` at the angle `θ`
the norm of `(1 + w) ^ i - 1` is at most `((1 + r) ^ i - 1) exp (-a b (1 - cos θ))`, with
`a = i r` and `b = (i choose 2) r ^ 2`. -/
theorem norm_one_add_pow_sub_one_le {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) {i : ℕ} (hi : 2 ≤ i)
    (hS : (1 + r) ^ i - 1 ≤ 1) :
    ‖(1 + (r : ℂ) * Complex.exp (θ * Complex.I)) ^ i - 1‖ ≤
      ((1 + r) ^ i - 1) * exp (-(i * r * (i.choose 2 * r ^ 2)) * (1 - cos θ)) := by
  set e := Complex.exp (θ * Complex.I) with he
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set a : ℝ := i * r with ha
  set b : ℝ := i.choose 2 * r ^ 2 with hb
  set S := (1 + r) ^ i - 1 with hSd
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hexp : ∀ {R : Type} [CommRing R] (x : R), (1 + x) ^ (k + 2) - 1 =
      ((k + 2 : ℕ) : R) * x + ((k + 2).choose 2 : R) * x ^ 2 +
        ∑ j ∈ range k, ((k + 2).choose (j + 3) : R) * x ^ (j + 3) := by
    intro R _ x
    rw [add_comm (1 : R), add_pow, sum_range_succ', sum_range_succ', sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_add,
      Nat.choose_one_right, pow_one, add_assoc, one_add_one_eq_two,
      show (1 : ℕ) + 2 = 3 from rfl]
    simp only [mul_comm (x ^ _)]
    ring
  set R := ∑ j ∈ range k, ((k + 2).choose (j + 3) : ℝ) * r ^ (j + 3)
  have hSeq : S = a + b + R := by rw [hSd, hexp r]
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hc0 : 0 ≤ 1 - cos θ := sub_nonneg.2 (cos_le_one θ)
  have hc2 : 1 - cos θ ≤ 2 := by linarith [neg_one_le_cos θ]
  have hrest : ‖∑ j ∈ range k, ((k + 2).choose (j + 3) : ℂ) * ((r : ℂ) * e) ^ (j + 3)‖ ≤ R :=
    norm_sum_le_of_le _ fun j _ => by simp [hne, abs_of_nonneg hr]
  have htwo : ‖((k + 2 : ℕ) : ℂ) * ((r : ℂ) * e) + ((k + 2).choose 2 : ℂ) * ((r : ℂ) * e) ^ 2‖
      ≤ a + b - a * b * (1 - cos θ) := by
    have h1 : ((k + 2 : ℕ) : ℂ) * ((r : ℂ) * e) + ((k + 2).choose 2 : ℂ) * ((r : ℂ) * e) ^ 2 =
        e * ((a : ℂ) + (b : ℂ) * e) := by
      rw [ha, hb]
      push_cast
      ring
    rw [h1, norm_mul, hne, one_mul]
    have hab1 : a + b ≤ 1 := by linarith
    have hsq : ‖(a : ℂ) + (b : ℂ) * e‖ ^ 2 = (a + b) ^ 2 - 2 * a * b * (1 - cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, he]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im,
        zero_mul, sub_zero, zero_add, add_zero]
      linear_combination b ^ 2 * sin_sq_add_cos_sq θ
    refine (abs_le_of_sq_le_sq' (by
      rw [hsq]
      nlinarith [mul_nonneg (mul_nonneg ha0 hb0) (mul_nonneg hc0 (sub_nonneg.2 hab1)),
        sq_nonneg (a * b * (1 - cos θ))]) ?_).2
    nlinarith [mul_nonneg ha0 hb0, mul_nonneg (mul_nonneg ha0 hb0) (sub_nonneg.2 hc2),
      mul_nonneg ha0 (sub_nonneg.2 hab1), mul_nonneg hb0 (sub_nonneg.2 hab1), sq_nonneg (a - b)]
  calc ‖(1 + (r : ℂ) * e) ^ (k + 2) - 1‖ ≤ a + b - a * b * (1 - cos θ) + R := by
        rw [hexp ((r : ℂ) * e)]
        exact (norm_add_le _ _).trans (add_le_add htwo hrest)
    _ ≤ S * (-(a * b) * (1 - cos θ) + 1) := by
        nlinarith [mul_nonneg (mul_nonneg ha0 hb0) hc0]
    _ ≤ S * exp (-(a * b) * (1 - cos θ)) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (hSeq ▸ by positivity)

/-- `∑ exp (-c (1 - cos (2 π k / M))) ≤ 2 + 4 M / √(8 c)` over `k < M`. -/
theorem sum_exp_neg_one_sub_cos_le {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M) :
    ∑ k ∈ range M, exp (-c * (1 - cos (2 * π * k / M))) ≤ 2 + 4 * M / √(8 * c) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set a := (M : ℝ) / √(8 * c) with ha
  have hs := sq_sqrt (show (0 : ℝ) ≤ 8 * c by positivity)
  have key : ∀ j : ℕ, 2 * j ≤ M →
      exp (-c * (1 - cos (2 * π * j / M))) ≤ (1 + ((j : ℝ) / a) ^ 2)⁻¹ := by
    intro j hj
    have hj' : 2 * (j : ℝ) ≤ M := by exact_mod_cast hj
    have hx : |2 * π * j / M| ≤ π := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hMR]
      nlinarith [mul_le_mul_of_nonneg_left hj' pi_pos.le]
    rw [neg_mul, exp_neg]
    refine inv_anti₀ (by positivity) (le_trans ?_ (add_one_le_exp _))
    rw [add_comm]
    refine add_le_add ?_ le_rfl
    calc ((j : ℝ) / a) ^ 2 = c * (2 / π ^ 2 * (2 * π * j / M) ^ 2) := by
          rw [ha, div_div_eq_mul_div, div_pow, mul_pow, hs]
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [cos_le_one_sub_mul_cos_sq hx]) hc.le
  have hhalf : ∀ k ∈ range M, exp (-c * (1 - cos (2 * π * k / M))) ≤
      (1 + ((k : ℝ) / a) ^ 2)⁻¹ + (1 + (((M - k : ℕ) : ℝ) / a) ^ 2)⁻¹ := by
    intro k hk
    have hk' : k < M := Finset.mem_range.1 hk
    rcases le_or_gt (2 * k) M with h | h
    · exact (key k h).trans (le_add_of_nonneg_right (by positivity))
    · have hcos : cos (2 * π * k / M) = cos (2 * π * ((M - k : ℕ) : ℝ) / M) := by
        rw [← cos_two_pi_sub, Nat.cast_sub hk'.le]
        congr 1
        field_simp
      rw [hcos]
      exact (key (M - k) (by omega)).trans (le_add_of_nonneg_left (by positivity))
  refine (sum_le_sum hhalf).trans ?_
  rw [sum_add_distrib]
  have h1 := sum_range_inv_one_add_sq_le (a := a) (by positivity) M
  have h2 : ∑ k ∈ range M, (1 + (((M - k : ℕ) : ℝ) / a) ^ 2)⁻¹ ≤ 1 + 2 * a := by
    rw [← sum_range_reflect]
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_))
      ((sum_le_sum_of_subset_of_nonneg (s := (range M).image Nat.succ) (t := range (M + 1))
        (by intro x hx; simp at hx ⊢; omega) fun j _ _ => by positivity).trans'
        (le_of_eq (sum_image fun x _ y _ h => Nat.succ_injective h).symm) |>.trans
        (sum_range_inv_one_add_sq_le (by positivity) (M + 1)))
    rw [Finset.mem_range] at hj
    rw [show M - (M - 1 - j) = j.succ by omega]
  rw [mul_div_assoc, ← ha]
  linarith

end Fishburn
