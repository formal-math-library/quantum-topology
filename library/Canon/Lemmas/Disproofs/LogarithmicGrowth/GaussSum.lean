/-
Sums of powers of a root of unity for the tree of rings.
-/
import Canon.Lemmas.Kashaev.Fourier
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Gauss sums for the tree of rings

Let `q` be a primitive root of unity of the order `2 r`.  The quadratic sums `∑ q ^ (d² + k d)` and
the sums `∑ t (b) q ^ (b c)`, with `t (b) = (1 - q ^ b) / (1 + q ^ b)` for `b` of the parity of
`r + 1`, over two periods, are computed here.
-/

namespace Disproofs

open Finset

section Period

variable {M : Type*} [AddCommMonoid M] {n : ℕ} {f : ℤ → M}

/-- A sum over a period does not see a translation. -/
theorem sum_range_translate (hf : Function.Periodic f (n : ℤ)) (k : ℤ) :
    ∑ i ∈ range n, f (i + k) = ∑ i ∈ range n, f i := by
  have step : ∀ k : ℤ, ∑ i ∈ range n, f (i + (k + 1)) = ∑ i ∈ range n, f (i + k) := fun k => by
    rw [← Kashaev.sum_range_periodic_succ n (fun x => f (x + k)) fun x => by
      change f (x + n + k) = f (x + k)
      rw [add_right_comm]
      exact hf _]
    exact sum_congr rfl fun i _ => congrArg f (by ring)
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step (-i - 1)]; simp

/-- A sum over a period does not see the sign of the argument. -/
theorem sum_range_neg (hf : Function.Periodic f (n : ℤ)) :
    ∑ i ∈ range n, f (-i) = ∑ i ∈ range n, f i := by
  rw [← sum_range_translate hf 1, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [← hf]
  congr 1
  have := mem_range.1 hi
  omega

end Period

variable {K : Type*} [Field K] {q : K} {r : ℕ}

theorem zpow_eq_one_iff (hq : IsPrimitiveRoot q (2 * r)) (n : ℤ) :
    q ^ n = 1 ↔ (2 * r : ℤ) ∣ n := by
  rw [hq.zpow_eq_one_iff_dvd]
  push_cast
  rfl

theorem zpow_order_eq_neg_one (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) :
    q ^ (r : ℤ) = -1 := by
  have h1 : q ^ (r : ℤ) * q ^ (r : ℤ) = 1 := by
    rw [← zpow_add₀ (hq.ne_zero (by omega)), zpow_eq_one_iff hq]
    exact ⟨1, by ring⟩
  refine (mul_self_eq_one_iff.1 h1).resolve_left fun h2 => ?_
  have := Int.le_of_dvd (by omega) ((zpow_eq_one_iff hq _).1 h2)
  omega

/-- The difference `q - q⁻¹` is not zero. -/
theorem zpow_sub_zpow_neg_ne_zero (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) :
    q ^ (1 : ℤ) - q ^ (-1 : ℤ) ≠ 0 := by
  intro h
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 : q ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add₀ h0]
    nth_rewrite 1 [sub_eq_zero.1 h]
    rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]
  have := Int.le_of_dvd (by norm_num) ((zpow_eq_one_iff hq _).1 h1)
  omega

/-- The sum of a power of `q` over two periods. -/
theorem sum_range_zpow (hq : IsPrimitiveRoot q (2 * r)) (t : ℤ) :
    ∑ i ∈ range (4 * r), q ^ (2 * t * i) = if (r : ℤ) ∣ t then 4 * (r : K) else 0 := by
  have h1 : q ^ (2 * t) = 1 ↔ (r : ℤ) ∣ t := by
    rw [zpow_eq_one_iff hq]
    exact Int.mul_dvd_mul_iff_left (by norm_num)
  simp only [zpow_mul q (2 * t), zpow_natCast]
  split_ifs with h
  · simp [h1.2 h]
  · have h2 : q ^ (2 * t) ≠ 1 := fun h' => h (h1.1 h')
    rw [geom_sum_eq h2, ← zpow_natCast, ← zpow_mul, (zpow_eq_one_iff hq _).2, sub_self, zero_div]
    exact ⟨4 * t, by push_cast; ring⟩

/-- A quadratic sum of powers of `q` over two periods. -/
def gaussSum (q : K) (r : ℕ) (k : ℤ) : K :=
  ∑ d ∈ range (4 * r), q ^ ((d : ℤ) * d + k * d)

theorem periodic_quadratic (hq : IsPrimitiveRoot q (2 * r)) (k : ℤ) :
    Function.Periodic (fun d : ℤ => q ^ (d * d + k * d)) ((4 * r : ℕ) : ℤ) := by
  intro d
  by_cases hr0 : r = 0
  · simp [hr0]
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  show q ^ ((d + (4 * r : ℕ)) * (d + (4 * r : ℕ)) + k * (d + (4 * r : ℕ))) = q ^ (d * d + k * d)
  rw [show (d + (4 * r : ℕ)) * (d + (4 * r : ℕ)) + k * (d + (4 * r : ℕ)) =
    d * d + k * d + 2 * r * (4 * d + 8 * r + 2 * k) by push_cast; ring, zpow_add₀ h0,
    (zpow_eq_one_iff hq _).2 ⟨_, rfl⟩, mul_one]

/-- The product of the quadratic sum of `q` and of that of `q⁻¹`. -/
theorem gaussSum_mul_gaussSum_inv (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) (k : ℤ) :
    gaussSum q r k * gaussSum q⁻¹ r k = if (2 : ℤ) ∣ r + k then 16 * (r : K) else 0 := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 : ∀ e : ℤ, gaussSum q r k * q⁻¹ ^ (e * e + k * e) =
      ∑ d ∈ range (4 * r), q ^ ((d : ℤ) * d + k * d) * q ^ (2 * (d : ℤ) * e) := by
    intro e
    rw [gaussSum, ← sum_range_translate (periodic_quadratic hq k) e, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [inv_zpow', ← zpow_add₀ h0, ← zpow_add₀ h0]
    congr 1
    ring
  have h2 : gaussSum q r k * gaussSum q⁻¹ r k = ∑ d ∈ range (4 * r),
      if (r : ℤ) ∣ d then q ^ ((d : ℤ) * d + k * d) * (4 * (r : K)) else 0 := by
    rw [show gaussSum q⁻¹ r k = ∑ e ∈ range (4 * r), q⁻¹ ^ ((e : ℤ) * e + k * e) from rfl, mul_sum,
      sum_congr rfl fun (e : ℕ) _ => h1 e, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, sum_range_zpow hq]
    split_ifs <;> simp
  have h3 : ∑ d ∈ range (4 * r), (if (r : ℤ) ∣ d then q ^ ((d : ℤ) * d + k * d) * (4 * (r : K))
      else 0) = ∑ j ∈ range 4, q ^ ((r : ℤ) * ((j : ℤ) * j * r + k * j)) * (4 * (r : K)) := by
    rw [← sum_filter]
    refine (sum_nbij (fun j => r * j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun d hd => ?_)
      fun j _ => ?_).symm
    · rw [mem_filter, mem_range]
      have := mem_range.1 hj
      exact ⟨by nlinarith, ⟨j, by push_cast; ring⟩⟩
    · exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · obtain ⟨hd1, hd2⟩ := mem_filter.1 (mem_coe.1 hd)
      obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.1 hd2
      refine ⟨j, mem_coe.2 (mem_range.2 ?_), hj.symm⟩
      have := mem_range.1 hd1
      by_contra h4
      nlinarith
    · congr 2
      push_cast
      ring
  rw [h2, h3]
  simp only [zpow_mul, zpow_order_eq_neg_one hr hq, sum_range_succ, sum_range_zero]
  split_ifs with h
  · have h4 : ∀ j : ℤ, (-1 : K) ^ (j * j * r + k * j) = 1 := fun j => by
      obtain ⟨l, hl⟩ := h
      refine Even.neg_one_zpow ?_
      have : Even (j * (j - 1)) := Int.even_mul_pred_self j
      obtain ⟨i, hi⟩ := this
      refine ⟨i * r + j * l, ?_⟩
      linear_combination (r : ℤ) * hi + j * hl
    simp only [h4]
    ring
  · have h5 : Odd ((r : ℤ) + k) := by
      rcases Int.even_or_odd ((r : ℤ) + k) with h5 | h5
      · exact absurd h5.two_dvd h
      · exact h5
    have e0 : (-1 : K) ^ (((0 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) * r + k * ((0 : ℕ) : ℤ)) = 1 := by simp
    have e1 : (-1 : K) ^ (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) * r + k * ((1 : ℕ) : ℤ)) = -1 :=
      Odd.neg_one_zpow (by simpa using h5)
    have e2 : (-1 : K) ^ (((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) * r + k * ((2 : ℕ) : ℤ)) = 1 :=
      Even.neg_one_zpow ⟨2 * r + k, by push_cast; ring⟩
    have e3 : (-1 : K) ^ (((3 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) * r + k * ((3 : ℕ) : ℤ)) = -1 := by
      obtain ⟨l, hl⟩ := h5
      refine Odd.neg_one_zpow ⟨3 * (r : ℤ) + 3 * l + 1, ?_⟩
      push_cast
      linear_combination 3 * hl
    rw [e0, e1, e2, e3]
    ring

theorem gaussSum_neg (hq : IsPrimitiveRoot q (2 * r)) (k : ℤ) :
    gaussSum q r (-k) = gaussSum q r k := by
  unfold gaussSum
  rw [← sum_range_neg (periodic_quadratic hq k)]
  refine sum_congr rfl fun d _ => congrArg (q ^ ·) ?_
  ring

theorem gaussSum_eq_mul_gaussSum_add_two (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) (k : ℤ) :
    gaussSum q r k = q ^ (k + 1) * gaussSum q r (k + 2) := by
  unfold gaussSum
  rw [← sum_range_translate (periodic_quadratic hq k) 1, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← zpow_add₀ (hq.ne_zero (by omega))]
  exact congrArg (q ^ ·) (by ring)

/-- The sum of a kink with the Kirby colour, seen from a ring with the colour `b - 1`. -/
def kinkSum (q : K) (r : ℕ) (b : ℤ) : K :=
  ∑ d ∈ range (4 * r), (q ^ (d : ℤ) - q ^ (-(d : ℤ))) * (q ^ (b * d) - q ^ (-(b * d))) *
    q ^ ((d : ℤ) * d - 1)

theorem kinkSum_eq (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) (b : ℤ) :
    kinkSum q r b = 2 * q ^ (-1 : ℤ) * (1 - q ^ b) * gaussSum q r (b + 1) := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 : kinkSum q r b = q ^ (-1 : ℤ) * (gaussSum q r (b + 1) - gaussSum q r (-(b - 1)) -
      gaussSum q r (b - 1) + gaussSum q r (-(b + 1))) := by
    simp only [kinkSum, gaussSum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    have e : ∀ k : ℤ, q ^ ((d : ℤ) * d + k * d) = q ^ ((d : ℤ) * d) * q ^ (k * d) := fun k =>
      zpow_add₀ h0 _ _
    rw [e, e, e, e, sub_eq_add_neg _ (1 : ℤ), zpow_add₀ h0 _ (-1),
      show (b + 1) * (d : ℤ) = b * d + d by ring, show -(b - 1) * (d : ℤ) = -(b * d) + d by ring,
      show (b - 1) * (d : ℤ) = b * d + -d by ring, show -(b + 1) * (d : ℤ) = -(b * d) + -d by ring,
      zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ h0, zpow_add₀ h0]
    ring
  have h2 := gaussSum_eq_mul_gaussSum_add_two hr hq (b - 1)
  rw [sub_add_cancel, show b - 1 + 2 = b + 1 by ring] at h2
  rw [h1, gaussSum_neg hq, gaussSum_neg hq, h2]
  ring

theorem kinkSum_mul_kinkSum_inv (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r)) (b : ℤ) :
    kinkSum q r b * kinkSum q⁻¹ r b =
      if (2 : ℤ) ∣ r + (b + 1) then 64 * r * ((1 - q ^ b) * (1 - q ^ (-b))) else 0 := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have h1 := gaussSum_mul_gaussSum_inv hr hq (b + 1)
  rw [kinkSum_eq hr hq, kinkSum_eq hr hq.inv]
  have h2 : q ^ (-1 : ℤ) * q⁻¹ ^ (-1 : ℤ) = 1 := by
    rw [inv_zpow', ← zpow_add₀ h0]
    simp
  rw [inv_zpow' _ b]
  split_ifs at h1 ⊢ with h
  · linear_combination 4 * (q ^ (-1 : ℤ) * q⁻¹ ^ (-1 : ℤ)) * (1 - q ^ b) * (1 - q ^ (-b)) * h1 +
      64 * r * (1 - q ^ b) * (1 - q ^ (-b)) * h2
  · linear_combination 4 * (q ^ (-1 : ℤ) * q⁻¹ ^ (-1 : ℤ)) * (1 - q ^ b) * (1 - q ^ (-b)) * h1

section Tangent

/-- The number `(1 - q ^ b) / (1 + q ^ b)` for `b` of the parity of `r + 1`, and zero for the other
`b`.  For `q = exp (πi / r)` it is `-i tan (π b / 2 r)`. -/
def tangent (q : K) (r : ℕ) (b : ℤ) : K :=
  if (2 : ℤ) ∣ r + (b + 1) then (1 - q ^ b) / (1 + q ^ b) else 0

variable (hr : 2 ≤ r) (hq : IsPrimitiveRoot q (2 * r))

include hr hq

theorem one_add_zpow_ne_zero {b : ℤ} (h : (2 : ℤ) ∣ r + (b + 1)) : 1 + q ^ b ≠ 0 := by
  intro h1
  have h2 : q ^ (b - r) = 1 := by
    rw [zpow_sub₀ (hq.ne_zero (by omega)), zpow_order_eq_neg_one hr hq,
      eq_neg_of_add_eq_zero_right h1]
    simp
  have := (zpow_eq_one_iff hq _).1 h2
  have h3 : (2 : ℤ) ∣ b - r := (Dvd.intro _ rfl).trans this
  omega

theorem tangent_mul (b : ℤ) :
    tangent q r b * (1 + q ^ b) = if (2 : ℤ) ∣ r + (b + 1) then 1 - q ^ b else 0 := by
  unfold tangent
  split_ifs with h
  · exact div_mul_cancel₀ _ (one_add_zpow_ne_zero hr hq h)
  · exact zero_mul _

theorem tangent_neg (b : ℤ) : tangent q r (-b) = -tangent q r b := by
  have h : (2 : ℤ) ∣ r + (-b + 1) ↔ (2 : ℤ) ∣ r + (b + 1) := by omega
  unfold tangent
  by_cases h2 : (2 : ℤ) ∣ r + (b + 1)
  · rw [if_pos h2, if_pos (h.2 h2), ← neg_div, div_eq_div_iff (one_add_zpow_ne_zero hr hq (h.2 h2))
      (one_add_zpow_ne_zero hr hq h2), zpow_neg]
    have h3 : q ^ b ≠ 0 := zpow_ne_zero _ (hq.ne_zero (by omega))
    field_simp
    ring
  · rw [if_neg h2, if_neg fun h' => h2 (h.1 h'), neg_zero]

theorem tangent_add (b : ℤ) : tangent q r (b + 2 * r) = tangent q r b := by
  have h : (2 : ℤ) ∣ r + (b + 2 * r + 1) ↔ (2 : ℤ) ∣ r + (b + 1) := by omega
  unfold tangent
  rw [if_congr h rfl rfl, zpow_add₀ (hq.ne_zero (by omega)), (zpow_eq_one_iff hq _).2 dvd_rfl,
    mul_one]

/-- The Fourier transform of `tangent` over two periods. -/
def tangentSum (q : K) (r : ℕ) (c : ℤ) : K :=
  ∑ b ∈ range (4 * r), tangent q r b * q ^ (b * c)

theorem periodic_tangent (c : ℤ) :
    Function.Periodic (fun b : ℤ => tangent q r b * q ^ (b * c)) ((4 * r : ℕ) : ℤ) := by
  intro b
  change tangent q r (b + (4 * r : ℕ)) * q ^ ((b + (4 * r : ℕ)) * c) = tangent q r b * q ^ (b * c)
  rw [show b + ((4 * r : ℕ) : ℤ) = b + 2 * r + 2 * r by push_cast; ring, tangent_add hr hq,
    tangent_add hr hq, show (b + 2 * r + 2 * r) * c = b * c + 2 * r * (2 * c) by ring,
    zpow_add₀ (hq.ne_zero (by omega)), (zpow_eq_one_iff hq _).2 ⟨_, rfl⟩, mul_one]

theorem tangentSum_neg (c : ℤ) : tangentSum q r (-c) = -tangentSum q r c := by
  unfold tangentSum
  rw [← sum_range_neg (periodic_tangent hr hq c), ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [tangent_neg hr hq, show (b : ℤ) * -c = -(b : ℤ) * c by ring]
  ring

theorem tangentSum_zero [CharZero K] : tangentSum q r 0 = 0 := by
  have h := tangentSum_neg hr hq 0
  rw [neg_zero] at h
  exact self_eq_neg.1 h

/-- The sum of the powers `q ^ (b c)` over the `b` of the parity of `r + 1` in two periods. -/
theorem sum_parity [CharZero K] (c : ℤ) (hc : c = 0 ∨ ¬ (r : ℤ) ∣ c) :
    ∑ b ∈ range (4 * r), (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * c) else 0) =
      if c = 0 then 2 * (r : K) else 0 := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have hper : Function.Periodic (fun b : ℤ => if (2 : ℤ) ∣ r + (b + 1) then q ^ (b * c) else 0)
      ((4 * r : ℕ) : ℤ) := by
    intro b
    have h : (2 : ℤ) ∣ r + (b + (4 * r : ℕ) + 1) ↔ (2 : ℤ) ∣ r + (b + 1) := by omega
    change (if (2 : ℤ) ∣ r + (b + (4 * r : ℕ) + 1) then q ^ ((b + (4 * r : ℕ)) * c) else 0) = _
    rw [if_congr h rfl rfl, show (b + (4 * r : ℕ)) * c = b * c + 2 * r * (2 * c) by push_cast; ring,
      zpow_add₀ h0, (zpow_eq_one_iff hq _).2 ⟨_, rfl⟩, mul_one]
  rcases eq_or_ne c 0 with rfl | hc0
  · have h1 := sum_range_translate hper 1
    have h2 : ∑ b ∈ range (4 * r),
          (if (2 : ℤ) ∣ r + ((b : ℤ) + 1 + 1) then q ^ (((b : ℤ) + 1) * 0) else 0) +
        ∑ b ∈ range (4 * r), (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * 0) else 0) =
          4 * (r : K) := by
      rw [← sum_add_distrib]
      have h3 : ∀ b ∈ range (4 * r), ((if (2 : ℤ) ∣ r + ((b : ℤ) + 1 + 1) then
          q ^ (((b : ℤ) + 1) * 0) else 0) + if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * 0)
            else 0) = 1 := by
        intro b _
        simp only [mul_zero, zpow_zero]
        by_cases h : (2 : ℤ) ∣ r + ((b : ℤ) + 1)
        · rw [if_pos h, if_neg (by omega), zero_add]
        · rw [if_neg h, if_pos (by omega), add_zero]
      rw [sum_congr rfl h3]
      simp
    rw [h1] at h2
    rw [if_pos rfl]
    have h3 : (2 : K) ≠ 0 := two_ne_zero
    refine mul_left_cancel₀ h3 ?_
    linear_combination h2
  · have hrc : ¬ (r : ℤ) ∣ c := hc.resolve_left hc0
    rw [if_neg hc0]
    have h1 := sum_range_translate hper 2
    have h2 : ∑ b ∈ range (4 * r), (if (2 : ℤ) ∣ r + ((b : ℤ) + 2 + 1) then q ^ (((b : ℤ) + 2) * c)
        else 0) = q ^ (2 * c) * ∑ b ∈ range (4 * r),
          (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * c) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have h : (2 : ℤ) ∣ r + ((b : ℤ) + 2 + 1) ↔ (2 : ℤ) ∣ r + ((b : ℤ) + 1) := by omega
      rw [if_congr h rfl rfl, add_mul, add_comm ((b : ℤ) * c), zpow_add₀ h0, mul_ite, mul_zero]
    rw [h2] at h1
    have h3 : q ^ (2 * c) ≠ 1 := fun h => hrc
      (Int.dvd_of_mul_dvd_mul_left (by norm_num) ((zpow_eq_one_iff hq _).1 h))
    have h4 := sub_eq_zero.2 h1
    rw [← sub_one_mul, mul_eq_zero] at h4
    exact h4.resolve_left (sub_ne_zero.2 h3)

/-- The values of the Fourier transform of `tangent` in the first half of the period. -/
theorem tangentSum_eq [CharZero K] {c : ℕ} (hc : c + 1 < r) :
    tangentSum q r (c + 1) = (-1) ^ c * (2 * (r : K)) := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  have hstep : ∀ c : ℤ, tangentSum q r c + tangentSum q r (c + 1) =
      ∑ b ∈ range (4 * r), (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * c) else 0) -
        ∑ b ∈ range (4 * r),
          (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * (c + 1)) else 0) := by
    intro c
    unfold tangentSum
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    have h1 := tangent_mul hr hq b
    rw [mul_add, mul_one, zpow_add₀ h0]
    split_ifs at h1 ⊢ with h
    · linear_combination q ^ ((b : ℤ) * c) * h1
    · linear_combination q ^ ((b : ℤ) * c) * h1
  have hB : ∀ c : ℤ, 0 < c → c < r → ∑ b ∈ range (4 * r),
      (if (2 : ℤ) ∣ r + ((b : ℤ) + 1) then q ^ ((b : ℤ) * c) else 0) = 0 := by
    intro c h1 h2
    rw [sum_parity hr hq c (Or.inr fun h => (Int.le_of_dvd h1 h).not_gt h2), if_neg h1.ne']
  induction c with
  | zero =>
    have h1 := hstep 0
    rw [tangentSum_zero hr hq, sum_parity hr hq 0 (Or.inl rfl), if_pos rfl,
      hB (0 + 1) (by norm_num) (by omega)] at h1
    rw [Nat.cast_zero]
    linear_combination h1
  | succ c ih =>
    have h1 := hstep (c + 1)
    rw [ih (by omega), hB (c + 1) (by omega) (by omega), hB (c + 1 + 1) (by omega) (by omega)] at h1
    rw [pow_succ]
    push_cast
    linear_combination h1

/-- The double sum of `tangent` over two periods. -/
theorem sum_tangent_mul_tangent [CharZero K] :
    ∑ b ∈ range (4 * r), ∑ c ∈ range (4 * r), tangent q r b * tangent q r c *
        (q ^ ((b : ℤ) * c) - q ^ (-((b : ℤ) * c))) =
      16 * r * (-1) ^ r * ∑ c ∈ range r, tangent q r c := by
  have h0 := hq.ne_zero (by omega : 2 * r ≠ 0)
  -- the even function `h`
  set h : ℤ → K := fun c => tangent q r c * tangentSum q r c with hh
  have h1 : ∑ b ∈ range (4 * r), ∑ c ∈ range (4 * r), tangent q r b * tangent q r c *
      (q ^ ((b : ℤ) * c) - q ^ (-((b : ℤ) * c))) = 2 * ∑ c ∈ range (4 * r), h c := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have h2 := tangentSum_neg hr hq c
    have h3 : ∑ b ∈ range (4 * r), tangent q r b * tangent q r c *
        (q ^ ((b : ℤ) * c) - q ^ (-((b : ℤ) * c))) =
          tangent q r c * (tangentSum q r c - tangentSum q r (-c)) := by
      unfold tangentSum
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_neg]
      ring
    rw [h3, h2, hh]
    ring
  have hneg : ∀ c, h (-c) = h c := fun c => by
    simp only [hh, tangent_neg hr hq, tangentSum_neg hr hq, neg_mul_neg]
  have hper : ∀ c, h (c + 2 * r) = h c := fun c => by
    have h2 : tangentSum q r (c + 2 * r) = tangentSum q r c := by
      refine sum_congr rfl fun b _ => ?_
      rw [mul_add, zpow_add₀ h0, show (b : ℤ) * (2 * r) = 2 * r * b by ring,
        (zpow_eq_one_iff hq _).2 ⟨_, rfl⟩, mul_one]
    simp only [hh, tangent_add hr hq, h2]
  have ht0 : tangent q r 0 = 0 := by
    unfold tangent
    simp
  have hz : h 0 = 0 := by rw [hh]; simp only [ht0, zero_mul]
  have hr' : h r = 0 := by
    have h2 : tangent q r r = 0 := if_neg (by omega)
    rw [hh]
    simp only [h2, zero_mul]
  have hhalf : ∑ c ∈ range r, h (r + c) = ∑ c ∈ range r, h c := by
    have h2 := (sum_range_succ (fun c : ℕ => h c) r).symm.trans
      (sum_range_succ' (fun c : ℕ => h c) r)
    rw [hr', Nat.cast_zero, hz, add_zero, add_zero] at h2
    rw [h2, ← sum_range_reflect]
    refine sum_congr rfl fun c hc => ?_
    rw [← hneg, ← hper]
    congr 1
    have := mem_range.1 hc
    omega
  have hfour : ∑ c ∈ range (4 * r), h c = 4 * ∑ c ∈ range r, h c := by
    rw [show 4 * r = r + r + (r + r) by ring, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_add]
    have h2 : ∀ c : ℕ, h ((r + r + c : ℕ) : ℤ) = h c := fun c => by
      rw [← hper c]
      congr 1
      push_cast
      ring
    simp only [h2]
    simp only [Nat.cast_add, hhalf]
    ring
  have hval : ∑ c ∈ range r, h c = 2 * r * (-1) ^ r * ∑ c ∈ range r, tangent q r c := by
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rcases c with _ | c
    · rw [Nat.cast_zero, hz, ht0, mul_zero]
    · have h2 := tangentSum_eq hr hq (mem_range.1 hc)
      simp only [hh]
      push_cast
      rw [h2]
      by_cases h3 : (2 : ℤ) ∣ r + ((c : ℤ) + 1 + 1)
      · have h4 : (-1 : K) ^ c = (-1) ^ r := neg_one_pow_congr (by
          rw [Nat.even_iff, Nat.even_iff]
          omega)
        rw [h4]
        ring
      · rw [tangent, if_neg h3, zero_mul, mul_zero]
  rw [h1, hfour, hval]
  ring

end Tangent

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
