/-
The coloured weights of one oriented crossing.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Mathlib.Tactic.LinearCombination

/-!
# The weight of an oriented crossing

Orient the two strands of a crossing, the under one of colour `i` and the over one of colour `j`.
The states of the four arcs are the out counts at their tails: `u` and `v` arrive, `x` and `y`
leave, with `u + v = x + y` and the transfer `k = x - u = v - y` not negative.  With `z = i - x`
and `w = j - v` the weight is

`A ^ (i j - 2 E) η ^ (2 k) (q)_{u + k} (q)_{w + k} / ((q)_k (q)_u (q)_w)`

where `E = z w + u y` at one kind of crossing and `E = z y + w u` at the other.

## Main definitions

* `Diagram.PD.qUnit`, `Diagram.PD.qBracket`: `(q)_n` as a unit, and `1 - q ^ n`.
* `Diagram.PD.crossingValue`, `Diagram.PD.crossingKernel`: the weight.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

/-- `(q)_n` as a unit of the power series. -/
noncomputable def qUnitSeries (n : ℕ) : (PowerSeries ℤ)ˣ where
  val := qPochhammerSelf X n
  inv := invOfUnit (qPochhammerSelf X n) 1
  val_inv := qPochhammerSelf_X_mul_invOfUnit n
  inv_val := by rw [mul_comm]; exact qPochhammerSelf_X_mul_invOfUnit n

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- `(q)_n` as a unit of a ring with a homomorphism from the power series in `q`. -/
noncomputable def qUnit (n : ℕ) : Rˣ :=
  Units.map φ.toMonoidHom (qUnitSeries n)

/-- The factor `1 - q ^ n`. -/
noncomputable def qBracket (n : ℕ) : R :=
  φ (1 - X ^ n)

/-- The monomial `A ^ e * η ^ f`. -/
def monomialAt (e f : ℤ) : R :=
  ((A ^ e * η ^ f : Rˣ) : R)

/-- The exponent of `A` in the weight of a crossing with arrivals `u`, transfer `k`, `w` and `z`
strands not leaving or arriving, and `y` leaving on the over strand. -/
def crossingExponent (pos : Bool) (u k w y z : ℤ) : ℤ :=
  (u + k + z) * (w + k + y) - 2 * cond pos (z * w + u * y) (z * y + w * u)

/-- The quotient `(q)_{u + k} (q)_{w + k} / ((q)_k (q)_u (q)_w)`. -/
noncomputable def crossingRatio (u k w : ℕ) : R :=
  (qUnit φ (u + k) * qUnit φ (w + k) * (qUnit φ k * qUnit φ u * qUnit φ w)⁻¹ : Rˣ)

/-- The weight of a crossing, in the numbers `u`, `k`, `w`, `y`, `z`. -/
noncomputable def crossingValue (pos : Bool) (u k w y z : ℕ) : R :=
  monomialAt η A (crossingExponent pos u k w y z) (2 * k) * crossingRatio φ u k w

/-- The weight of a crossing of an under strand of colour `i` with an over strand of colour `j`
for the out counts `u`, `v` of the arriving and `x`, `y` of the leaving arcs. -/
noncomputable def crossingKernel (pos : Bool) (i j u v x y : ℕ) : R :=
  if u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j then
    crossingValue η A φ pos u (x - u) (j - v) y (i - x)
  else 0

variable {η A φ}

/-- The monomial with both exponents zero is `1`. -/
theorem monomialAt_zero : monomialAt η A 0 0 = 1 := by simp [monomialAt]

/-- The monomials multiply by adding exponents. -/
theorem monomialAt_mul (e f e' f' : ℤ) :
    monomialAt η A e f * monomialAt η A e' f' = monomialAt η A (e + e') (f + f') := by
  simp only [monomialAt, ← Units.val_mul, zpow_add]
  rw [mul_mul_mul_comm]

/-- Two monomials in front of a factor combine into one. -/
theorem monomialAt_mul_assoc (e f e' f' : ℤ) (c : R) :
    monomialAt η A e f * (monomialAt η A e' f' * c) = monomialAt η A (e + e') (f + f') * c := by
  rw [← mul_assoc, monomialAt_mul]

/-- Products of monomials with equal sums of exponents are equal. -/
theorem monomialAt_mul_eq {e e' g g' : ℤ} (h : e + e' = g + g') :
    monomialAt η A e 0 * monomialAt η A e' 0 = monomialAt η A g 0 * monomialAt η A g' 0 := by
  rw [monomialAt_mul, monomialAt_mul, h]

/-- The factor `1 - q ^ 0` vanishes. -/
theorem qBracket_zero : qBracket φ 0 = 0 := by simp [qBracket]

/-- `1 - q ^ (n + 1)` is a unit. -/
theorem isUnit_qBracket_succ (n : ℕ) : IsUnit (qBracket φ (n + 1)) := by
  refine IsUnit.map φ (isUnit_iff_constantCoeff.2 ?_)
  simp

/-- `1 - q ^ n` as a combination of monomials, when `q` is `A ^ (-4)`. -/
theorem qBracket_eq (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℕ) :
    qBracket φ n = monomialAt η A 0 0 - monomialAt η A (-4 * (n : ℤ)) 0 := by
  simp [qBracket, monomialAt, hφ, zpow_mul, zpow_natCast]

/-- The empty product `(q)_0` is `1`. -/
theorem qUnit_zero : qUnit φ 0 = 1 := by
  ext
  simp [qUnit, qUnitSeries, qPochhammerSelf]

/-- `(q)_{n + 1}` is `(q)_n (1 - q ^ (n + 1))`. -/
theorem qUnit_succ (n : ℕ) :
    ((qUnit φ (n + 1) : Rˣ) : R) = (qUnit φ n : R) * qBracket φ (n + 1) := by
  simp [qUnit, qUnitSeries, qBracket, qPochhammerSelf, Finset.prod_Icc_succ_top]

/-- The inverse of `(q)_n` from that of `(q)_{n + 1}`. -/
theorem inv_qUnit_eq (n : ℕ) :
    (((qUnit φ n)⁻¹ : Rˣ) : R) = qBracket φ (n + 1) * (((qUnit φ (n + 1))⁻¹ : Rˣ) : R) := by
  refine (Units.mul_right_inj (qUnit φ n)).1 ?_
  rw [Units.mul_inv, ← mul_assoc, ← qUnit_succ, Units.mul_inv]

/-- Without transfer the quotient of `q`-factorials is `1`. -/
theorem crossingRatio_transfer_zero (u w : ℕ) : crossingRatio φ u 0 w = 1 := by
  simp [crossingRatio, qUnit_zero]

/-- The recursion of the quotient in `u`. -/
theorem crossingRatio_succ_left (u k w : ℕ) :
    crossingRatio φ (u + 1) k w * qBracket φ (u + 1) =
      crossingRatio φ u k w * qBracket φ (u + k + 1) := by
  simp only [crossingRatio, mul_inv, Units.val_mul, show u + 1 + k = u + k + 1 by omega, qUnit_succ]
  rw [inv_qUnit_eq u]
  ring

/-- The recursion of the quotient in `w`. -/
theorem crossingRatio_succ_right (u k w : ℕ) :
    crossingRatio φ u k (w + 1) * qBracket φ (w + 1) =
      crossingRatio φ u k w * qBracket φ (w + k + 1) := by
  simp only [crossingRatio, mul_inv, Units.val_mul, show w + 1 + k = w + k + 1 by omega, qUnit_succ]
  rw [inv_qUnit_eq w]
  ring

/-- One transfer more. -/
theorem crossingRatio_succ_transfer (u k w : ℕ) :
    crossingRatio φ u (k + 1) w * qBracket φ (k + 1) =
      crossingRatio φ u k w * (qBracket φ (u + k + 1) * qBracket φ (w + k + 1)) := by
  simp only [crossingRatio, mul_inv, Units.val_mul, show w + (k + 1) = w + k + 1 by omega,
    ← Nat.add_assoc, qUnit_succ]
  rw [inv_qUnit_eq k]
  ring

/-- One transfer less, one more strand passing on the over side. -/
theorem crossingRatio_shift_right (u k w : ℕ) :
    crossingRatio φ u k (w + 1) * (qBracket φ (w + 1) * qBracket φ (u + k + 1)) =
      crossingRatio φ u (k + 1) w * qBracket φ (k + 1) := by
  simp only [crossingRatio, mul_inv, Units.val_mul, show w + 1 + k = w + k + 1 by omega,
    show w + (k + 1) = w + k + 1 by omega, ← Nat.add_assoc, qUnit_succ]
  rw [inv_qUnit_eq w, inv_qUnit_eq k]
  ring

/-- The kernel in the variables `u`, `k`, `w`, `y`, `z` is the value. -/
theorem crossingKernel_of_eq (pos : Bool) {i j u v x y k w z : ℕ} (hx : x = u + k) (hv : v = y + k)
    (hi : i = x + z) (hj : j = v + w) :
    crossingKernel η A φ pos i j u v x y = crossingValue η A φ pos u k w y z := by
  subst hx hv hi hj
  rw [crossingKernel, if_pos (by omega), show u + k - u = k by omega,
    show y + k + w - (y + k) = w by omega, show u + k + z - (u + k) = z by omega]

/-- The kernel vanishes on counts violating conservation, a non-negative transfer or the colours.
-/
theorem crossingKernel_eq_zero (pos : Bool) {i j u v x y : ℕ}
    (h : ¬(u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j)) :
    crossingKernel η A φ pos i j u v x y = 0 := if_neg h

/-- Where a kernel does not vanish its numbers are sums of four. -/
theorem exists_of_crossingKernel_conditions {i j u v x y : ℕ}
    (h : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j) :
    ∃ k w z, x = u + k ∧ v = y + k ∧ i = x + z ∧ j = v + w :=
  ⟨x - u, j - v, i - x, by omega, by omega, by omega, by omega⟩

/-- One strand fewer on the under side passing. -/
theorem crossingKernel_lower_under (pos : Bool) (i j u v x y : ℕ) (h : x ≤ i) :
    crossingKernel η A φ pos i j u v x y =
      monomialAt η A (2 * cond pos ((j : ℤ) - v) y - j) 0 *
        crossingKernel η A φ pos (i + 1) j u v x y := by
  by_cases hC : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions hC
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (z := z + 1) pos rfl rfl (by omega) rfl, crossingValue, crossingValue,
      monomialAt_mul_assoc]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · rw [crossingKernel_eq_zero _ (by omega), crossingKernel_eq_zero _ (by omega), mul_zero]

/-- One more strand on the under side, leaving and arriving. -/
theorem crossingKernel_raise_under_both (pos : Bool) (i j u v x y : ℕ) :
    qBracket φ (u + 1) * crossingKernel η A φ pos (i + 1) j (u + 1) v (x + 1) y =
      monomialAt η A ((j : ℤ) - 2 * cond pos (y : ℤ) ((j : ℤ) - v)) 0 *
        (qBracket φ (x + 1) * crossingKernel η A φ pos i j u v x y) := by
  by_cases hC : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions hC
    rw [crossingKernel_of_eq (k := k) (w := w) (z := z) pos (by omega) rfl (by omega) rfl,
      crossingKernel_of_eq pos rfl rfl rfl rfl, crossingValue, crossingValue,
      mul_left_comm (qBracket φ (u + 1)), mul_comm (qBracket φ (u + 1)), crossingRatio_succ_left,
      mul_left_comm (qBracket φ (u + k + 1)), monomialAt_mul_assoc, mul_comm (qBracket φ _)]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · rw [crossingKernel_eq_zero _ (by omega), crossingKernel_eq_zero _ hC]
    ring

/-- A transfer from the arriving over strand. -/
theorem crossingKernel_transfer_under (pos : Bool) (i j u v x y : ℕ) (h : x < i) :
    qBracket φ (x + 1) * qBracket φ (j - v) * crossingKernel η A φ pos i j u v x y =
      monomialAt η A (-2 * cond pos (((i : ℤ) - x) + ((j : ℤ) - v) - 1) ((y : ℤ) + u)) (-2) *
        (qBracket φ (x + 1 - u) * crossingKernel η A φ pos i j u (v + 1) (x + 1) y) := by
  by_cases hC : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v < j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions
      (show u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j by omega)
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (k := k + 1) (w := w) (z := z) pos (by omega) (by omega) (by omega)
        (by omega), show y + k + (w + 1) - (y + k) = w + 1 by omega,
      show u + k + 1 - u = k + 1 by omega, crossingValue, crossingValue,
      mul_left_comm (qBracket φ (k + 1)), monomialAt_mul_assoc,
      mul_comm (qBracket φ (k + 1)), ← crossingRatio_shift_right]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · by_cases hB : u + v = x + y ∧ u = x + 1 ∧ v < j
    · rw [crossingKernel_eq_zero _ (by omega), show x + 1 - u = 0 by omega, qBracket_zero]
      ring
    by_cases hv : v < j
    · rw [crossingKernel_eq_zero _ (by omega), crossingKernel_eq_zero _ (by omega)]
      ring
    · rw [show j - v = 0 by omega, qBracket_zero, crossingKernel_eq_zero (v := v + 1) _ (by omega)]
      ring

/-- A transfer to the leaving over strand. -/
theorem crossingKernel_transfer_under' (pos : Bool) (i j u v x y : ℕ) (h : x < i) :
    qBracket φ (x + 1) * qBracket φ (j - y) * crossingKernel η A φ pos i j u v x (y + 1) =
      monomialAt η A (-2 * cond pos (((j : ℤ) - v) + u) (((i : ℤ) - x) + y)) (-2) *
        (qBracket φ (x + 1 - u) * crossingKernel η A φ pos i j u v (x + 1) y) := by
  by_cases hC : u + v = x + (y + 1) ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions hC
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (k := k + 1) (w := w) (z := z) pos (by omega) (by omega) (by omega) rfl,
      show y + 1 + k + w - y = w + k + 1 by omega, show u + k + 1 - u = k + 1 by omega,
      crossingValue, crossingValue, mul_left_comm (qBracket φ (k + 1)), monomialAt_mul_assoc,
      mul_comm (qBracket φ (k + 1)), crossingRatio_succ_transfer]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · by_cases hB : u + v = x + (y + 1) ∧ u = x + 1
    · rw [crossingKernel_eq_zero _ (by omega), show x + 1 - u = 0 by omega, qBracket_zero]
      ring
    · rw [crossingKernel_eq_zero _ (by omega), crossingKernel_eq_zero _ (by omega)]
      ring

/-- One strand fewer on the over side, arriving and not leaving. -/
theorem crossingKernel_lower_over (pos : Bool) (i j u v x y : ℕ) :
    qBracket φ (j + 1 - y) * crossingKernel η A φ pos i j u v x y =
      monomialAt η A (2 * cond pos ((i : ℤ) - x) u - i) 0 *
        (qBracket φ (j + 1 - v) * crossingKernel η A φ pos i (j + 1) u v x y) := by
  by_cases hC : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions hC
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (k := k) (w := w + 1) (z := z) pos rfl rfl rfl (by omega),
      show y + k + w + 1 - y = w + k + 1 by omega,
      show y + k + w + 1 - (y + k) = w + 1 by omega, crossingValue, crossingValue,
      mul_left_comm (qBracket φ (w + 1)), monomialAt_mul_assoc, mul_comm (qBracket φ (w + 1)),
      crossingRatio_succ_right, mul_left_comm (qBracket φ _), mul_comm (qBracket φ _)]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · rw [crossingKernel_eq_zero _ hC, mul_zero]
    by_cases hv : v ≤ j
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
    · rw [show j + 1 - v = 0 by omega, qBracket_zero]
      ring

/-- One strand fewer on the over side, passing. -/
theorem crossingKernel_lower_over_both (pos : Bool) (i j u v x y : ℕ) :
    crossingKernel η A φ pos i j u v x y =
      monomialAt η A (2 * cond pos (u : ℤ) ((i : ℤ) - x) - i) 0 *
        crossingKernel η A φ pos i (j + 1) u (v + 1) x (y + 1) := by
  by_cases hC : u + v = x + y ∧ u ≤ x ∧ x ≤ i ∧ v ≤ j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions hC
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (k := k) (w := w) (z := z) pos rfl (by omega) rfl (by omega),
      crossingValue, crossingValue, monomialAt_mul_assoc]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · rw [crossingKernel_eq_zero _ hC, crossingKernel_eq_zero _ (by omega), mul_zero]

/-- A transfer between the arriving under and over strands. -/
theorem crossingKernel_transfer_over (pos : Bool) (i j u v x y : ℕ) :
    qBracket φ (u + 1) * qBracket φ (j - v) * crossingKernel η A φ pos i j (u + 1) v x y =
      monomialAt η A (-2 * cond pos (((i : ℤ) - x) + y) ((u : ℤ) + ((j : ℤ) - v))) (-2) *
        (qBracket φ (x - u) * crossingKernel η A φ pos i j u (v + 1) x y) := by
  by_cases hC : u + 1 + v = x + y ∧ u + 1 ≤ x ∧ x ≤ i ∧ v < j
  · obtain ⟨k, w, z, rfl, rfl, rfl, rfl⟩ := exists_of_crossingKernel_conditions
      (show u + 1 + v = x + y ∧ u + 1 ≤ x ∧ x ≤ i ∧ v ≤ j by omega)
    obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [crossingKernel_of_eq pos rfl rfl rfl rfl,
      crossingKernel_of_eq (k := k + 1) (w := w) (z := z) pos (by omega) (by omega) rfl (by omega),
      show y + k + (w + 1) - (y + k) = w + 1 by omega, show u + 1 + k - u = k + 1 by omega,
      crossingValue, crossingValue, mul_left_comm (qBracket φ (k + 1)), monomialAt_mul_assoc,
      mul_comm (qBracket φ (k + 1)), ← crossingRatio_shift_right,
      show crossingRatio φ u k (w + 1) * (qBracket φ (w + 1) * qBracket φ (u + k + 1)) =
        crossingRatio φ (u + 1) k (w + 1) * (qBracket φ (u + 1) * qBracket φ (w + 1)) by
      linear_combination -qBracket φ (w + 1) * crossingRatio_succ_left (φ := φ) u k (w + 1)]
    push_cast
    cases pos <;> simp only [crossingExponent, cond_true, cond_false] <;> ring_nf
  · by_cases hB : u + 1 + v = x + y ∧ u = x ∧ v < j
    · rw [crossingKernel_eq_zero _ (by omega), show x - u = 0 by omega, qBracket_zero]
      ring
    by_cases hv : v < j
    · rw [crossingKernel_eq_zero _ (by omega), crossingKernel_eq_zero _ (by omega)]
      ring
    · rw [show j - v = 0 by omega, qBracket_zero, crossingKernel_eq_zero (v := v + 1) _ (by omega)]
      ring

/-- An under strand of colour `1` keeping its state. -/
theorem crossingKernel_one_left_same (pos : Bool) {b : ℕ} (hb : b ≤ 1) (l v c : ℕ) :
    crossingKernel η A φ pos 1 l b v b c =
      if v = c ∧ v ≤ l then
        monomialAt η A (cond (pos == decide (b = 0)) (2 * (v : ℤ) - l) (l - 2 * v)) 0 else 0 := by
  rw [crossingKernel]
  split_ifs with h h' h'
  · obtain ⟨rfl, hv⟩ := h'
    rw [crossingValue, Nat.sub_self, crossingRatio_transfer_zero, mul_one, Nat.cast_sub hb,
      Nat.cast_sub hv]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> cases pos <;>
      simp [crossingExponent] <;> ring_nf
  all_goals first | rfl | (exfalso; omega)

/-- An under strand of colour `1` receiving one transfer. -/
theorem crossingKernel_one_left_up (pos : Bool) (l v c : ℕ) :
    crossingKernel η A φ pos 1 l 0 v 1 c =
      if v = c + 1 ∧ v ≤ l then monomialAt η A l 2 * qBracket φ (l - v + 1) else 0 := by
  rw [crossingKernel]
  split_ifs with h h' h'
  · obtain ⟨rfl, hv⟩ := h'
    have hr : crossingRatio φ 0 1 (l - (c + 1)) = qBracket φ (l - (c + 1) + 1) := by
      simp only [crossingRatio, mul_inv, Units.val_mul, qUnit_succ, qUnit_zero, Nat.zero_add]
      have h1 := (qUnit φ 1).mul_inv
      have h0 := qUnit_succ (φ := φ) 0
      simp only [qUnit_zero, Units.val_one, one_mul, Nat.zero_add] at h0
      rw [h0] at h1
      have h2 := (qUnit φ (l - (c + 1))).mul_inv
      simp only [Units.val_one, inv_one, one_mul, mul_one] at h1 ⊢
      linear_combination qBracket φ (l - (c + 1) + 1) * (((qUnit φ (l - (c + 1)))⁻¹ : Rˣ) : R) *
        (qUnit φ (l - (c + 1)) : R) * h1 + qBracket φ (l - (c + 1) + 1) * h2
    rw [crossingValue, Nat.sub_zero, hr, Nat.sub_self, Nat.cast_sub hv]
    cases pos <;> simp [crossingExponent] <;> ring_nf
  all_goals first | rfl | (exfalso; omega)

/-- An under strand of colour `1` cannot lose its count at a crossing. -/
theorem crossingKernel_one_left_down (pos : Bool) (l v c : ℕ) :
    crossingKernel η A φ pos 1 l 1 v 0 c = 0 := by
  rw [crossingKernel, if_neg]
  omega

/-- An over strand of colour `1` keeping its state. -/
theorem crossingKernel_one_right_same (pos : Bool) {b : ℕ} (hb : b ≤ 1) (l u x : ℕ) :
    crossingKernel η A φ pos l 1 u b x b =
      if u = x ∧ x ≤ l then
        monomialAt η A (cond (pos == decide (b = 0)) (2 * (u : ℤ) - l) (l - 2 * u)) 0 else 0 := by
  rw [crossingKernel]
  split_ifs with h h' h'
  · obtain ⟨rfl, hv⟩ := h'
    rw [crossingValue, Nat.sub_self, crossingRatio_transfer_zero, mul_one, Nat.cast_sub hb,
      Nat.cast_sub hv]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> cases pos <;>
      simp [crossingExponent] <;> ring_nf
  all_goals first | rfl | (exfalso; omega)

/-- An over strand of colour `1` giving one transfer. -/
theorem crossingKernel_one_right_down (pos : Bool) (l u x : ℕ) :
    crossingKernel η A φ pos l 1 u 1 x 0 =
      if x = u + 1 ∧ x ≤ l then monomialAt η A l 2 * qBracket φ (u + 1) else 0 := by
  rw [crossingKernel]
  split_ifs with h h' h'
  · obtain ⟨rfl, hv⟩ := h'
    have hr : crossingRatio φ u 1 0 = qBracket φ (u + 1) := by
      simp only [crossingRatio, mul_inv, Units.val_mul, qUnit_succ, qUnit_zero, Nat.zero_add]
      have h1 := (qUnit φ 1).mul_inv
      have h0 := qUnit_succ (φ := φ) 0
      simp only [qUnit_zero, Units.val_one, one_mul, Nat.zero_add] at h0
      rw [h0] at h1
      have h2 := (qUnit φ u).mul_inv
      simp only [Units.val_one, inv_one, one_mul, mul_one] at h1 ⊢
      linear_combination qBracket φ (u + 1) * (((qUnit φ u)⁻¹ : Rˣ) : R) *
        (qUnit φ u : R) * h1 + qBracket φ (u + 1) * h2
    rw [crossingValue, show u + 1 - u = 1 by omega, hr, Nat.sub_self, Nat.cast_sub hv]
    cases pos <;> simp [crossingExponent]
  all_goals first | rfl | (exfalso; omega)

/-- An over strand of colour `1` cannot gain a count at a crossing. -/
theorem crossingKernel_one_right_up (pos : Bool) (l u x : ℕ) :
    crossingKernel η A φ pos l 1 u 0 x 1 = 0 := by
  rw [crossingKernel, if_neg]
  omega

end PD

end Diagram
