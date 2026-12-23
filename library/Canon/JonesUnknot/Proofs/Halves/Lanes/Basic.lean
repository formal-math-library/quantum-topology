/-
Many elements of a ring in one number.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Lanes

A long number can hold many elements of a small ring side by side, one in each lane, and an
operation on such numbers acts in all lanes at once.

* `RefinedNotions.Lanes`: such operations.
* `RefinedNotions.Lanes.Reads`: they are the operations of a given ring.
* `RefinedNotions.Lanes.binary`: the lanes of a ring of characteristic two.
-/

namespace RefinedNotions

/-- Operations on data of the type `E` that hold many elements of a ring side by side, where `x` is
a fixed element of the ring. -/
structure Lanes (E : Type) where
  /-- The number of lanes. -/
  width : ℕ
  /-- Zero in all lanes. -/
  zero : E
  /-- The sum. -/
  add : E → E → E
  /-- The negative. -/
  neg : E → E
  /-- The product with `x`. -/
  times : E → E
  /-- The elements of the first data in the lanes of the mask, and those of the second data in the
  other lanes. -/
  select : ℕ → E → E → E

namespace Lanes

variable {E : Type} (L : Lanes E)

/-- The data `a` hold the element `val a j` in the lane `j`, and these elements are selected by
masks. -/
def Selects {T : Type*} (val : E → ℕ → T) : Prop :=
  ∀ m a b, ∀ j < L.width, val (L.select m a b) j = if m.testBit j then val a j else val b j

/-- The data `a` hold the element `val a j` of the ring `S` in the lane `j`. -/
structure Reads {S : Type*} [CommRing S] (x : S) (val : E → ℕ → S) : Prop where
  zero : ∀ j < L.width, val L.zero j = 0
  add : ∀ a b, ∀ j < L.width, val (L.add a b) j = val a j + val b j
  neg : ∀ a, ∀ j < L.width, val (L.neg a) j = -val a j
  times : ∀ a, ∀ j < L.width, val (L.times a) j = x * val a j
  select : L.Selects val

/-- The lowest `N` bits of `a`. -/
def low (N a : ℕ) : ℕ := Nat.land a (Nat.sub (Nat.shiftLeft 1 N) 1)

/-- The bits of the lowest part of a number. -/
theorem testBit_low {N a i : ℕ} : (low N a).testBit i = (decide (i < N) && a.testBit i) := by
  change (a &&& (1 <<< N - 1)).testBit i = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]

/-- The lowest `N` bits of `a`, as the block `k`. -/
def place (N a k : ℕ) : ℕ := Nat.shiftLeft (low N a) (Nat.mul k N)

/-- The bits of a block. -/
theorem testBit_place {N a j : ℕ} (hj : j < N) (k k' : ℕ) :
    (place N a k).testBit (k' * N + j) = (decide (k = k') && a.testBit j) := by
  change (low N a <<< (k * N)).testBit _ = _
  rw [Nat.testBit_shiftLeft, testBit_low]
  rcases lt_trichotomy k k' with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : (k + d + 1) * N + j - k * N = d * N + N + j := by
      rw [show (k + d + 1) * N + j = k * N + (d * N + N + j) by ring, Nat.add_sub_cancel_left]
    rw [this, decide_eq_false (show ¬ d * N + N + j < N by omega), decide_eq_false h.ne]
    simp
  · simp [hj]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : ¬ (k' + d + 1) * N ≤ k' * N + j := by
      rw [show (k' + d + 1) * N = k' * N + (d * N + N) by ring]
      have := Nat.zero_le (d * N)
      omega
    rw [decide_eq_false h.ne', decide_eq_false this]
    simp

variable {N n : ℕ}

/-- A mask in each of `n` blocks. -/
def spread (N n m : ℕ) : ℕ := n.rec 0 fun k y => Nat.xor y (place N m k)

/-- The bits of a mask in each block. -/
theorem testBit_spread {m j k : ℕ} (hj : j < N) (hk : k < n) :
    (spread N n m).testBit (k * N + j) = m.testBit j := by
  have key : ∀ n, (spread N n m).testBit (k * N + j) =
      (decide (k < n) && m.testBit j) := fun n => by
    induction n with
    | zero => simp [spread]
    | succ n ih =>
      change (spread N n m ^^^ place N m n).testBit _ = _
      rw [Nat.testBit_xor, ih, testBit_place hj]
      rcases lt_trichotomy k n with h | rfl | h
      · simp [h, h.ne', h.trans n.lt_succ_self]
      · simp
      · simp [h.ne, h.not_gt, Nat.lt_succ_iff, h]
  rw [key, decide_eq_true hk, Bool.true_and]

/-- The bits of `a` in the lanes of the mask `m`, and those of `b` in the other lanes, in each of
`n` blocks. -/
def selectBits (N n m a b : ℕ) : ℕ := Nat.xor b (Nat.land (spread N n m) (Nat.xor a b))

/-- These bits are right. -/
theorem testBit_selectBits {m a b j k : ℕ} (hj : j < N) (hk : k < n) :
    (selectBits N n m a b).testBit (k * N + j) =
      if m.testBit j then a.testBit (k * N + j) else b.testBit (k * N + j) := by
  change (b ^^^ (spread N n m &&& (a ^^^ b))).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, testBit_spread hj hk]
  cases m.testBit j <;> cases a.testBit (k * N + j) <;> cases b.testBit (k * N + j) <;> rfl

/-- The last `r` of `n` blocks come before the others. -/
def turnBlocks (N n r a : ℕ) : ℕ :=
  Nat.xor (low (Nat.mul n N) (Nat.shiftLeft a (Nat.mul r N)))
    (low (Nat.mul r N) (Nat.shiftRight a (Nat.mul (Nat.sub n r) N)))

/-- The lanes of a ring of characteristic two in which `x ^ n = 1`: the block `k` tells whether
`x ^ k` occurs in an element. -/
def binary (N n : ℕ) : Lanes ℕ where
  width := N
  zero := 0
  add := Nat.xor
  neg := id
  times := turnBlocks N n 1
  select := selectBits N n

section Binary

variable {S : Type*} [CommRing S] {x : S}

/-- In characteristic two an exclusive sum of bits is a sum. -/
theorem ite_xor (h2 : (2 : S) = 0) (p q : Bool) (a : S) :
    (if (p ^^ q) = true then a else 0) =
      (if p = true then a else 0) + if q = true then a else 0 := by
  have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
  cases p <;> cases q <;> simp [this]

/-- If the last `r` of `n` blocks come before the others, an element is multiplied by `x ^ r`. -/
theorem sum_turnBlocks {r m : ℕ} (hx : x ^ (r + m) = 1) {j : ℕ} (hj : j < N) (a : ℕ) :
    (∑ k ∈ Finset.range (r + m),
      if (turnBlocks N (r + m) r a).testBit (k * N + j) then x ^ k else 0) =
        x ^ r * ∑ k ∈ Finset.range (r + m), if a.testBit (k * N + j) then x ^ k else 0 := by
  have hbit : ∀ k < r + m, (turnBlocks N (r + m) r a).testBit (k * N + j) =
      if k < r then a.testBit ((m + k) * N + j) else a.testBit ((k - r) * N + j) := fun k hk => by
    have h1 : ∀ {k l}, k < l → k * N + j < l * N := fun {k l} h =>
      calc k * N + j < k * N + N := by omega
        _ = (k + 1) * N := by ring
        _ ≤ _ := Nat.mul_le_mul_right N h
    change (low ((r + m) * N) (a <<< (r * N)) ^^^
      low (r * N) (a >>> ((r + m - r) * N))).testBit _ = _
    rw [Nat.testBit_xor, testBit_low, testBit_low, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      decide_eq_true (h1 hk), Bool.true_and, Nat.add_sub_cancel_left, ← add_assoc, ← add_mul]
    split_ifs with h
    · simp [h1 h, (h1 h).not_ge]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [add_mul, add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      simp
  rw [Finset.sum_congr rfl fun k hk => by rw [hbit k (Finset.mem_range.1 hk)],
    Finset.sum_range_add, add_comm r m, Finset.sum_range_add _ m r, mul_add, add_comm,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k hk => ?_)
  · rw [if_neg (show ¬ r + k < r by omega), Nat.add_sub_cancel_left, pow_add, mul_ite, mul_zero]
  · rw [if_pos (Finset.mem_range.1 hk), mul_ite, mul_zero, ← pow_add, ← add_assoc,
      pow_add _ (r + m), hx, one_mul]

/-- These are the operations of the ring. -/
theorem reads_binary (h2 : (2 : S) = 0) (hx : x ^ (n + 1) = 1) :
    (binary N (n + 1)).Reads x fun a j =>
      ∑ k ∈ Finset.range (n + 1), if a.testBit (k * N + j) then x ^ k else 0 where
  zero j _ := by simp [binary]
  add a b j _ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ite_xor h2, ← Nat.testBit_xor]
    rfl
  neg a j _ := by
    have h : ∀ a : S, a = -a := fun a =>
      eq_neg_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])
    exact h _
  times a j hj := by
    have := sum_turnBlocks (r := 1) (m := n) (by rwa [add_comm]) hj a
    rwa [pow_one, add_comm 1 n] at this
  select m a b j hj := by
    have hj : j < N := hj
    change ∑ k ∈ Finset.range (n + 1), (if (selectBits N (n + 1) m a b).testBit _ then x ^ k else 0)
      = _
    rw [Finset.sum_congr rfl fun k hk => by rw [testBit_selectBits hj (Finset.mem_range.1 hk)]]
    split_ifs <;> rfl

end Binary

end Lanes

end RefinedNotions
