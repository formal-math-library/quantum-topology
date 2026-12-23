/-
Blocks of lanes in one number.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic

/-!
# Blocks

A long number consists of blocks with one bit for each lane.  So it tells for each lane to which
blocks the lane belongs.

* `RefinedNotions.Lanes.copies`: copies of the first blocks.
* `RefinedNotions.Lanes.blocks`: the blocks to which a lane belongs.
-/

namespace RefinedNotions.Lanes

/-- `2 ^ k` copies of the lowest `w` bits of a number, one after the other. -/
def copies (w a : ℕ) : ℕ → ℕ
  | 0 => low w a
  | k + 1 => (fun y => y ||| y <<< (w <<< k)) (copies w a k)

/-- All bits of the first `n` blocks. -/
def full (N n : ℕ) : ℕ := 1 <<< (n * N) - 1

/-- The blocks of `N` bits in which the number `x` has the bit `j`. -/
def blocks (N j x : ℕ) : Set ℕ := fun u => x.testBit (u * N + j)

/-- The bits of the copies. -/
theorem testBit_copies {w a : ℕ} : ∀ {k i : ℕ},
    (copies w a k).testBit i = (decide (i < w <<< k) && a.testBit (i % w))
  | 0, i => by
    rw [copies, testBit_low, Nat.shiftLeft_zero]
    by_cases h : i < w
    · rw [Nat.mod_eq_of_lt h]
    · simp [h]
  | k + 1, i => by
    have h1 : w <<< (k + 1) = w <<< k + w <<< k := by
      simp only [Nat.shiftLeft_eq, pow_succ]
      ring
    rw [copies, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_copies, testBit_copies, h1]
    rcases lt_or_ge i (w <<< k) with h | h
    · simp [h, h.not_ge, h.trans_le (Nat.le_add_right _ _)]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left, Nat.shiftLeft_eq, Nat.mul_add_mod]
      simp

variable {N j u k x y : ℕ}

/-- The bit that tells whether a lane belongs to a block. -/
theorem mem_blocks : u ∈ blocks N j x ↔ x.testBit (u * N + j) := Iff.rfl

/-- The blocks of two numbers together. -/
theorem mem_blocks_or : u ∈ blocks N j (x ||| y) ↔ u ∈ blocks N j x ∨ u ∈ blocks N j y := by
  simp [mem_blocks]

/-- The blocks that two numbers have in common. -/
theorem mem_blocks_and : u ∈ blocks N j (x &&& y) ↔ u ∈ blocks N j x ∧ u ∈ blocks N j y := by
  simp [mem_blocks]

/-- The blocks of one number that another one has not. -/
theorem mem_blocks_xor_and :
    u ∈ blocks N j (x ^^^ (x &&& y)) ↔ u ∈ blocks N j x ∧ u ∉ blocks N j y := by
  simp only [mem_blocks, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit (u * N + j) <;> cases y.testBit (u * N + j) <;> simp

/-- The blocks are moved down. -/
theorem mem_blocks_shiftRight : u ∈ blocks N j (x >>> (k * N)) ↔ u + k ∈ blocks N j x := by
  rw [mem_blocks, Nat.testBit_shiftRight, ← add_assoc, ← add_mul, add_comm k, mem_blocks]

variable (hj : j < N)
include hj

/-- The bits of the first blocks. -/
theorem lt_mul_iff : u * N + j < k * N ↔ u < k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h1
    have h2 := Nat.mul_le_mul_right N (not_lt.1 h1)
    omega
  · have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h2
    omega

/-- The blocks are moved up. -/
theorem mem_blocks_shiftLeft :
    u ∈ blocks N j (x <<< (k * N)) ↔ k ≤ u ∧ u - k ∈ blocks N j x := by
  rw [mem_blocks, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, ge_iff_le, ← not_lt,
    lt_mul_iff hj, not_lt]
  refine and_congr_right fun h => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_mul, add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, mem_blocks]

/-- The first blocks of a number. -/
theorem mem_blocks_low : u ∈ blocks N j (low (k * N) x) ↔ u < k ∧ u ∈ blocks N j x := by
  rw [mem_blocks, testBit_low, Bool.and_eq_true, decide_eq_true_iff, lt_mul_iff hj, mem_blocks]

/-- All lanes belong to the full blocks. -/
theorem mem_blocks_full : u ∈ blocks N j (full N k) ↔ u < k := by
  rw [full, mem_blocks, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_iff,
    lt_mul_iff hj]

/-- The copies of the first `w` blocks. -/
theorem mem_blocks_copies {w : ℕ} : u ∈ blocks N j (copies (w * N) x k) ↔
    u < w <<< k ∧ u % w ∈ blocks N j x := by
  have h1 : (w * N) <<< k = w <<< k * N := by
    simp only [Nat.shiftLeft_eq]
    ring
  have h2 : (u * N + j) % (w * N) = u % w * N + j := by
    rw [mul_comm w, Nat.mod_mul, add_comm (u * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
    ring
  rw [mem_blocks, testBit_copies, Bool.and_eq_true, decide_eq_true_iff, h1, lt_mul_iff hj, h2,
    mem_blocks]

/-- The copies of one block. -/
theorem mem_blocks_mask : u ∈ blocks N j (copies N x k) ↔ u < 2 ^ k ∧ x.testBit j := by
  simpa [mem_blocks, Nat.mod_one, Nat.one_shiftLeft] using
    mem_blocks_copies (u := u) (x := x) (k := k) hj (w := 1)

end RefinedNotions.Lanes
