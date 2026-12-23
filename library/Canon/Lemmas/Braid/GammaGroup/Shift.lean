import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.GeneratorInduction
import Canon.Lemmas.Braid.PureInclusion

/-!
# Blocks of braids

A braid on `n` strands can be performed on the strands `s, …, s + n - 1` of a braid on `N ≥ s + n`
strands.  This file defines the corresponding homomorphism of braid groups and proves its first
properties.

* `Braid.BraidGroup.shiftHom s h`: the homomorphism `B_n → B_N` with `σ i ↦ σ (s + i)`.
* `Braid.mk_map_shiftLetter`: it takes the braid of a word to the braid of the word moved `s`
  places to the right.
* `Braid.commute_shiftHom`: braids on disjoint blocks of strands commute.
* `Braid.BraidGroup.toPerm_shiftHom_apply`, `toPerm_shiftHom_apply_of_notMem`: the permutation
  of a block acts on the block and fixes the other points; hence a block of a pure braid is
  pure (`Braid.shiftHom_mem_pureBraidGroup`).
* `Braid.BraidGroup.shiftHom_shiftHom`, `Braid.shiftHom_zero_succ`, `Braid.BraidGroup.coe_inclLE`:
  blocks of blocks, and the block at the first strands as the inclusions that add straight
  strands.
* `Braid.BraidGroup.shiftHom_mul_blockCrossing`, `shiftHom_mul_blockCrossing'`,
  `Braid.blockCrossing_mul_shiftHom`: a braid in one of two cables passes through the crossing
  of the cables.
-/

namespace Braid

namespace BraidGroup

variable {s n N : ℕ}

/-- The braid on `N` strands that performs a braid on `n` strands on the strands
`s, …, s + n - 1`: the generator `σ i` goes to `σ (s + i)`. -/
def shiftHom (s : ℕ) {n N : ℕ} (h : s + n ≤ N) : BraidGroup n →* BraidGroup N :=
  lift (fun i => σ ⟨s + i.val, by have := i.isLt; omega⟩)
    (fun _ _ hij => σ_comm (by simp only; omega))
    (fun _ _ hij => σ_braid (by simp only; omega))

/-- A block takes the generator `σ i` to the generator `σ (s + i)`. -/
@[simp]
theorem shiftHom_σ (s : ℕ) {n N : ℕ} (h : s + n ≤ N) (i : Fin (n - 1)) :
    shiftHom s h (σ i) = σ ⟨s + i.val, by have := i.isLt; omega⟩ :=
  lift_σ _ _ _ i

end BraidGroup

open BraidGroup

/-- The braid of a word moved `s` places to the right. -/
theorem mk_map_shiftLetter (s : ℕ) {n N : ℕ} (h : s + n ≤ N) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (w.map (shiftLetter s h))) =
      BraidGroup.shiftHom s h (BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [BraidGroup.shiftHom, BraidGroup.lift_mk, BraidGroup.mk_eq_lift, FreeGroup.lift_mk,
    FreeGroup.lift_mk, List.map_map]
  rfl

/-- Braids on disjoint blocks of strands commute. -/
theorem commute_shiftHom {s t n m N : ℕ} (hs : s + n ≤ N) (ht : t + m ≤ N) (hst : s + n ≤ t)
    (a : BraidGroup n) (b : BraidGroup m) :
    Commute (BraidGroup.shiftHom s hs a) (BraidGroup.shiftHom t ht b) := by
  have key : ∀ y : BraidGroup N,
      (∀ i : Fin (n - 1), Commute (σ (n := N) ⟨s + i.val, by have := i.isLt; omega⟩) y) →
        Commute (BraidGroup.shiftHom s hs a) y := by
    intro y hy
    induction a using BraidGroup.induction_σ with
    | one => rw [map_one]; exact Commute.one_left y
    | gen i => rw [shiftHom_σ]; exact hy i
    | mul x z hx hz => rw [map_mul]; exact hx.mul_left hz
    | inv x hx => rw [map_inv]; exact hx.inv_left
  refine key _ fun i => ?_
  induction b using BraidGroup.induction_σ with
  | one => rw [map_one]; exact Commute.one_right _
  | gen j =>
    rw [shiftHom_σ]
    have hi := i.isLt
    exact σ_comm (by simp only; omega)
  | mul x z hx hz => rw [map_mul]; exact hx.mul_right hz
  | inv x hx => rw [map_inv]; exact hx.inv_right

namespace BraidGroup

variable {s n N : ℕ}

/-! ### The permutation of a block -/

/-- The permutation of a block acts on the points of the block as the permutation of the
braid. -/
theorem toPerm_shiftHom_apply (h : s + n ≤ N) (x : BraidGroup n) (k : Fin n) :
    toPerm N (shiftHom s h x) ⟨s + k.val, by have := k.isLt; omega⟩ =
      ⟨s + (toPerm n x k).val, by have := (toPerm n x k).isLt; omega⟩ := by
  induction x using induction_σ generalizing k with
  | one => simp only [map_one, Equiv.Perm.coe_one, id_eq]
  | gen i =>
    have hi := i.isLt
    have hk := k.isLt
    apply Fin.ext
    rw [shiftHom_σ, toPerm_σ_apply_val]
    simp only
    rw [toPerm_σ_apply_val]
    split_ifs <;> omega
  | mul x y hx hy => simp only [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x hx =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hx]
    exact Fin.ext (by simp)

/-- The permutation of a block at a point of the block, given by its place among all strands. -/
theorem toPerm_shiftHom_apply_of_mem (h : s + n ≤ N) (x : BraidGroup n) (j : Fin N)
    (hj : s ≤ j.val ∧ j.val < s + n) :
    (toPerm N (shiftHom s h x) j).val = s + (toPerm n x ⟨j.val - s, by omega⟩).val := by
  have e : j = ⟨s + (⟨j.val - s, by omega⟩ : Fin n).val, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  conv_lhs => rw [e]
  rw [toPerm_shiftHom_apply]

/-- The permutation of a block fixes the points outside the block. -/
theorem toPerm_shiftHom_apply_of_notMem (h : s + n ≤ N) (x : BraidGroup n) (j : Fin N)
    (hj : j.val < s ∨ s + n ≤ j.val) : toPerm N (shiftHom s h x) j = j := by
  induction x using induction_σ with
  | one => simp only [map_one, Equiv.Perm.coe_one, id_eq]
  | gen i =>
    have hi := i.isLt
    rw [shiftHom_σ]
    exact toPerm_σ_apply_of_ne _ j (by simp only; omega) (by simp only; omega)
  | mul x y hx hy => simp only [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x hx => rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

end BraidGroup

/-- A block of a pure braid is a pure braid. -/
theorem shiftHom_mem_pureBraidGroup (s : ℕ) {n N : ℕ} (h : s + n ≤ N) {p : BraidGroup n}
    (hp : p ∈ PureBraidGroup n) : BraidGroup.shiftHom s h p ∈ PureBraidGroup N := by
  have hp1 : toPerm n p = 1 := hp
  change toPerm N (BraidGroup.shiftHom s h p) = 1
  ext j
  rw [Equiv.Perm.coe_one, id_eq]
  by_cases hj : j.val < s ∨ s + n ≤ j.val
  · rw [toPerm_shiftHom_apply_of_notMem h p j hj]
  · rw [toPerm_shiftHom_apply_of_mem h p j (by omega), hp1]
    simp only [Equiv.Perm.coe_one, id_eq]
    omega

namespace BraidGroup

variable {s n N : ℕ}

/-! ### Blocks of blocks, and added strands -/

/-- A block of a block is a block. -/
theorem shiftHom_shiftHom {t N' : ℕ} (h : s + n ≤ N) (h' : t + N ≤ N') (x : BraidGroup n) :
    shiftHom t h' (shiftHom s h x) = shiftHom (t + s) (by omega) x := by
  have e : (shiftHom t h').comp (shiftHom s h) = shiftHom (t + s) (by omega : t + s + n ≤ N') :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, shiftHom_σ, shiftHom_σ, shiftHom_σ]
      exact congrArg σ (Fin.ext (Nat.add_assoc t s i.val).symm)
  exact DFunLike.congr_fun e x

/-- The block of all strands is the braid itself. -/
theorem shiftHom_zero_self (h : 0 + n ≤ n) (x : BraidGroup n) : shiftHom 0 h x = x := by
  have e : shiftHom 0 h = MonoidHom.id (BraidGroup n) :=
    hom_ext fun i => by
      rw [shiftHom_σ, MonoidHom.id_apply]
      exact congrArg σ (Fin.ext (Nat.zero_add i.val))
  exact DFunLike.congr_fun e x

/-- Adding a straight strand to a block. -/
theorem inclSucc_shiftHom (h : s + n ≤ N) (x : BraidGroup n) :
    inclSucc N (shiftHom s h x) = shiftHom s (by omega : s + n ≤ N + 1) x := by
  have e : (inclSucc N).comp (shiftHom s h) = shiftHom s (by omega : s + n ≤ N + 1) :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, shiftHom_σ, shiftHom_σ, inclSucc, lift_σ]
  exact DFunLike.congr_fun e x

/-- A block of a braid with a straight strand added is the block of the braid. -/
theorem shiftHom_inclSucc (h : s + (n + 1) ≤ N) (x : BraidGroup n) :
    shiftHom s h (inclSucc n x) = shiftHom s (by omega : s + n ≤ N) x := by
  have e : (shiftHom s h).comp (inclSucc n) = shiftHom s (by omega : s + n ≤ N) :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, inclSucc_σ, shiftHom_σ, shiftHom_σ]
  exact DFunLike.congr_fun e x

end BraidGroup

/-- The block at the first strands, with one more strand, is the braid with one straight strand
added. -/
theorem shiftHom_zero_succ (n : ℕ) (b : BraidGroup n) :
    BraidGroup.shiftHom 0 (N := n + 1) (by omega) b = BraidGroup.inclSucc n b := by
  have e : BraidGroup.shiftHom 0 (by omega : 0 + n ≤ n + 1) = inclSucc n :=
    hom_ext fun i => by
      rw [shiftHom_σ, inclSucc, lift_σ]
      exact congrArg σ (Fin.ext (Nat.zero_add i.val))
  exact DFunLike.congr_fun e b

namespace BraidGroup

variable {s n N : ℕ}

/-- A pure braid with straight strands added is the block of it at the first strands. -/
theorem coe_inclLE (h : n ≤ N) (x : ↥(PureBraidGroup n)) :
    ((PureBraidGroup.inclLE h x : ↥(PureBraidGroup N)) : BraidGroup N) =
      shiftHom 0 (by omega : 0 + n ≤ N) (x : BraidGroup n) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [PureBraidGroup.inclLE_self, shiftHom_zero_self]
    rfl
  | succ N h ih =>
    rw [PureBraidGroup.inclLE_succ_apply h, PureBraidGroup.coe_inclSucc, ih, inclSucc_shiftHom]

/-! ### Blocks and the crossing of two cables -/

/-- A braid in the first cable passes through the crossing of two cables: the first cable
occupies the places `n, …, n + m - 1` above `X_{m,n}` and the places `0, …, m - 1` below it. -/
theorem shiftHom_mul_blockCrossing (m n : ℕ) (x : BraidGroup m) :
    shiftHom n (by omega : n + m ≤ m + n) x * blockCrossing m n =
      blockCrossing m n * shiftHom 0 (by omega : 0 + m ≤ m + n) x := by
  induction x using induction_σ with
  | one => rw [map_one, map_one, one_mul, mul_one]
  | gen i =>
    have hi := i.isLt
    rw [shiftHom_σ, shiftHom_σ]
    exact (σ_mul_blockCrossing (m := m) (n := n) (i := i.val) (by omega)).trans
      (congrArg (blockCrossing m n * σ ·) (Fin.ext (by simp only; omega)))
  | mul x y hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x hx =>
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]

/-- A braid in the second cable passes through the crossing of two cables: the second cable
occupies the places `0, …, n - 1` above `X_{m,n}` and the places `m, …, m + n - 1` below it. -/
theorem shiftHom_mul_blockCrossing' (m n : ℕ) (y : BraidGroup n) :
    shiftHom 0 (by omega : 0 + n ≤ m + n) y * blockCrossing m n =
      blockCrossing m n * shiftHom m (le_refl (m + n)) y := by
  induction y using induction_σ with
  | one => rw [map_one, map_one, one_mul, mul_one]
  | gen i =>
    have hi := i.isLt
    rw [shiftHom_σ, shiftHom_σ]
    exact (congrArg (σ · * blockCrossing m n) (Fin.ext (by simp only; omega))).trans
      (σ_mul_blockCrossing' (m := m) (n := n) (i := i.val) (by omega))
  | mul x y hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x hx =>
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]

end BraidGroup

/-- The crossing of two cables of `N` strands carries a braid in the first cable to the same
braid in the second. -/
theorem blockCrossing_mul_shiftHom (N : ℕ) (x : BraidGroup N) :
    blockCrossing N N * BraidGroup.shiftHom 0 (N := N + N) (by omega) x =
      BraidGroup.shiftHom N (N := N + N) (by omega) x * blockCrossing N N :=
  (shiftHom_mul_blockCrossing N N x).symm

end Braid
