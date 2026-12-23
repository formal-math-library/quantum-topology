/-
Transport along a cyclic line with invertibility up to scalars.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Transport along a cyclic line

On a cyclic line with `n` positions let going up across the step at `j` be an element `up j` of an
algebra and going down across it `down j`, both products being the scalar `w j`.  The steps are
indexed by integers from a base position `p`; `Grid.LineTransport.path p a b` is the product along
the straight path from `a` to `b`.  Two paths compose to the straight one times the weights of the
steps that are crossed in both directions (`Grid.LineTransport.path_mul_path`).

## Main declarations

* `Grid.shift`, `Grid.visits`: the position after some steps, and how often a step is visited.
* `Grid.LineTransport`, `Grid.LineTransport.path`, `Grid.LineTransport.path_mul_path`.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The position `i` steps above `p`, cyclically. -/
def shift (i : ℤ) (p : Fin n) : Fin n :=
  ⟨((p.val + i) % (n : ℤ)).toNat, by
    have h0 : (n : ℤ) ≠ 0 := by have := p.isLt; omega
    have h1 := Int.emod_nonneg (p.val + i : ℤ) h0
    have h2 := Int.emod_lt_of_pos (p.val + i : ℤ) (show (0 : ℤ) < n by have := p.isLt; omega)
    omega⟩

/-- The number of the position after some steps. -/
theorem val_shift (i : ℤ) (p : Fin n) : ((shift i p).val : ℤ) = (p.val + i) % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := p.isLt; omega))

/-- No step. -/
@[simp]
theorem shift_zero (p : Fin n) : shift 0 p = p := by
  apply Fin.ext
  have h := val_shift 0 p
  rw [add_zero, Int.emod_eq_of_lt (by omega) (by have := p.isLt; omega)] at h
  omega

/-- Steps add up. -/
theorem shift_shift (a b : ℤ) (p : Fin n) : shift a (shift b p) = shift (b + a) p := by
  apply Fin.ext
  have h := val_shift a (shift b p)
  rw [val_shift b p, Int.emod_add_emod, add_assoc, ← val_shift] at h
  exact_mod_cast h

/-- A full turn comes back. -/
theorem shift_natCast (p : Fin n) : shift (n : ℤ) p = p := by
  apply Fin.ext
  have h := val_shift (n : ℤ) p
  rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by have := p.isLt; omega)] at h
  omega

/-- The position after fewer than `n` steps up. -/
theorem val_shift_of_lt (p : Fin n) {i : ℕ} (hi : i < n) :
    (shift (i : ℤ) p).val = if p.val + i < n then p.val + i else p.val + i - n := by
  have h := val_shift (i : ℤ) p
  split_ifs with hlt
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  · rw [show (p.val + (i : ℤ)) = (p.val + i - n : ℕ) + (n : ℤ) by omega, Int.add_emod_right,
      Int.emod_eq_of_lt (by omega) (by have := p.isLt; omega)] at h
    omega

/-- Two places fewer than `n` steps apart are different positions. -/
theorem shift_injOn (p : Fin n) (a : ℤ) {i i' : ℤ} (hi : i ∈ Ico a (a + n))
    (hi' : i' ∈ Ico a (a + n)) (h : shift i p = shift i' p) : i = i' := by
  simp only [mem_Ico] at hi hi'
  have h' := congrArg (fun q : Fin n => (q.val : ℤ)) h
  simp only [val_shift] at h'
  obtain ⟨k, hk⟩ := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h' |> Int.dvd_of_emod_eq_zero
  have hn : (0 : ℤ) < n := by have := p.isLt; omega
  rcases lt_trichotomy k 0 with hk' | hk' | hk'
  · exfalso
    have : (n : ℤ) * k ≤ (n : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
    omega
  · subst hk'
    omega
  · exfalso
    have : (n : ℤ) * 1 ≤ (n : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hn.le
    omega

/-- How many places of `s` are at the position `j`, counted from `p`. -/
def visits (p : Fin n) (s : Finset ℤ) (j : Fin n) : ℕ :=
  (s.filter fun i => shift i p = j).card

/-- All visits together. -/
theorem sum_visits (p : Fin n) (s : Finset ℤ) : ∑ j, visits p s j = s.card :=
  (card_eq_sum_card_fiberwise fun i _ => mem_univ (shift i p)).symm

/-- Places among `n` consecutive ones visit a position at most once. -/
theorem visits_le_one (p : Fin n) {a : ℤ} {s : Finset ℤ} (hs : s ⊆ Ico a (a + n)) (j : Fin n) :
    visits p s j ≤ 1 := by
  refine card_le_one.2 fun i hi i' hi' => ?_
  rw [mem_filter] at hi hi'
  exact shift_injOn p a (hs hi.1) (hs hi'.1) (hi.2.trans hi'.2.symm)

/-- Among `n` consecutive places the visits of an intersection are the products. -/
theorem visits_inter (p : Fin n) {a : ℤ} {s t : Finset ℤ} (hs : s ⊆ Ico a (a + n))
    (ht : t ⊆ Ico a (a + n)) (j : Fin n) :
    visits p (s ∩ t) j = visits p s j * visits p t j := by
  by_cases h : ∃ i ∈ Ico a (a + n), shift i p = j
  · obtain ⟨i, hi, hij⟩ := h
    have hv : ∀ u : Finset ℤ, u ⊆ Ico a (a + n) → visits p u j = if i ∈ u then 1 else 0 := by
      intro u hu
      split_ifs with hiu
      · refine le_antisymm (visits_le_one p hu j) (card_pos.2 ⟨i, ?_⟩)
        rw [mem_filter]
        exact ⟨hiu, hij⟩
      · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i' hi' he => hiu ?_)
        rwa [shift_injOn p a hi (hu hi') (hij.trans he.symm)]
    rw [hv s hs, hv t ht, hv (s ∩ t) (inter_subset_left.trans hs)]
    split_ifs <;> simp_all
  · have hv : ∀ u : Finset ℤ, u ⊆ Ico a (a + n) → visits p u j = 0 := fun u hu =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun i' hi' he => h ⟨i', hu hi', he⟩)
    rw [hv s hs, hv (s ∩ t) (inter_subset_left.trans hs), zero_mul]

/-- A product over places, collected by positions. -/
theorem prod_comp_shift {M : Type*} [CommMonoid M] (f : Fin n → M) (p : Fin n) (s : Finset ℤ) :
    ∏ i ∈ s, f (shift i p) = ∏ j, f j ^ visits p s j := by
  rw [← prod_fiberwise_of_maps_to (g := fun i => shift i p) (t := univ) fun i _ => mem_univ _]
  refine prod_congr rfl fun j _ => ?_
  rw [visits, ← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

/-- Transport across the steps of a cyclic line: up, down, and the scalar that both products
are. -/
structure LineTransport (n : ℕ) (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] where
  /-- Going up across a step. -/
  up : Fin n → A
  /-- Going down across a step. -/
  down : Fin n → A
  /-- The weight of a step. -/
  weight : Fin n → R
  up_mul_down : ∀ j, up j * down j = weight j • 1
  down_mul_up : ∀ j, down j * up j = weight j • 1

namespace LineTransport

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (L : LineTransport n R A)
  (p : Fin n)

/-- The product of `m` steps up from the place `a`. -/
def upProd (a : ℤ) : ℕ → A
  | 0 => 1
  | m + 1 => upProd a m * L.up (shift (a + m) p)

/-- The product of `m` steps down from the place `a`. -/
def downProd (a : ℤ) : ℕ → A
  | 0 => 1
  | m + 1 => downProd a m * L.down (shift (a - m - 1) p)

/-- The product along the straight path from the place `a` to the place `b`. -/
def path (a b : ℤ) : A :=
  if a ≤ b then L.upProd p a (b - a).toNat else L.downProd p a (a - b).toNat

/-- The empty path. -/
@[simp]
theorem path_self (a : ℤ) : L.path p a a = 1 := by
  simp [path, upProd]

/-- One more step up. -/
theorem path_mul_up (a d : ℤ) : L.path p a d * L.up (shift d p) =
    (if d < a then L.weight (shift d p) else 1) • L.path p a (d + 1) := by
  by_cases h : d < a
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, a - d = (m : ℤ) + 1 := ⟨(a - d - 1).toNat, by omega⟩
    have h1 : L.path p a (d + 1) = L.downProd p a m := by
      rw [path]
      split_ifs with h'
      · obtain rfl : m = 0 := by omega
        rw [show (d + 1 - a).toNat = 0 by omega]
        rfl
      · rw [show (a - (d + 1)).toNat = m by omega]
    rw [if_pos h, h1, path, if_neg (by omega), show (a - d).toNat = m + 1 by omega, downProd,
      mul_assoc, show a - m - 1 = d by omega, L.down_mul_up, mul_smul_comm, mul_one]
  · rw [if_neg h, one_smul, path, if_pos (by omega), path, if_pos (by omega),
      show (d + 1 - a).toNat = (d - a).toNat + 1 by omega, upProd,
      show a + ((d - a).toNat : ℤ) = d by omega]

/-- One more step down. -/
theorem path_mul_down (a d : ℤ) : L.path p a d * L.down (shift (d - 1) p) =
    (if a < d then L.weight (shift (d - 1) p) else 1) • L.path p a (d - 1) := by
  by_cases h : a < d
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d - a = (m : ℤ) + 1 := ⟨(d - a - 1).toNat, by omega⟩
    rw [if_pos h, path, if_pos (by omega), path, if_pos (by omega),
      show (d - a).toNat = m + 1 by omega, upProd, show (d - 1 - a).toNat = m by omega,
      mul_assoc, show a + m = d - 1 by omega, L.up_mul_down, mul_smul_comm, mul_one]
  · rw [if_neg h, one_smul]
    rcases eq_or_lt_of_le (not_lt.1 h) with h' | h'
    · subst h'
      rw [path_self, one_mul, path, if_neg (by omega), show (d - (d - 1)).toNat = 0 + 1 by omega,
        downProd, downProd, one_mul]
      simp
    · rw [path, if_neg (by omega), path, if_neg (by omega),
        show (a - (d - 1)).toNat = (a - d).toNat + 1 by omega, downProd,
        show a - ((a - d).toNat : ℤ) - 1 = d - 1 by omega]

/-- The places crossed in both directions when going from `a` by `b` to `d`. -/
def cancelled (a b d : ℤ) : Finset ℤ := Ico (max a d) b ∪ Ico b (min a d)

/-- **Composition of paths.** -/
theorem path_mul_path (a b d : ℤ) : L.path p a b * L.path p b d =
    (∏ i ∈ cancelled a b d, L.weight (shift i p)) • L.path p a d := by
  induction d using Int.inductionOn' (b := b) with
  | zero => simp [cancelled]
  | succ d hd ih =>
    have h : L.path p b (d + 1) = L.path p b d * L.up (shift d p) := by
      rw [path_mul_up, if_neg (by omega), one_smul]
    rw [h, ← mul_assoc, ih, smul_mul_assoc, path_mul_up, smul_smul]
    congr 1
    by_cases hda : d < a
    · have e : cancelled a b (d + 1) = insert d (cancelled a b d) := by
        ext i
        simp only [cancelled, mem_insert, mem_union, mem_Ico]
        omega
      rw [if_pos hda, e, prod_insert (by simp [cancelled]; omega), mul_comm]
    · have e : cancelled a b (d + 1) = cancelled a b d := by
        ext i
        simp only [cancelled, mem_union, mem_Ico]
        omega
      rw [if_neg hda, mul_one, e]
  | pred d hd ih =>
    have h : L.path p b (d - 1) = L.path p b d * L.down (shift (d - 1) p) := by
      rw [path_mul_down, if_neg (by omega), one_smul]
    rw [h, ← mul_assoc, ih, smul_mul_assoc, path_mul_down, smul_smul]
    congr 1
    by_cases hda : a < d
    · have e : cancelled a b (d - 1) = insert (d - 1) (cancelled a b d) := by
        ext i
        simp only [cancelled, mem_insert, mem_union, mem_Ico]
        omega
      rw [if_pos hda, e, prod_insert (by simp [cancelled]; omega), mul_comm]
    · have e : cancelled a b (d - 1) = cancelled a b d := by
        ext i
        simp only [cancelled, mem_union, mem_Ico]
        omega
      rw [if_neg hda, mul_one, e]

/-- A translated path is the path from the translated position. -/
theorem path_add (a b c : ℤ) : L.path p (a + c) (b + c) = L.path (shift c p) a b := by
  have hu : ∀ m, L.upProd p (a + c) m = L.upProd (shift c p) a m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [upProd, upProd, ih, shift_shift]
      congr 3
      ring
  have hd : ∀ m, L.downProd p (a + c) m = L.downProd (shift c p) a m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [downProd, downProd, ih, shift_shift]
      congr 3
      ring
  simp only [path, add_le_add_iff_right, add_sub_add_right_eq_sub, hu, hd]

/-- A family that is carried along by the steps is carried along by the paths. -/
theorem intertwine_path {G : Fin n → A}
    (hup : ∀ j, G j * L.up j = L.up j * G (shift 1 j))
    (hdown : ∀ j, G (shift 1 j) * L.down j = L.down j * G j) (a b : ℤ) :
    G (shift a p) * L.path p a b = L.path p a b * G (shift b p) := by
  induction b using Int.inductionOn' (b := a) with
  | zero => simp
  | succ d hd ih =>
    have h : L.path p a (d + 1) = L.path p a d * L.up (shift d p) := by
      rw [path_mul_up, if_neg (by omega), one_smul]
    rw [h, ← mul_assoc, ih, mul_assoc, hup, shift_shift, ← mul_assoc]
  | pred d hd ih =>
    have h : L.path p a (d - 1) = L.path p a d * L.down (shift (d - 1) p) := by
      rw [path_mul_down, if_neg (by omega), one_smul]
    have hs : shift 1 (shift (d - 1) p) = shift d p := by rw [shift_shift, sub_add_cancel]
    rw [h, ← mul_assoc, ih, mul_assoc, ← hs, hdown, ← mul_assoc]

/-- Upward paths of a line with trivial steps up. -/
theorem path_eq_one_of_up (h : ∀ j, L.up j = 1) {a b : ℤ} (hab : a ≤ b) : L.path p a b = 1 := by
  rw [path, if_pos hab]
  induction (b - a).toNat with
  | zero => rfl
  | succ m ih => rw [upProd, ih, h, one_mul]

/-- Downward paths of a line with trivial steps down. -/
theorem path_eq_one_of_down (h : ∀ j, L.down j = 1) {a b : ℤ} (hab : b < a) :
    L.path p a b = 1 := by
  rw [path, if_neg (by omega)]
  induction (a - b).toNat with
  | zero => rfl
  | succ m ih => rw [downProd, ih, h, one_mul]

end LineTransport

end Grid
