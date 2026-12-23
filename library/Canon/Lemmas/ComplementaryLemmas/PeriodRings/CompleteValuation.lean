import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A complete discrete valuation is determined by its field

If `F` is complete for a discrete valuation `v` with `v(2) = 0`, every `1 + x`, `v(x) ≥ 1`, is a
square of an element of the same form, so every other discrete valuation is `0` at `1 + x`. Hence two
such valuations of `F` are equal.
-/

namespace ComplementaryLemmas.CompleteValuation

variable {F : Type*} [Field F]

/-- The series of the `a_n`, `v(a_n) ≥ n`, converge for `v`. -/
def IsComplete (v : AddValuation F (WithTop ℤ)) : Prop :=
  ∀ a : ℕ → F, (∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ v (a n)) →
    ∃ x, ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ v (x - ∑ i ∈ Finset.range n, a i)

variable {v w : AddValuation F (WithTop ℤ)}

theorem two_ne_zero_of_map (h2 : v 2 = 0) : (2 : F) ≠ 0 := fun h ↦ by
  rw [h, AddValuation.map_zero] at h2
  exact WithTop.top_ne_zero h2

theorem map_inv_two (h2 : v 2 = 0) : v (2 : F)⁻¹ = 0 := by
  have := v.map_mul 2 2⁻¹
  rwa [mul_inv_cancel₀ (two_ne_zero_of_map h2), AddValuation.map_one, h2, zero_add,
    eq_comm] at this

theorem eq_zero_of_forall_le {x : F} (h : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ v x) : x = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 h0)
  have := h (m.toNat + 1)
  rw [← hm, WithTop.coe_le_coe] at this
  omega

/-- If `v(x) ≥ 1`, then `1 + x` is the square of some `1 + y`, `v(y) ≥ 1`. -/
theorem exists_sq_eq (hv : IsComplete v) (h2 : v 2 = 0) {x : F} (hx : 1 ≤ v x) :
    ∃ y, 1 ≤ v y ∧ (1 + y) ^ 2 = 1 + x := by
  have h2' := two_ne_zero_of_map h2
  set y : ℕ → F := fun n ↦ Nat.rec 0 (fun _ a ↦ (x - a ^ 2) * 2⁻¹) n with hy
  have hy0 : y 0 = 0 := rfl
  have hy1 : ∀ n, y (n + 1) = (x - y n ^ 2) * 2⁻¹ := fun _ ↦ rfl
  have hpos : ∀ n, 1 ≤ v (y n) := fun n ↦ by
    induction n with
    | zero =>
      rw [hy0, AddValuation.map_zero]
      exact le_top
    | succ n ih =>
      rw [hy1, AddValuation.map_mul, map_inv_two h2, add_zero]
      refine v.map_le_sub hx ?_
      rw [sq, AddValuation.map_mul]
      exact ih.trans (le_add_of_nonneg_left (zero_le_one.trans ih))
  have hstep : ∀ n : ℕ, (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ v (y (n + 1) - y n) := fun n ↦ by
    induction n with
    | zero =>
      rw [hy0, sub_zero]
      exact hpos 1
    | succ n ih =>
      have h : y (n + 1 + 1) - y (n + 1) = -((y (n + 1) - y n) * (y (n + 1) + y n) * 2⁻¹) := by
        rw [hy1 (n + 1), hy1 n]
        ring
      rw [h, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_mul, map_inv_two h2,
        add_zero, Nat.cast_add, Nat.cast_one, WithTop.coe_add]
      exact add_le_add ih (v.map_le_add (hpos (n + 1)) (hpos n))
  obtain ⟨s, hs⟩ := hv (fun n ↦ y (n + 1) - y n) fun n ↦
    (WithTop.coe_le_coe.2 (by omega)).trans (hstep n)
  simp only [Finset.sum_range_sub, hy0, sub_zero] at hs
  have hs1 : 1 ≤ v s := by
    have := v.map_le_add (hs 1) (hpos 1)
    rwa [sub_add_cancel] at this
  refine ⟨s, hs1, sub_eq_zero.1 (eq_zero_of_forall_le (v := v) fun n ↦ ?_)⟩
  have h : (1 + s) ^ 2 - (1 + x) = (s - y n) * (s + y n) + (s - y (n + 1)) * 2 := by
    rw [hy1]
    field_simp
    ring
  rw [h]
  refine v.map_le_add ?_ ?_
  · rw [AddValuation.map_mul]
    exact (hs n).trans (le_add_of_nonneg_right (zero_le_one.trans (v.map_le_add hs1 (hpos n))))
  · rw [AddValuation.map_mul, h2, add_zero]
    exact (WithTop.coe_le_coe.2 (by omega)).trans (hs (n + 1))

/-- `v(x) ≥ 1` implies `w(x) ≥ 0`. -/
theorem nonneg_of_one_le (hv : IsComplete v) (h2 : v 2 = 0) {x : F} (hx : 1 ≤ v x) : 0 ≤ w x := by
  have key : ∀ n : ℕ, ∀ y, 1 ≤ v y → w (1 + y) = ((-n : ℤ) : WithTop ℤ) → n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy hn
      obtain ⟨z, hz, hzy⟩ := exists_sq_eq hv h2 hy
      rw [← hzy, AddValuation.map_pow] at hn
      have h0 : w (1 + z) ≠ ⊤ := fun h ↦ by
        rw [h, two_nsmul, top_add] at hn
        exact WithTop.top_ne_coe hn
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h0
      rw [← hm, two_nsmul, ← WithTop.coe_add, WithTop.coe_inj] at hn
      by_contra hn0
      have := ih (-m).toNat (by omega) z hz (by rw [← hm, WithTop.coe_inj]; omega)
      omega
  by_contra h
  rw [not_le] at h
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
  have h1 : w (1 + x) = w x := w.map_add_eq_of_lt_right (by rwa [AddValuation.map_one])
  rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
  have := key (-m).toNat x hx (by rw [h1, ← hm, WithTop.coe_inj]; omega)
  omega

/-- `v(x) ≥ 0` implies `w(x) ≥ 0`. -/
theorem nonneg_of_nonneg (hv : IsComplete v) (h2 : v 2 = 0) {t : F} (ht : v t = 1) {x : F}
    (hx : 0 ≤ v x) : 0 ≤ w x := by
  by_contra h
  rw [not_le] at h
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, AddValuation.map_zero] at ht
    exact WithTop.top_ne_one ht
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff w).not.2 ht0)
  rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
  have h1 : 1 ≤ v (t * x ^ (e.toNat + 1)) := by
    rw [AddValuation.map_mul, ht, AddValuation.map_pow]
    exact le_add_of_nonneg_right (nsmul_nonneg hx _)
  have h3 := nonneg_of_one_le (w := w) hv h2 h1
  rw [AddValuation.map_mul, AddValuation.map_pow, ← hm, ← he, ← WithTop.coe_nsmul,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, nsmul_eq_mul] at h3
  push_cast at h3
  nlinarith [Int.self_le_toNat e]

theorem le_iff_nonneg_div {x : F} (hx : x ≠ 0) (y : F) : v x ≤ v y ↔ 0 ≤ v (y / x) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 hx)
  have h : v y = v (y / x) + v x := by rw [← AddValuation.map_mul, div_mul_cancel₀ y hx]
  rw [h, ← hm]
  cases v (y / x) with
  | top => simp
  | coe n =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
    omega

theorem one_le_iff {x : F} (hx : x ≠ 0) : 1 ≤ v x ↔ ¬ 0 ≤ v x⁻¹ := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 hx)
  rw [AddValuation.map_inv, ← hm, ← WithTop.coe_one, ← WithTop.coe_zero,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_le_coe, WithTop.coe_le_coe]
  omega

theorem map_zpow {t : F} (ht : v t = 1) (i : ℤ) : v (t ^ i) = i := by
  have h : ∀ n : ℕ, v (t ^ n) = ((n : ℤ) : WithTop ℤ) := fun n ↦ by
    rw [AddValuation.map_pow, ht, nsmul_one]
    rfl
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, h, WithTop.LinearOrderedAddCommGroup.coe_neg]

/-- Two complete normalised valuations `v`, `w` of `F` with `v(2) = w(2) = 0` are equal. -/
theorem eq_of_isComplete (hv : IsComplete v) (hw : IsComplete w) (hv2 : v 2 = 0) (hw2 : w 2 = 0)
    {s t : F} (hs : v s = 1) (ht : w t = 1) : v = w := by
  have h0 : ∀ x, 0 ≤ v x ↔ 0 ≤ w x := fun x ↦
    ⟨nonneg_of_nonneg hv hv2 hs, nonneg_of_nonneg hw hw2 ht⟩
  have hvw : ∀ x y, v x ≤ v y ↔ w x ≤ w y := fun x y ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [AddValuation.map_zero, top_le_iff, AddValuation.top_iff]
    · rw [le_iff_nonneg_div hx, le_iff_nonneg_div hx, h0]
  have ne : ∀ {v : AddValuation F (WithTop ℤ)} {x}, v x = 1 → x ≠ 0 := fun h h0 ↦ by
    rw [h0, AddValuation.map_zero] at h
    exact WithTop.top_ne_one h
  have hws : w s = 1 := by
    refine le_antisymm ?_ ((one_le_iff (ne hs)).2 fun h ↦ (one_le_iff (ne hs)).1 hs.ge ((h0 _).2 h))
    rw [← ht, ← hvw, hs, one_le_iff (ne ht), h0, ← one_le_iff (ne ht), ht]
  refine AddValuation.ext fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [AddValuation.map_zero, AddValuation.map_zero]
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 hx)
    have h : v x = v (s ^ m) := by rw [map_zpow hs, hm]
    rw [h, map_zpow hs, le_antisymm ((hvw _ _).1 h.le) ((hvw _ _).1 h.ge), map_zpow hws]

end ComplementaryLemmas.CompleteValuation
