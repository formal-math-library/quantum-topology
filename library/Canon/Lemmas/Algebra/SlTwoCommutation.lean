/-
The commutation formula for the powers of the raising and the lowering operator of `sl₂`.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kostant's commutation formula

Let `e`, `f` and `h` be endomorphisms of an abelian group with `e f - f e = h`,
`h e = e (h + 2)` and `h f = f (h - 2)`, and let `h v = c v`. With `r = m - n + c`,
`e ^ m f ^ n v = ∑ i, (m! / (m - i)!) (n! / (n - i)!) choose r i f ^ (n - i) e ^ (m - i) v`.
When the group has no torsion and `e ^ m = m! em`, `f ^ n = n! fn`, the divided operators satisfy
`em fn v = ∑ i, choose r i f^(n - i) e^(m - i) v` in divided powers.

* `SlTwoCommutation.pow_apply_pow_apply`: the formula for the powers.
* `SlTwoCommutation.divided_apply_divided_apply`: the formula for the divided powers.
* `SlTwoCommutation.divided_commute`: divided powers of commuting operators commute.
-/

namespace SlTwoCommutation

variable {V : Type*} [AddCommGroup V]

/-- `(i+1)! choose (r + 1) (i + 1) = (r + 1) i! choose r i` and
`(i+1)! choose r (i + 1) = (r - i) i! choose r i`. -/
theorem factorial_choose_succ (r : ℤ) (i : ℕ) :
    ((i + 1).factorial : ℤ) * Ring.choose (r + 1) (i + 1) =
        (r + 1) * ((i.factorial : ℤ) * Ring.choose r i) ∧
      ((i + 1).factorial : ℤ) * Ring.choose r (i + 1) =
        (r - i) * ((i.factorial : ℤ) * Ring.choose r i) := by
  have key : ∀ (s : ℤ) (n : ℕ),
      (n.factorial : ℤ) * Ring.choose s n = (descPochhammer ℤ n).eval s := fun s n => by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      Polynomial.eval_eq_smeval]
  simp only [key]
  constructor
  · rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
    simp
  · rw [descPochhammer_succ_eval, mul_comm]

/-- The raising operator past a power of the lowering operator. -/
theorem apply_pow_apply {e f hop : Module.End ℤ V}
    (hef : ∀ v, e (f v) = f (e v) + hop v) (hf : ∀ v, hop (f v) = f (hop v - (2 : ℤ) • v))
    {c : ℤ} {v : V} (hv : hop v = c • v) (n : ℕ) :
    hop ((f ^ n) v) = (c - 2 * n) • (f ^ n) v ∧
      e ((f ^ n) v) = (f ^ n) (e v) + ((n : ℤ) * (c - n + 1)) • (f ^ (n - 1)) v := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ', Module.End.mul_apply, hf, h1, ← sub_smul, map_zsmul]
      congr 1
      push_cast
      ring
    · rw [pow_succ', Module.End.mul_apply, hef, h2, h1, map_add, map_zsmul, add_assoc,
        Module.End.mul_apply, Nat.add_sub_cancel]
      congr 1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [Nat.succ_sub_one, pow_succ', Module.End.mul_apply, ← add_smul]
        congr 1
        push_cast
        ring

/-- Kostant's formula for the powers of `e` and `f`. -/
theorem pow_apply_pow_apply {e f hop : Module.End ℤ V}
    (hef : ∀ v, e (f v) = f (e v) + hop v)
    (he : ∀ v, hop (e v) = e (hop v + (2 : ℤ) • v))
    (hf : ∀ v, hop (f v) = f (hop v - (2 : ℤ) • v))
    {c : ℤ} {v : V} (hv : hop v = c • v) (n m : ℕ) :
    (e ^ m) ((f ^ n) v) = ∑ i ∈ Finset.range (m + 1),
      ((m.descFactorial i * n.choose i : ℕ) * ((i.factorial : ℤ) *
          Ring.choose ((m : ℤ) - n + c) i)) •
        (f ^ (n - i)) ((e ^ (m - i)) v) := by
  have hw : ∀ j : ℕ, hop ((e ^ j) v) = (c + 2 * j) • (e ^ j) v := fun j => by
    induction j with
    | zero => simp [hv]
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, he, ih, ← add_smul, map_zsmul]
      congr 1
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    simp only [map_zsmul, (apply_pow_apply hef hf (hw _) _).2, smul_add, smul_smul,
      Finset.sum_add_distrib]
    -- the terms with `e (e ^ (m - i))`, the last one of the range included
    have h1 : ∑ i ∈ Finset.range (m + 1), ((m.descFactorial i * n.choose i : ℕ) *
          ((i.factorial : ℤ) * Ring.choose ((m : ℤ) - n + c) i)) •
          (f ^ (n - i)) (e ((e ^ (m - i)) v)) =
        ∑ i ∈ Finset.range (m + 2), ((m.descFactorial i * n.choose i : ℕ) *
          ((i.factorial : ℤ) * Ring.choose ((m : ℤ) - n + c) i)) •
          (f ^ (n - i)) ((e ^ (m + 1 - i)) v) := by
      rw [Finset.sum_range_succ _ (m + 1), Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      simp only [zero_mul, Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show m + 1 - i = (m - i) + 1 by have := Finset.mem_range.1 hi; omega, pow_succ',
        Module.End.mul_apply]
    rw [h1, Finset.sum_range_succ' _ (m + 1),
      Finset.sum_range_succ' (fun i => (((m + 1).descFactorial i * n.choose i : ℕ) *
        ((i.factorial : ℤ) * Ring.choose (((m + 1 : ℕ) : ℤ) - n + c) i)) •
          (f ^ (n - i)) ((e ^ (m + 1 - i)) v)) (m + 1), add_right_comm,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := by have := Finset.mem_range.1 hi; omega
      rw [Nat.succ_sub_succ, show n - (i + 1) = n - i - 1 by omega, ← add_smul]
      congr 1
      rcases lt_or_ge n i with hn | hn
      · simp [Nat.choose_eq_zero_of_lt hn, Nat.choose_eq_zero_of_lt (show n < i + 1 by omega)]
      · obtain ⟨h3, h4⟩ := factorial_choose_succ ((m : ℤ) - n + c) i
        rw [show ((m + 1 : ℕ) : ℤ) - n + c = ((m : ℤ) - n + c) + 1 by push_cast; ring, h3, h4]
        have h5 : ((n.choose (i + 1) : ℤ)) * (i + 1) = (n.choose i : ℤ) * ((n : ℤ) - i) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq n i)
          push_cast [Nat.cast_sub hn] at h
          exact h
        rw [Nat.descFactorial_succ m i, Nat.succ_descFactorial_succ]
        push_cast [Nat.cast_sub hi', Nat.cast_sub hn]
        linear_combination (-((m.descFactorial i : ℤ) * ((i.factorial : ℤ) *
          Ring.choose ((m : ℤ) - n + c) i) * ((c + 2 * ((m : ℤ) - i)) - ((n : ℤ) - i) + 1))) * h5
    · simp

/-- The divided powers of `e` and `f` on an abelian group without torsion satisfy Kostant's
formula. -/
theorem divided_apply_divided_apply [IsAddTorsionFree V] {e f hop : Module.End ℤ V}
    {em fn : ℕ → Module.End ℤ V}
    (hem : ∀ j v, (e ^ j) v = (j.factorial : ℤ) • em j v)
    (hfn : ∀ j v, (f ^ j) v = (j.factorial : ℤ) • fn j v)
    (hef : ∀ v, e (f v) = f (e v) + hop v)
    (he : ∀ v, hop (e v) = e (hop v + (2 : ℤ) • v))
    (hf : ∀ v, hop (f v) = f (hop v - (2 : ℤ) • v))
    {c : ℤ} {v : V} (hv : hop v = c • v) (n m : ℕ) :
    em m (fn n v) = ∑ i ∈ Finset.range (min m n + 1),
      Ring.choose ((m : ℤ) - n + c) i • fn (n - i) (em (m - i) v) := by
  refine zsmul_right_injective (n := ((m.factorial * n.factorial : ℕ) : ℤ))
    (Int.natCast_ne_zero.2 (Nat.mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero)) ?_
  show ((m.factorial * n.factorial : ℕ) : ℤ) • _ = ((m.factorial * n.factorial : ℕ) : ℤ) • _
  rw [Nat.cast_mul, mul_comm, mul_smul, ← hem, ← map_zsmul, ← hfn,
    pow_apply_pow_apply hef he hf hv n m, Finset.smul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (show min m n + 1 ≤ m + 1 by omega))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m ∧ i ≤ n := by have := Finset.mem_range.1 hi; omega
    rw [hfn, hem, map_zsmul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [← Nat.factorial_mul_descFactorial hi'.1, ← Nat.choose_mul_factorial_mul_factorial hi'.2]
    push_cast
    ring
  · intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

/-- The divided powers of two commuting operators on an abelian group without torsion commute. -/
theorem divided_commute [IsAddTorsionFree V] {e f : Module.End ℤ V}
    {em fn : ℕ → Module.End ℤ V}
    (hem : ∀ j v, (e ^ j) v = (j.factorial : ℤ) • em j v)
    (hfn : ∀ j v, (f ^ j) v = (j.factorial : ℤ) • fn j v)
    (hef : ∀ v, e (f v) = f (e v)) (m n : ℕ) (v : V) : em m (fn n v) = fn n (em m v) := by
  refine zsmul_right_injective (n := ((m.factorial * n.factorial : ℕ) : ℤ))
    (Int.natCast_ne_zero.2 (Nat.mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero)) ?_
  have hc : Commute e f := LinearMap.ext hef
  show ((m.factorial * n.factorial : ℕ) : ℤ) • _ = ((m.factorial * n.factorial : ℕ) : ℤ) • _
  calc ((m.factorial * n.factorial : ℕ) : ℤ) • em m (fn n v)
      = (e ^ m) ((f ^ n) v) := by
        rw [hfn, map_zsmul, hem, smul_smul, Nat.cast_mul, mul_comm]
    _ = (f ^ n) ((e ^ m) v) := LinearMap.congr_fun (hc.pow_pow m n).eq v
    _ = ((m.factorial * n.factorial : ℕ) : ℤ) • fn n (em m v) := by
        rw [hem, map_zsmul, hfn, smul_smul, Nat.cast_mul]

end SlTwoCommutation
