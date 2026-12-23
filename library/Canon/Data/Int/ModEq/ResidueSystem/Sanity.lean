import Canon.Data.Int.ModEq.ResidueSystem
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace IntModEqResidueSystemSanity

open Polynomial

/-- For every `n ≥ 1`, `{0, 1, …, n − 1}` is a complete set of residues modulo `n`.
Catalogue: nt-def-complete-set-of-residues. -/
theorem isCompleteResidueSystem_Ico (n : ℕ) (hn : n ≠ 0) :
    Int.IsCompleteResidueSystem n (Set.Ico (0 : ℤ) n) := by
  have : NeZero n := ⟨hn⟩
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro a ha b hb hab
    dsimp only at hab
    rwa [ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.emod_eq_of_lt ha.1 ha.2,
      Int.emod_eq_of_lt hb.1 hb.2] at hab
  · intro x _
    refine ⟨(x.val : ℤ), ⟨by omega, by exact_mod_cast ZMod.val_lt x⟩, ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Modulo `5`, the set `{0, 1, −1, 2, −2}` is a complete set of residues.
Catalogue: nt-def-complete-set-of-residues. -/
theorem isCompleteResidueSystem_five :
    Int.IsCompleteResidueSystem 5 {0, 1, -1, 2, -2} := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro a ha b hb hab
    dsimp only at hab
    rw [ZMod.intCast_eq_intCast_iff, Int.ModEq] at hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    omega
  · intro x _
    have hv := ZMod.val_lt x
    refine ⟨if x.val ≤ 2 then (x.val : ℤ) else (x.val : ℤ) - 5, ?_, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs <;> omega
    · dsimp only
      conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
      rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
      split_ifs <;> omega

/-- Modulo `5`, neither `{0, 1, 2, 3}` (the class of `4` is missed) nor `{0, 1, 2, 3, 4, 5}` (the
class of `0` is hit twice) is a complete set of residues.
Catalogue: nt-def-complete-set-of-residues. -/
theorem not_isCompleteResidueSystem_five :
    ¬ Int.IsCompleteResidueSystem 5 {0, 1, 2, 3} ∧
      ¬ Int.IsCompleteResidueSystem 5 {0, 1, 2, 3, 4, 5} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, hr4⟩ := Set.BijOn.surjOn h (Set.mem_univ ((4 : ℤ) : ZMod 5))
    dsimp only at hr4
    rw [ZMod.intCast_eq_intCast_iff, Int.ModEq] at hr4
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    omega
  · have h05 := Set.BijOn.injOn h (by simp : (0 : ℤ) ∈ ({0, 1, 2, 3, 4, 5} : Set ℤ))
      (by simp : (5 : ℤ) ∈ ({0, 1, 2, 3, 4, 5} : Set ℤ))
      ((ZMod.intCast_eq_intCast_iff 0 5 5).2 (by unfold Int.ModEq; omega))
    omega

/-- Modulo `0` (where `ℤ/0ℤ = ℤ` and every class is a singleton) the only complete set of
residues is `ℤ` itself.
Catalogue: nt-def-complete-set-of-residues. -/
theorem isCompleteResidueSystem_zero_iff (R : Set ℤ) :
    Int.IsCompleteResidueSystem 0 R ↔ R = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨r, hr, hra⟩ := Set.BijOn.surjOn h (Set.mem_univ (Int.cast a : ZMod 0))
    dsimp only at hra
    rw [ZMod.intCast_eq_intCast_iff, Int.ModEq, Nat.cast_zero, Int.emod_zero,
      Int.emod_zero] at hra
    rwa [← hra]
  · rintro rfl
    refine ⟨fun _ _ => Set.mem_univ _, fun a _ b _ hab => ?_,
      fun x _ => ⟨(ZMod.cast x : ℤ), Set.mem_univ _, ZMod.intCast_zmod_cast x⟩⟩
    dsimp only at hab
    rwa [ZMod.intCast_eq_intCast_iff, Int.ModEq, Nat.cast_zero, Int.emod_zero,
      Int.emod_zero] at hab

/-- Mathlib's reduced representation `num r / denom r` expresses every rational function `r` in
lowest terms.
Catalogue: nt-def-fraction-in-lowest-terms-2. -/
theorem isLowestTerms_num_denom {K : Type*} [Field K] (r : RatFunc K) :
    RatFunc.IsLowestTerms r r.num r.denom :=
  ⟨RatFunc.denom_ne_zero r, RatFunc.isCoprime_num_denom r, RatFunc.num_div_denom r⟩

/-- Over `ℚ`, `(X² − 1)/(X² − X)` is `(X + 1)/X` in lowest terms, and the unreduced fraction
`(X² − 1)/(X² − X)` is not in lowest terms (both terms are divisible by `X − 1`).
Catalogue: nt-def-fraction-in-lowest-terms-2. -/
theorem isLowestTerms_test :
    RatFunc.IsLowestTerms
        (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 1) / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - X))
        (X + 1) X ∧
      ¬ RatFunc.IsLowestTerms
        (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 1) / algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - X))
        (X ^ 2 - 1) (X ^ 2 - X) := by
  have hX : (X : ℚ[X]) ≠ 0 := X_ne_zero
  have hX2 : (X ^ 2 - X : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 2) h
    norm_num at this
  refine ⟨⟨hX, ⟨1, -1, by ring⟩, ?_⟩, ?_⟩
  · rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hX) (RatFunc.algebraMap_ne_zero hX2),
      ← map_mul, ← map_mul]
    congr 1
    ring
  · rintro ⟨-, hcop, -⟩
    apply Polynomial.not_isUnit_X_sub_C (1 : ℚ)
    exact hcop.isUnit_of_dvd' ⟨X + 1, by rw [C_1]; ring⟩ ⟨X, by rw [C_1]; ring⟩

/-- A lowest-terms expression is not normalised: `2(X + 1)/2X` expresses `(X + 1)/X` in lowest
terms over `ℚ`, the denominator `2X` not being monic.
Catalogue: nt-def-fraction-in-lowest-terms-2. -/
theorem isLowestTerms_unit_multiple :
    RatFunc.IsLowestTerms
      (algebraMap ℚ[X] (RatFunc ℚ) (X + 1) / algebraMap ℚ[X] (RatFunc ℚ) X)
      (C 2 * (X + 1)) (C 2 * X) := by
  have hu : IsUnit (C (2 : ℚ)) := Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 two_ne_zero)
  refine ⟨mul_ne_zero hu.ne_zero X_ne_zero,
    (isCoprime_mul_unit_left hu _ _).2 ⟨1, -1, by ring⟩, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hu.ne_zero)]

/-- The zero denominator is excluded: `1/0` is not an expression of `0` in lowest terms (although
`1` and `0` are coprime and `1/0 = 0` in the field `ℚ(X)`).
Catalogue: nt-def-fraction-in-lowest-terms-2. -/
theorem not_isLowestTerms_zero_denom : ¬ RatFunc.IsLowestTerms (0 : RatFunc ℚ) 1 0 := by
  rintro ⟨h, -, -⟩
  exact h rfl

/-- The sequence `7, 7, 7, 1, 0, 1, 0, …` (three leading terms, then period `2`). -/
def seq : ℕ → ℕ := fun n => if n < 3 then 7 else n % 2

/-- The sequence `7, 7, 7, 1, 0, 1, 0, …` has pre-period `3`: its first three terms lie outside
the periodic part.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem prePeriod_seq : Function.prePeriod seq = 3 := by
  have h32 : Function.IsPeriodicFrom seq 3 2 :=
    ⟨by norm_num, fun n hn => by simp only [seq]; split_ifs <;> omega⟩
  unfold Function.prePeriod
  refine le_antisymm (Nat.sInf_le ⟨2, h32⟩) (le_csInf ⟨3, 2, h32⟩ ?_)
  rintro k ⟨ℓ, hℓ, hk⟩
  by_contra hlt
  have h2 := hk 2 (by omega)
  simp only [seq] at h2
  split_ifs at h2 <;> omega

/-- The sequence `7, 7, 7, 1, 0, 1, 0, …` has period `2`.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem eventualPeriod_seq : Function.eventualPeriod seq = 2 := by
  have h32 : Function.IsPeriodicFrom seq 3 2 :=
    ⟨by norm_num, fun n hn => by simp only [seq]; split_ifs <;> omega⟩
  unfold Function.eventualPeriod
  refine le_antisymm (Nat.sInf_le ⟨3, h32⟩) (le_csInf ⟨2, 3, h32⟩ ?_)
  rintro ℓ ⟨k, hℓ, hk⟩
  by_contra hlt
  obtain rfl : ℓ = 1 := by omega
  have h1 := hk (k + 3) (by omega)
  simp only [seq] at h1
  split_ifs at h1 <;> omega

/-- The sequence `7, 7, 7, 1, 0, 1, 0, …` is ultimately periodic, and the sequence `0, 1, 2, …` is
not.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem isEventuallyPeriodic_seq_not_id :
    Function.IsEventuallyPeriodic seq ∧ ¬ Function.IsEventuallyPeriodic (id : ℕ → ℕ) := by
  refine ⟨⟨3, 2, by norm_num, fun n hn => by simp only [seq]; split_ifs <;> omega⟩, ?_⟩
  rintro ⟨k, ℓ, hℓ, hk⟩
  have h := hk k le_rfl
  simp only [id] at h
  omega

/-- A sequence is purely periodic exactly when it is periodic in Mathlib's sense,
`f (n + c) = f n` for all `n`, for some `c > 0`.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem isPurelyPeriodic_iff_periodic {α : Type*} (f : ℕ → α) :
    Function.IsPurelyPeriodic f ↔ ∃ c, 0 < c ∧ Function.Periodic f c := by
  constructor
  · rintro ⟨ℓ, hℓ, h⟩
    exact ⟨ℓ, hℓ, fun n => h n (Nat.zero_le n)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun n _ => h n⟩

/-- The junk value of the period: a sequence is ultimately periodic exactly when its period is
positive, so `eventualPeriod f = 0` exactly on sequences that are not ultimately periodic.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem isEventuallyPeriodic_iff_eventualPeriod_pos {α : Type*} (f : ℕ → α) :
    Function.IsEventuallyPeriodic f ↔ 0 < Function.eventualPeriod f := by
  unfold Function.eventualPeriod Function.IsEventuallyPeriodic
  rw [Nat.pos_iff_ne_zero, Ne, Nat.sInf_eq_zero]
  constructor
  · rintro ⟨k, ℓ, hkℓ⟩ (⟨k', h0, -⟩ | h)
    · exact lt_irrefl 0 h0
    · exact (Set.eq_empty_iff_forall_notMem.1 h) ℓ ⟨k, hkℓ⟩
  · intro h
    by_contra hne
    exact h (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun ℓ ⟨k, hk⟩ => hne ⟨k, ℓ, hk⟩))

/-- A constant sequence `a, a, a, …` is purely periodic, with period `1` and pre-period `0`.
Catalogue: nt-def-eventually-periodic-sequence. -/
theorem const_isPurelyPeriodic_eventualPeriod_prePeriod {α : Type*} (a : α) :
    Function.IsPurelyPeriodic (fun _ : ℕ => a) ∧
      Function.eventualPeriod (fun _ : ℕ => a) = 1 ∧
      Function.prePeriod (fun _ : ℕ => a) = 0 := by
  have h01 : Function.IsPeriodicFrom (fun _ : ℕ => a) 0 1 := ⟨Nat.one_pos, fun _ _ => rfl⟩
  refine ⟨⟨1, h01⟩, ?_, Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨1, h01⟩)⟩
  unfold Function.eventualPeriod
  refine le_antisymm (Nat.sInf_le ⟨0, h01⟩) (le_csInf ⟨1, 0, h01⟩ ?_)
  rintro ℓ ⟨k, hℓ, -⟩
  exact hℓ

/-- Modulo `5`: `δ(2, 7) = 1`, `δ(2, 3) = 0` and `δ(−3, 2) = 1`.
Catalogue: nt-not-kronecker-delta. -/
theorem deltaMod_five :
    Int.deltaMod 5 2 7 = 1 ∧ Int.deltaMod 5 2 3 = 0 ∧ Int.deltaMod 5 (-3) 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Modulo `0` the delta is the ordinary Kronecker delta: `δ(n, m) = 1` iff `n = m`.
Catalogue: nt-not-kronecker-delta. -/
theorem deltaMod_zero (n m : ℤ) : Int.deltaMod 0 n m = if n = m then 1 else 0 := by
  unfold Int.deltaMod
  by_cases h : n = m
  · subst h
    rw [if_pos (Int.ModEq.refl n), if_pos rfl]
  · rw [if_neg h, if_neg]
    intro h'
    rw [Int.ModEq, Int.emod_zero, Int.emod_zero] at h'
    exact h h'

/-- For `p ≥ 1` and every integer `n`, `∑_{m=0}^{p−1} δ(n, m) = 1`: exactly one element of the
complete set of residues `{0, …, p − 1}` is congruent to `n`.
Catalogue: nt-not-kronecker-delta. -/
theorem sum_range_deltaMod (p : ℕ) (hp : 0 < p) (n : ℤ) :
    ∑ m ∈ Finset.range p, Int.deltaMod p n m = 1 := by
  have h2 := Int.emod_nonneg n (by omega : (p : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < p)
  have key : ∀ m ∈ Finset.range p,
      Int.deltaMod p n m = if (n % p).toNat = m then 1 else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have h1 : (m : ℤ) % p = m := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod : n ≡ m [ZMOD p] ↔ (n % p).toNat = m := by
      rw [Int.ModEq, h1]
      generalize n % (p : ℤ) = r at *
      constructor <;> intro h <;> omega
    unfold Int.deltaMod
    by_cases h : (n % p).toNat = m
    · rw [if_pos (hmod.2 h), if_pos h]
    · rw [if_neg (mt hmod.1 h), if_neg h]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq, if_pos]
  rw [Finset.mem_range]
  omega

/-- The endpoints are excluded: `(1, 3) ∩ ℤ = {2}`.
Catalogue: nt-not-notation-for-integer-points-in-an-open-interval. -/
theorem intPointsIoo_one_three : Rat.intPointsIoo 1 3 = {2} := by
  ext x
  simp only [Rat.intPointsIoo, Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (1 : ℤ) < x := by exact_mod_cast h1
    have h2' : x < 3 := by exact_mod_cast h2
    omega
  · rintro rfl
    norm_num

/-- `#((1/2, 7/2) ∩ ℤ) = 3`, the integer points being `1, 2, 3`.
Catalogue: nt-not-notation-for-integer-points-in-an-open-interval. -/
theorem ncard_intPointsIoo_half : (Rat.intPointsIoo (1 / 2) (7 / 2)).ncard = 3 := by
  have h : Rat.intPointsIoo (1 / 2) (7 / 2) = {1, 2, 3} := by
    ext x
    simp only [Rat.intPointsIoo, Set.mem_preimage, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (0 : ℤ) < x := by
        by_contra hx
        have : (x : ℚ) ≤ 0 := by exact_mod_cast not_lt.mp hx
        linarith
      have h2' : x < 4 := by
        by_contra hx
        have : (4 : ℚ) ≤ x := by exact_mod_cast not_lt.mp hx
        linarith
      omega
    · rintro (rfl | rfl | rfl) <;> norm_num
  rw [h, Set.ncard_eq_three]
  exact ⟨1, 2, 3, by norm_num, by norm_num, by norm_num, rfl⟩

/-- When `b ≤ a` the open interval `(a, b)` contains no integer.
Catalogue: nt-not-notation-for-integer-points-in-an-open-interval. -/
theorem intPointsIoo_eq_empty {a b : ℚ} (h : b ≤ a) : Rat.intPointsIoo a b = ∅ := by
  ext x
  simp only [Rat.intPointsIoo, Set.mem_preimage, Set.mem_Ioo, Set.mem_empty_iff_false,
    iff_false, not_and, not_lt]
  intro hx
  linarith

/-- `(a, b) ∩ ℤ` is finite (it lies in `(⌊a⌋, ⌈b⌉)`), so its cardinality is meaningful.
Catalogue: nt-not-notation-for-integer-points-in-an-open-interval. -/
theorem finite_intPointsIoo (a b : ℚ) : (Rat.intPointsIoo a b).Finite :=
  (Set.finite_Ioo ⌊a⌋ ⌈b⌉).subset fun x (hx : a < (x : ℚ) ∧ (x : ℚ) < b) =>
    ⟨Int.floor_lt.2 hx.1, Int.lt_ceil.2 hx.2⟩

end IntModEqResidueSystemSanity
