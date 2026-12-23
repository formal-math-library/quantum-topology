import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Group

/-!
# The symmetric group is the Coxeter group of type `A`

Mathlib has the Coxeter matrix `CoxeterMatrix.A n` and the universal property of a Coxeter
system, but not the isomorphism of the Coxeter group of type `A n` with the symmetric group on
`n + 1` letters. This file proves it.

## Main results

* `Equiv.Perm.coxeterSystem n`: the Coxeter system on `Equiv.Perm (Fin (n + 1))`, with simple
  reflections the adjacent transpositions `Equiv.swap i.castSucc i.succ`.
* `Equiv.Perm.exists_lift_of_coxeter_relations`: involutions `h i` of a group with far commutation
  and the braid relation extend to a homomorphism from the symmetric group.

## Proof

Write `W n` for the Coxeter group and `s j` for its generators. Each `w : W (n + 1)` factors as
`ι n w' * d (n + 1) m` with `w' : W n` and `d (n + 1) m` the descending word
`s n ⋯ s (n + 1 - m)` (`SymmetricCoxeter.exists_coset`). The permutation attached to such a
factorisation carries the letter `n + 1 - m` to the last letter, hence is trivial only when
`m = 0`; injectivity follows by induction on `n`.
-/

namespace SymmetricCoxeter

section Group

variable {G : Type*} [Group G] {a b : G}

/-- For two involutions, `(a * b) ^ 2 = 1` says that they commute. -/
theorem mul_pow_two_eq_one_iff (ha : a * a = 1) (hb : b * b = 1) :
    (a * b) ^ 2 = 1 ↔ a * b = b * a := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  rw [pow_two]
  constructor
  · intro h
    have h2 := eq_inv_of_mul_eq_one_left h
    rw [mul_inv_rev, ha', hb'] at h2
    exact h2
  · intro h
    calc a * b * (a * b) = a * b * (b * a) := by rw [h]
      _ = a * (b * b) * a := by group
      _ = 1 := by rw [hb, mul_one, ha]

/-- For two involutions, `(a * b) ^ 3 = 1` is the braid relation `a * b * a = b * a * b`. -/
theorem mul_pow_three_eq_one_iff (ha : a * a = 1) (hb : b * b = 1) :
    (a * b) ^ 3 = 1 ↔ a * b * a = b * a * b := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  constructor
  · intro h
    have h1 : a * b * a * (b * a * b) = 1 := by
      rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h2 := eq_inv_of_mul_eq_one_left h1
    rw [mul_inv_rev, mul_inv_rev, ha', hb'] at h2
    rw [h2]; group
  · intro h
    calc (a * b) ^ 3 = a * b * a * (b * a * b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = b * a * b * (b * a * b) := by rw [h]
      _ = b * a * (b * b) * a * b := by group
      _ = b * (a * a) * b := by rw [hb]; group
      _ = 1 := by rw [ha, mul_one, hb]

end Group

open CoxeterSystem

/-- The Coxeter group of type `A n` (`n` generators). -/
abbrev W (n : ℕ) : Type := (CoxeterMatrix.A n).Group

/-- The canonical Coxeter system on `W n`. -/
abbrev cs (n : ℕ) : CoxeterSystem (CoxeterMatrix.A n) (W n) := (CoxeterMatrix.A n).toCoxeterSystem

/-- The `j`-th simple reflection of `W n`, indexed by a natural number (`1` out of range). -/
noncomputable def s (n j : ℕ) : W n := if h : j < n then (cs n).simple ⟨j, h⟩ else 1

/-- In range, `s n j` is the simple reflection of index `j`. -/
theorem s_of_lt {n j : ℕ} (h : j < n) : s n j = (cs n).simple ⟨j, h⟩ := by
  simp [s, h]

/-- The generators are involutions. -/
theorem s_mul_self (n j : ℕ) : s n j * s n j = 1 := by
  unfold s
  split_ifs with h
  · exact (cs n).simple_mul_simple_self _
  · simp

/-- The entries of the Coxeter matrix of type `A`. -/
theorem A_apply (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.A n i j = if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 :=
  rfl

/-- Generators whose indices differ by at least two commute. -/
theorem s_comm {n j k : ℕ} (h : j + 1 < k) : s n j * s n k = s n k * s n j := by
  by_cases hk : k < n
  · have hj : j < n := by omega
    rw [← mul_pow_two_eq_one_iff (s_mul_self n j) (s_mul_self n k), s_of_lt hj, s_of_lt hk]
    have := (cs n).simple_mul_simple_pow ⟨j, hj⟩ ⟨k, hk⟩
    rw [A_apply] at this
    have h1 : (⟨j, hj⟩ : Fin n) ≠ ⟨k, hk⟩ := by
      intro h'; have := Fin.mk.inj h'; omega
    rw [if_neg h1, if_neg (by simp; omega)] at this
    exact this
  · simp [s, hk]

/-- Consecutive generators satisfy the braid relation. -/
theorem s_braid {n j : ℕ} (h : j + 1 < n) :
    s n j * s n (j + 1) * s n j = s n (j + 1) * s n j * s n (j + 1) := by
  have hj : j < n := by omega
  rw [← mul_pow_three_eq_one_iff (s_mul_self n j) (s_mul_self n (j + 1)), s_of_lt hj, s_of_lt h]
  have := (cs n).simple_mul_simple_pow ⟨j, hj⟩ ⟨j + 1, h⟩
  rw [A_apply] at this
  have h1 : (⟨j, hj⟩ : Fin n) ≠ ⟨j + 1, h⟩ := by
    intro h'; have := Fin.mk.inj h'; omega
  rw [if_neg h1, if_pos (by simp)] at this
  exact this

/-- `d n m = s_{n-1} s_{n-2} ⋯ s_{n-m}`, the descending product of the last `m` generators. -/
noncomputable def d (n : ℕ) : ℕ → W n
  | 0 => 1
  | m + 1 => d n m * s n (n - (m + 1))

/-- A generator of index below `n - m - 1` commutes with the descending product `d n m`. -/
theorem d_comm {n : ℕ} (m j : ℕ) (h : j + m + 1 < n) : d n m * s n j = s n j * d n m := by
  induction m with
  | zero => simp [d]
  | succ m ih =>
    have h1 : j + 1 < n - (m + 1) := by omega
    rw [d, mul_assoc, ← s_comm h1, ← mul_assoc, ih (by omega), mul_assoc]

/-- A generator of index `j` above `n - m` passes through the descending product `d n m` and
comes out as the generator of index `j - 1`. -/
theorem d_shift {n : ℕ} (m j : ℕ) (hm : m ≤ n) (h1 : n - m < j) (h2 : j < n) :
    d n m * s n j = s n (j - 1) * d n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hk : n - (m + 1) = j - 1
    · -- smallest index is j - 1, so m ≥ 1
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e1 : n - (m' + 1) = j := by omega
      have e2 : n - (m' + 1 + 1) = j - 1 := by omega
      have hb := s_braid (n := n) (j := j - 1) (by omega)
      have e3 : j - 1 + 1 = j := by omega
      rw [e3] at hb
      rw [d, d, e1, e2]
      calc d n m' * s n j * s n (j - 1) * s n j
          = d n m' * (s n j * s n (j - 1) * s n j) := by group
        _ = d n m' * (s n (j - 1) * s n j * s n (j - 1)) := by rw [hb]
        _ = d n m' * s n (j - 1) * s n j * s n (j - 1) := by group
        _ = s n (j - 1) * d n m' * s n j * s n (j - 1) := by rw [d_comm m' (j - 1) (by omega)]
        _ = s n (j - 1) * (d n m' * s n j * s n (j - 1)) := by group
    · have hlt : n - (m + 1) + 1 < j := by omega
      rw [d, mul_assoc, s_comm hlt, ← mul_assoc, ih (by omega) (by omega), mul_assoc]


/-- The Coxeter matrix of type `A (n + 1)` restricts to that of type `A n`. -/
theorem A_castSucc (n : ℕ) (i j : Fin n) :
    CoxeterMatrix.A (n + 1) i.castSucc j.castSucc = CoxeterMatrix.A n i j := by
  simp [A_apply, Fin.castSucc_inj]

/-- The inclusion of `W n` into `W (n + 1)` on the first `n` generators. -/
noncomputable def ι (n : ℕ) : W n →* W (n + 1) :=
  (cs n).lift ⟨fun i => (cs (n + 1)).simple i.castSucc, fun i j => by
    have := (cs (n + 1)).simple_mul_simple_pow i.castSucc j.castSucc
    rwa [A_castSucc] at this⟩

/-- The inclusion sends the `i`-th generator to the `i`-th generator. -/
theorem ι_simple (n : ℕ) (i : Fin n) : ι n ((cs n).simple i) = (cs (n + 1)).simple i.castSucc :=
  (cs n).lift_apply_simple _ i

/-- The inclusion sends `s n j` to `s (n + 1) j`. -/
theorem ι_s {n j : ℕ} (h : j < n) : ι n (s n j) = s (n + 1) j := by
  rw [s_of_lt h, s_of_lt (by omega : j < n + 1), ι_simple]
  rfl

/-- Coset decomposition: each `w : W (n + 1)` factors as `ι n w' * d (n + 1) m` with `w' : W n`
and `m ≤ n + 1`. -/
theorem exists_coset (n : ℕ) (w : W (n + 1)) :
    ∃ w' : W n, ∃ m, m ≤ n + 1 ∧ w = ι n w' * d (n + 1) m := by
  refine (cs (n + 1)).simple_induction_right
    (p := fun w => ∃ w' : W n, ∃ m, m ≤ n + 1 ∧ w = ι n w' * d (n + 1) m) w
    ⟨1, 0, by omega, by simp [d]⟩ ?_
  rintro w i ⟨w', m, hm, rfl⟩
  have hi : (cs (n + 1)).simple i = s (n + 1) i := by rw [s_of_lt i.2]
  rw [hi]
  rcases lt_trichotomy ((i : ℕ) + m + 1) (n + 1) with h | h | h
  · have hin : (i : ℕ) < n := by omega
    refine ⟨w' * s n i, m, hm, ?_⟩
    rw [map_mul, ι_s hin, mul_assoc, d_comm m i h, mul_assoc]
  · refine ⟨w', m + 1, by omega, ?_⟩
    have e : n + 1 - (m + 1) = i := by omega
    rw [d, e, mul_assoc]
  · by_cases h' : n + 1 - m = i
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      refine ⟨w', m', by omega, ?_⟩
      rw [d, h', mul_assoc, mul_assoc, s_mul_self, mul_one]
    · have hin : (i : ℕ) - 1 < n := by omega
      refine ⟨w' * s n (i - 1), m, hm, ?_⟩
      rw [map_mul, ι_s hin, mul_assoc, d_shift m i hm (by omega) i.2, mul_assoc]

open Equiv

/-- Two transpositions with one common letter satisfy the braid relation. -/
theorem swap_braid {α : Type*} [DecidableEq α] {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : swap p q * swap q r * swap p q = swap q r * swap p q * swap q r := by
  have h1 : swap p q * swap q r * swap p q = swap p r :=
    calc swap p q * swap q r * swap p q = swap p q * swap q r * (swap p q)⁻¹ := by rw [swap_inv]
      _ = swap (swap p q q) (swap p q r) := (swap_apply_apply _ _ _).symm
      _ = swap p r := by rw [swap_apply_right, swap_apply_of_ne_of_ne hpr.symm hqr.symm]
  have h2 : swap q r * swap p q * swap q r = swap p r :=
    calc swap q r * swap p q * swap q r = swap q r * swap p q * (swap q r)⁻¹ := by rw [swap_inv]
      _ = swap (swap q r p) (swap q r q) := (swap_apply_apply _ _ _).symm
      _ = swap p r := by rw [swap_apply_left, swap_apply_of_ne_of_ne hpq hpr]
  rw [h1, h2]


/-- The adjacent transpositions of `Fin (n + 1)` satisfy the Coxeter relations of type `A n`. -/
theorem isLiftable_swap (n : ℕ) :
    (CoxeterMatrix.A n).IsLiftable fun i : Fin n => swap i.castSucc i.succ := by
  intro i j
  rw [A_apply]
  by_cases hij : i = j
  · subst hij
    simp
  rw [if_neg hij]
  have hne : ∀ k : Fin n, k.castSucc ≠ k.succ := fun k => (Fin.castSucc_lt_succ (i := k)).ne
  by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
  · rw [if_pos hadj, mul_pow_three_eq_one_iff (swap_mul_self _ _) (swap_mul_self _ _)]
    rcases hadj with h | h
    · have e : i.castSucc = j.succ := Fin.ext (by simp; omega)
      rw [e, swap_comm j.succ i.succ, swap_comm j.castSucc j.succ]
      have h1 : i.succ ≠ j.succ := fun h' => hij (Fin.succ_injective _ h')
      have h2 : i.succ ≠ j.castSucc := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      exact swap_braid h1 h2 (hne j).symm
    · have e : j.castSucc = i.succ := Fin.ext (by simp; omega)
      rw [e]
      have h1 : i.castSucc ≠ j.succ := by
        intro h'; have := congrArg Fin.val h'; simp at this; omega
      have h2 : i.succ ≠ j.succ := fun h' => hij (Fin.succ_injective _ h')
      exact swap_braid (hne i) h1 h2
  · rw [if_neg hadj, mul_pow_two_eq_one_iff (swap_mul_self _ _) (swap_mul_self _ _)]
    refine (Perm.disjoint_swap_swap ?_).commute
    have h1 : i.castSucc ≠ j.castSucc := fun h' => hij (Fin.castSucc_injective _ h')
    have h2 : i.succ ≠ j.succ := fun h' => hij (Fin.succ_injective _ h')
    have h3 : i.castSucc ≠ j.succ := by
      intro h'; have := congrArg Fin.val h'; simp at this; omega
    have h4 : i.succ ≠ j.castSucc := by
      intro h'; have := congrArg Fin.val h'; simp at this; omega
    simp [hne i, hne j, h1, h2, h3, h4]

/-- The natural map from the Coxeter group of type `A n` to the symmetric group on `n + 1`
letters. -/
noncomputable def π (n : ℕ) : W n →* Perm (Fin (n + 1)) :=
  (cs n).lift ⟨_, isLiftable_swap n⟩

/-- The natural map sends the `i`-th generator to the transposition of `i` and `i + 1`. -/
theorem π_simple (n : ℕ) (i : Fin n) : π n ((cs n).simple i) = swap i.castSucc i.succ :=
  (cs n).lift_apply_simple _ i

/-- The natural maps are compatible with the inclusions: on the first `n + 1` letters the image
of `ι n w` acts as the image of `w`. -/
theorem π_ι (n : ℕ) (w : W n) (v : Fin (n + 1)) :
    π (n + 1) (ι n w) v.castSucc = (π n w v).castSucc := by
  induction w using (cs n).simple_induction generalizing v with
  | simple i =>
    rw [ι_simple, π_simple, π_simple, Fin.succ_castSucc]
    exact (Fin.castSucc_injective _).swap_apply _ _ _
  | one => simp
  | mul a b iha ihb => simp [map_mul, Perm.mul_apply, iha, ihb]

/-- The image of `ι n w` fixes the last letter. -/
theorem π_ι_last (n : ℕ) (w : W n) : π (n + 1) (ι n w) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  induction w using (cs n).simple_induction with
  | simple i =>
    rw [ι_simple, π_simple]
    refine swap_apply_of_ne_of_ne ?_ ?_
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  | one => simp
  | mul a b iha ihb => simp [map_mul, Perm.mul_apply, iha, ihb]

/-- The image of the descending product `d n m` sends the letter `n - m` to the last letter. -/
theorem π_d (n m : ℕ) (hm : m ≤ n) :
    π n (d n m) ⟨n - m, by omega⟩ = Fin.last n := by
  induction m with
  | zero => simp [d]; rfl
  | succ m ih =>
    have hlt : n - (m + 1) < n := by omega
    rw [d, map_mul, Perm.mul_apply, s_of_lt hlt, π_simple]
    have e1 : (⟨n - (m + 1), by omega⟩ : Fin (n + 1)) = (⟨n - (m + 1), hlt⟩ : Fin n).castSucc := rfl
    have e2 : (⟨n - (m + 1), hlt⟩ : Fin n).succ = ⟨n - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1, swap_apply_left, e2]
    exact ih (by omega)

/-- The natural map from the Coxeter group of type `A n` to the symmetric group is injective. -/
theorem π_injective (n : ℕ) : Function.Injective (π n) := by
  induction n with
  | zero =>
    have h1 : ∀ w : W 0, w = 1 := fun w => by
      induction w using (cs 0).simple_induction with
      | simple i => exact i.elim0
      | one => rfl
      | mul a b iha ihb => rw [iha, ihb, mul_one]
    intro a b _
    rw [h1 a, h1 b]
  | succ n ih =>
    rw [injective_iff_map_eq_one]
    intro w hw
    obtain ⟨w', m, hm, rfl⟩ := exists_coset n w
    have h1 := π_d (n + 1) m hm
    have h2 : π (n + 1) (ι n w' * d (n + 1) m) ⟨n + 1 - m, by omega⟩ = Fin.last (n + 1) := by
      rw [map_mul, Perm.mul_apply, h1, π_ι_last]
    rw [hw] at h2
    have hm0 : m = 0 := by
      have := congrArg Fin.val h2
      simp at this
      omega
    subst hm0
    simp only [d, mul_one] at hw ⊢
    have h3 : π n w' = 1 := by
      ext v
      have := π_ι n w' v
      rw [hw] at this
      simp at this
      simp [← this]
    rw [(injective_iff_map_eq_one _).mp ih w' h3, map_one]

/-- The natural map from the Coxeter group of type `A n` to the symmetric group is surjective. -/
theorem π_surjective (n : ℕ) : Function.Surjective (π n) := by
  rw [← MonoidHom.mrange_eq_top, eq_top_iff, ← Perm.mclosure_swap_castSucc_succ n,
    Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨(cs n).simple i, π_simple n i⟩

end SymmetricCoxeter

namespace Equiv.Perm

open SymmetricCoxeter

/-- The symmetric group on `n + 1` letters is a Coxeter group of type `A n`, the `i`-th simple
reflection being the adjacent transposition of `i` and `i + 1`. -/
noncomputable def coxeterSystem (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.A n) (Perm (Fin (n + 1))) :=
  ⟨(MulEquiv.ofBijective (π n) ⟨π_injective n, π_surjective n⟩).symm⟩

/-- The simple reflections of `Equiv.Perm.coxeterSystem` are the adjacent transpositions. -/
theorem coxeterSystem_simple (n : ℕ) (i : Fin n) :
    (coxeterSystem n).simple i = swap i.castSucc i.succ :=
  π_simple n i

/-- Elements `h i` of a group that satisfy the Coxeter relations of type `A n` (involutions,
far commutation, braid relation) define a homomorphism from the symmetric group on `n + 1`
letters that sends the adjacent transposition of `i` and `i + 1` to `h i`. -/
theorem exists_lift_of_coxeter_relations {H : Type*} [Group H] {n : ℕ} (h : Fin n → H)
    (hsq : ∀ i, h i * h i = 1)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → h i * h j = h j * h i)
    (hbraid : ∀ i j : Fin n, (i : ℕ) + 1 = j → h i * h j * h i = h j * h i * h j) :
    ∃ φ : Perm (Fin (n + 1)) →* H, ∀ i : Fin n, φ (swap i.castSucc i.succ) = h i := by
  have hl : (CoxeterMatrix.A n).IsLiftable h := by
    intro i j
    rw [A_apply]
    by_cases hij : i = j
    · subst hij
      simp [hsq]
    rw [if_neg hij]
    by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
    · rw [if_pos hadj, mul_pow_three_eq_one_iff (hsq _) (hsq _)]
      rcases hadj with h' | h'
      · exact (hbraid j i h').symm
      · exact hbraid i j h'
    · rw [if_neg hadj, mul_pow_two_eq_one_iff (hsq _) (hsq _)]
      have hne : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h')
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact hcomm i j (by omega)
      · exact (hcomm j i (by omega)).symm
  refine ⟨(coxeterSystem n).lift ⟨h, hl⟩, fun i => ?_⟩
  rw [← coxeterSystem_simple]
  exact (coxeterSystem n).lift_apply_simple hl i

end Equiv.Perm
