import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Fin.Basic

/-!
# Exponent sum and permutation of the Garside element, and fractions of positive braids

For the Garside element `Δ_n` of the braid group on `n` strands this file proves:

* `Braid.garside_inv_mul_σ_mul_garside`: conjugation by `Δ_n` is the symmetry
  `σ i ↦ σ (n - 2 - i)`;
* `Braid.exists_garside_pow_mul_mem`: every braid becomes positive after multiplication by a
  power of `Δ_n`;
* `Braid.toAdd_exponentSum_garside`: the exponent sum of `Δ_n` is `n (n - 1) / 2`;
* `Braid.toPerm_garside`: the permutation of `Δ_n` is the reversal `i ↦ n - 1 - i`;
* `Braid.garside_eq_prod_ascending`: `Δ_n` is the product of the ascending blocks
  `(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`.

It starts with `Braid.BraidGroup.toPerm_σ_apply_val`, the value at a point of the permutation of
a generator as a single formula by cases that `omega` can work with.
-/

namespace Braid

variable {n : ℕ}

namespace BraidGroup

/-- The value at a point `x` of the permutation of the generator `σ i`, as a natural number:
`i + 1` at `i`, `i` at `i + 1`, and `x` elsewhere. -/
theorem toPerm_σ_apply_val (i : Fin (n - 1)) (x : Fin n) :
    (toPerm n (σ i) x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  by_cases h1 : x.val = i.val
  · have hx : x = ⟨i.val, by omega⟩ := Fin.ext h1
    rw [if_pos h1, hx, toPerm_σ_apply_left]
  · by_cases h2 : x.val = i.val + 1
    · have hx : x = ⟨i.val + 1, by omega⟩ := Fin.ext h2
      rw [if_neg h1, if_pos h2, hx, toPerm_σ_apply_right]
    · rw [if_neg h1, if_neg h2, toPerm_σ_apply_of_ne i x h1 h2]

end BraidGroup

/-- Conjugation by the Garside element is the symmetry `σ i ↦ σ (n - 2 - i)`. -/
theorem garside_inv_mul_σ_mul_garside (i : Fin (n - 1)) :
    (garside n)⁻¹ * BraidGroup.σ i * garside n = BraidGroup.σ i.rev := by
  rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]

/-- A positive braid can be moved across a power of the Garside element and stays positive. -/
theorem exists_garside_pow_mul_eq {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) (j : ℕ) :
    ∃ y ∈ positiveSubmonoid n, garside n ^ j * x = y * garside n ^ j := by
  rw [← genSubmonoid_σNat] at hx
  obtain ⟨y, hy, h⟩ := (artinFamily_σNat n).exists_halfTwist_pow_mul le_rfl j hx
  rw [genSubmonoid_σNat] at hy
  exact ⟨y, hy, by rw [garside_eq_halfTwist, h]⟩

/-- Every positive braid divides a power of the Garside element on the left, with a positive
quotient. -/
theorem exists_mul_eq_garside_pow {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    ∃ r ∈ positiveSubmonoid n, ∃ j : ℕ, x * r = garside n ^ j := by
  rw [← genSubmonoid_σNat] at hx
  obtain ⟨r, hr, j, h⟩ := (artinFamily_σNat n).exists_mul_eq_pow le_rfl hx
  rw [genSubmonoid_σNat] at hr
  exact ⟨r, hr, j, by rw [garside_eq_halfTwist, h]⟩

/-- Every braid becomes positive after multiplication by a power of the Garside element: each
braid is a negative power of `Δ_n` times a positive braid. -/
theorem exists_garside_pow_mul_mem (β : BraidGroup n) :
    ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
  have h : ∀ β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)),
      ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
    intro β hβ
    induction hβ using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨0, by rw [pow_zero, one_mul]; exact σ_mem_positiveSubmonoid i⟩
    | one => exact ⟨0, by rw [pow_zero, one_mul]; exact Submonoid.one_mem _⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨b, hb⟩ := ihz
      obtain ⟨y', hy', h⟩ := exists_garside_pow_mul_eq ha b
      refine ⟨b + a, ?_⟩
      have h1 : garside n ^ (b + a) * (y * z) = y' * (garside n ^ b * z) := by
        rw [pow_add, mul_assoc, ← mul_assoc (garside n ^ a), ← mul_assoc (garside n ^ b), h]
        simp only [mul_assoc]
      rw [h1]
      exact Submonoid.mul_mem _ hy' hb
    | inv y _ ihy =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨r, hr, j, hj⟩ := exists_mul_eq_garside_pow ha
      obtain ⟨r', hr', h⟩ := exists_garside_pow_mul_eq hr j
      refine ⟨j, ?_⟩
      have h1 : y⁻¹ = r * (garside n ^ j)⁻¹ * garside n ^ a := by
        have h2 : r * (garside n ^ j)⁻¹ = (garside n ^ a * y)⁻¹ := by
          rw [eq_comm, inv_eq_iff_mul_eq_one, ← mul_assoc, hj, mul_inv_cancel]
        rw [h2, mul_inv_rev, inv_mul_cancel_right]
      have h3 : garside n ^ j * y⁻¹ = r' * garside n ^ a := by
        rw [h1, ← mul_assoc, ← mul_assoc, h, mul_inv_cancel_right]
      rw [h3]
      exact Submonoid.mul_mem _ hr' (Submonoid.pow_mem _ (garside_mem_positiveSubmonoid n) a)
  exact h β (by rw [BraidGroup.closure_range_σ]; exact Subgroup.mem_top β)

/-! ### Exponent sum -/

/-- A homomorphism to a commutative monoid that takes the value `c` on `s 0, …, s (k - 1)`
takes the value `c ^ k` on their ascending product. -/
theorem map_ascProd_of_forall_eq {M N : Type*} [Monoid M] [CommMonoid N] (φ : M →* N)
    (s : ℕ → M) (c : N) (k : ℕ) (h : ∀ i, i < k → φ (s i) = c) :
    φ (Garside.ascProd s k) = c ^ k := by
  induction k with
  | zero => rw [Garside.ascProd_zero, map_one, pow_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, map_mul, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k), pow_succ]

/-- A homomorphism to a commutative monoid that takes the value `c` on `s 0, …, s (k - 1)`
takes the value `c ^ (0 + 1 + ⋯ + k)` on their half twist. -/
theorem map_halfTwist_of_forall_eq {M N : Type*} [Monoid M] [CommMonoid N] (φ : M →* N)
    (s : ℕ → M) (c : N) (k : ℕ) (h : ∀ i, i < k → φ (s i) = c) :
    φ (Garside.halfTwist s k) = c ^ (∑ i ∈ Finset.range (k + 1), i) := by
  induction k with
  | zero => simp [Garside.halfTwist]
  | succ k ih =>
    rw [Garside.halfTwist_succ, map_mul, map_ascProd_of_forall_eq φ s c (k + 1) h,
      ih fun i hi => h i (Nat.lt_succ_of_lt hi), ← pow_add, Finset.sum_range_succ _ (k + 1),
      add_comm]

/-- The exponent sum of the Garside element `Δ_n` is `n (n - 1) / 2`. -/
theorem toAdd_exponentSum_garside (n : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) =
      ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [garside_eq_halfTwist, map_halfTwist_of_forall_eq (BraidGroup.exponentSum n) (BraidGroup.σNat n)
    (Multiplicative.ofAdd 1) (n - 1) fun i hi => by
      rw [BraidGroup.σNat_of_lt hi, BraidGroup.exponentSum_σ],
    Finset.sum_range_id, ← ofAdd_nsmul, toAdd_ofAdd]
  rcases n with _ | n
  · simp
  · simp [Nat.mul_comm]

/-! ### Permutation -/

/-- The permutation of the `k`-th member of the family of Artin generators, evaluated at a
point and read as a natural number. -/
theorem toPerm_σNat_apply_val {k : ℕ} (hk : k < n - 1) (x : Fin n) :
    (BraidGroup.toPerm n (BraidGroup.σNat n k) x).val =
      if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := by
  rw [BraidGroup.σNat_of_lt hk, BraidGroup.toPerm_σ_apply_val]

/-- The permutation of `σ 0 * ⋯ * σ (k - 1)` is the cycle `k ↦ 0 ↦ 1 ↦ ⋯ ↦ k`. -/
theorem toPerm_ascProd_apply_val {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (BraidGroup.toPerm n (Garside.ascProd (BraidGroup.σNat n) k) x).val =
      if x.val < k then x.val + 1 else if x.val = k then 0 else x.val := by
  induction k generalizing x with
  | zero =>
    rw [Garside.ascProd_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hk' : k < n - 1 := hk
    rw [Garside.ascProd_succ, map_mul, Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hk),
      toPerm_σNat_apply_val hk']
    split_ifs <;> omega

/-- The permutation of the half twist on `σ 0, …, σ (k - 1)` reverses the points `0, …, k`
and fixes the others. -/
theorem toPerm_halfTwist_apply_val {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (BraidGroup.toPerm n (Garside.halfTwist (BraidGroup.σNat n) k) x).val =
      if x.val ≤ k then k - x.val else x.val := by
  induction k generalizing x with
  | zero =>
    rw [Garside.halfTwist_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    rw [Garside.halfTwist_succ, map_mul, Equiv.Perm.mul_apply, toPerm_ascProd_apply_val hk,
      ih (Nat.le_of_succ_le hk)]
    split_ifs <;> omega

/-- The permutation of the Garside element is the reversal `i ↦ n - 1 - i` of the points. -/
theorem toPerm_garside (n : ℕ) : BraidGroup.toPerm n (garside n) = Fin.revPerm := by
  ext x
  rw [garside_eq_halfTwist, toPerm_halfTwist_apply_val le_rfl, Fin.revPerm_apply, Fin.val_rev]
  have := x.isLt
  split_ifs <;> omega

/-! ### The word with ascending blocks -/

/-- The ascending product of the first `a` members of a family is the product of the list of
these members. -/
theorem ascProd_eq_prod_map_range {M : Type*} [Monoid M] (s : ℕ → M) (a : ℕ) :
    Garside.ascProd s a = ((List.range a).map s).prod := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Garside.ascProd_succ, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- The half twist as the product of its ascending blocks, from the longest to the shortest. -/
theorem halfTwist_eq_prod_map_range {M : Type*} [Monoid M] (s : ℕ → M) (m : ℕ) :
    Garside.halfTwist s m = ((List.range m).map fun k => Garside.ascProd s (m - k)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Garside.halfTwist_succ, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      List.map_map, Nat.sub_zero]
    congr 2
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right]

/-- The first `a` Artin generators, as a list. -/
theorem map_σ_take_finRange (a : ℕ) (ha : a ≤ n - 1) :
    ((List.finRange (n - 1)).take a).map BraidGroup.σ = (List.range a).map (BraidGroup.σNat n) := by
  have h1 : (BraidGroup.σ : Fin (n - 1) → BraidGroup n) = BraidGroup.σNat n ∘ Fin.val := by
    funext i
    exact (BraidGroup.σNat_val i).symm
  rw [h1, ← List.map_map, List.map_take, List.map_coe_finRange_eq_range, List.take_range,
    min_eq_left ha]

/-- The Garside element is the product of the ascending blocks
`(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`: the block number `k` is the product of the first
`n - 1 - k` generators. -/
theorem garside_eq_prod_ascending (n : ℕ) :
    garside n = ((List.range (n - 1)).map fun k =>
      (((List.finRange (n - 1)).take (n - 1 - k)).map BraidGroup.σ).prod).prod := by
  rw [garside_eq_halfTwist, halfTwist_eq_prod_map_range]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [ascProd_eq_prod_map_range, map_σ_take_finRange _ (Nat.sub_le _ _)]

end Braid
