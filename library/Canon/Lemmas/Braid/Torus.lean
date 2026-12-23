import Canon.Braid.Torus
import Canon.Braid.Positive
import Canon.Braid.Band
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Garside.ArtinDelta
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Int.GCD
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Lemmas on torus braids

The first part is about a family `s : ℕ → M` in a monoid whose first members satisfy Artin's
braid relations, with `D_k` the half twist on the first `k` of them. No cancellation is used, so
these identities hold in the positive braid monoid as well as in the braid group.

* `Garside.ArtinFamily.ascProd_pow_succ_eq`: `(s 0 * ⋯ * s (k - 1)) ^ (k + 1) = D_k ^ 2`.
* `Garside.ArtinFamily.halfTwist_mul_ascProd_pow`: the half twist carries the powers of the
  ascending product `s 0 * ⋯ * s (k - 1)` to the powers of the descending product
  `s (k - 1) * ⋯ * s 0`.

The second part applies this to the Artin generators of the braid group.

* `Braid.torusBraid_self`: the torus braid with as many twists as strands is the full twist,
  the square of the Garside element.
* `Braid.garside_mul_torusBraid`: the Garside element conjugates the torus braid to the power
  of the product of the generators in decreasing order.
* `Braid.toPerm_torusBraid`: the permutation of a torus braid is a power of the cyclic rotation.
* `Braid.card_quotient_sameCycle_toPerm_torusBraid`: this permutation has `gcd m n` cycles.
* `Braid.toAdd_exponentSum_torusBraid`: the exponent sum of a torus braid.
-/

namespace Garside

variable {M : Type*} [Monoid M]

/-- The descending product of `j` consecutive elements starting from `s k`:
`s k * s (k - 1) * ⋯ * s (k - j + 1)`. -/
def descFrom (s : ℕ → M) (k : ℕ) : ℕ → M
  | 0 => 1
  | j + 1 => descFrom s k j * s (k - j)

theorem descFrom_succ (s : ℕ → M) (k j : ℕ) :
    descFrom s k (j + 1) = descFrom s k j * s (k - j) := rfl

/-- Splitting off the first factor: `s (k + 1) * ⋯ * s (k + 1 - j)` is `s (k + 1)` times the
descending product of `j` elements starting from `s k`, for `j ≤ k + 1`. -/
theorem descFrom_succ_eq_mul (s : ℕ → M) (k : ℕ) {j : ℕ} (hj : j ≤ k + 1) :
    descFrom s (k + 1) (j + 1) = s (k + 1) * descFrom s k j := by
  induction j with
  | zero => simp [descFrom]
  | succ j ih =>
    have h1 : k + 1 - (j + 1) = k - j := by omega
    rw [descFrom_succ, ih (by omega), mul_assoc, descFrom_succ, h1]

/-- The descending product of `k + 1` elements starting from `s k` is `s k * ⋯ * s 0`. -/
theorem descFrom_eq_descProd (s : ℕ → M) (k : ℕ) : descFrom s k (k + 1) = descProd s (k + 1) := by
  induction k with
  | zero => simp [descFrom, descProd]
  | succ k ih => rw [descFrom_succ_eq_mul s k le_rfl, ih, descProd_succ s (k + 1)]

namespace ArtinFamily

variable {s : ℕ → M} {m : ℕ}

/-- Moving a descending run across the ascending product lowers its indices by one:
`(s k ⋯ s (k - j + 1)) * (s 0 ⋯ s k) = (s 0 ⋯ s k) * (s (k - 1) ⋯ s (k - j))` for `j ≤ k`. -/
theorem descFrom_mul_ascProd (h : ArtinFamily s m) {k j : ℕ} (hj : j ≤ k) (hk : k + 1 ≤ m) :
    descFrom s k j * ascProd s (k + 1) = ascProd s (k + 1) * descFrom s (k - 1) j := by
  induction j with
  | zero => simp [descFrom]
  | succ j ih =>
    have h1 : k - j = (k - 1 - j) + 1 := by omega
    rw [descFrom_succ, mul_assoc, h1, h.mul_ascProd (by omega) hk, ← mul_assoc, ih (by omega),
      mul_assoc, descFrom_succ]

/-- Powers of the ascending product on one more generator:
`(s 0 ⋯ s k) ^ j = (s 0 ⋯ s (k - 1)) ^ j * (s k ⋯ s (k - j + 1))` for `j ≤ k + 1`. -/
theorem ascProd_succ_pow (h : ArtinFamily s m) {k j : ℕ} (hj : j ≤ k + 1) (hk : k + 1 ≤ m) :
    ascProd s (k + 1) ^ j = ascProd s k ^ j * descFrom s k j := by
  induction j with
  | zero => simp [descFrom]
  | succ j ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hj0 : j = 0 := by omega
      subst hj0
      simp [descFrom, ascProd]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 : k' + 1 - 1 = k' := by omega
      rw [pow_succ, ih (by omega), mul_assoc, h.descFrom_mul_ascProd (by omega) hk, h2,
        ascProd_succ s (k' + 1), pow_succ, descFrom_succ_eq_mul s k' (by omega)]
      simp only [mul_assoc]

/-- The `(k + 1)`-st power of the ascending product `s 0 * ⋯ * s k` is the `(k + 1)`-st power of
`s 0 * ⋯ * s (k - 1)` times the descending product `s k * ⋯ * s 0`. -/
theorem ascProd_succ_pow_succ (h : ArtinFamily s m) {k : ℕ} (hk : k + 1 ≤ m) :
    ascProd s (k + 1) ^ (k + 1) = ascProd s k ^ (k + 1) * descProd s (k + 1) := by
  rw [h.ascProd_succ_pow le_rfl hk, descFrom_eq_descProd]

/-- The square of the half twist is a power of the product of the generators:
`(s 0 * ⋯ * s (k - 1)) ^ (k + 1) = D_k ^ 2`. -/
theorem ascProd_pow_succ_eq (h : ArtinFamily s m) {k : ℕ} (hk : k ≤ m) :
    ascProd s k ^ (k + 1) = halfTwist s k ^ 2 := by
  induction k with
  | zero => simp [ascProd, halfTwist]
  | succ k ih =>
    calc ascProd s (k + 1) ^ (k + 1 + 1)
        = ascProd s (k + 1) * ascProd s (k + 1) ^ (k + 1) := pow_succ' _ _
      _ = ascProd s (k + 1) * (ascProd s k ^ (k + 1) * descProd s (k + 1)) := by
          rw [h.ascProd_succ_pow_succ hk]
      _ = ascProd s (k + 1) * (halfTwist s k ^ 2 * descProd s (k + 1)) := by
          rw [ih (by omega)]
      _ = (ascProd s (k + 1) * halfTwist s k) * (halfTwist s k * descProd s (k + 1)) := by
          rw [pow_two]
          simp only [mul_assoc]
      _ = halfTwist s (k + 1) ^ 2 := by
          rw [← halfTwist_succ, ← h.halfTwist_succ_eq_mul_descProd hk, pow_two]

/-- The half twist carries an ascending run to a descending run:
`D_k * (s 0 ⋯ s (j - 1)) = (s (k - 1) ⋯ s (k - j)) * D_k` for `j ≤ k`. -/
theorem halfTwist_mul_ascProd_le (h : ArtinFamily s m) {k j : ℕ} (hj : j ≤ k) (hk : k ≤ m) :
    halfTwist s k * ascProd s j = descFrom s (k - 1) j * halfTwist s k := by
  induction j with
  | zero => simp [descFrom, ascProd]
  | succ j ih =>
    rw [ascProd_succ, ← mul_assoc, ih (by omega), mul_assoc, h.halfTwist_mul (by omega) hk,
      ← mul_assoc, descFrom_succ]

/-- The half twist carries the ascending product of all generators to the descending one:
`D_k * (s 0 ⋯ s (k - 1)) = (s (k - 1) ⋯ s 0) * D_k`. -/
theorem halfTwist_mul_ascProd (h : ArtinFamily s m) {k : ℕ} (hk : k ≤ m) :
    halfTwist s k * ascProd s k = descProd s k * halfTwist s k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp [ascProd, descProd]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [h.halfTwist_mul_ascProd_le le_rfl hk, Nat.add_sub_cancel, descFrom_eq_descProd]

/-- The half twist carries powers of the ascending product to powers of the descending one. -/
theorem halfTwist_mul_ascProd_pow (h : ArtinFamily s m) {k : ℕ} (hk : k ≤ m) (n : ℕ) :
    halfTwist s k * ascProd s k ^ n = descProd s k ^ n * halfTwist s k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h.halfTwist_mul_ascProd hk, ← mul_assoc, pow_succ]

end ArtinFamily

end Garside

namespace Braid

open BraidGroup

variable {m : ℕ}

/-- The descending product of a family is the product of the reversed list of its first
members. -/
theorem descProd_eq_prod_reverse_range {M : Type*} [Monoid M] (s : ℕ → M) (k : ℕ) :
    Garside.descProd s k = ((List.range k).reverse.map s).prod := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Garside.descProd_succ, ih, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]

/-- The list of all Artin generators is the list of the first `m - 1` members of the family of
generators indexed by the natural numbers. -/
theorem map_σ_finRange (m : ℕ) :
    (List.finRange (m - 1)).map (σ : Fin (m - 1) → BraidGroup m) =
      (List.range (m - 1)).map (BraidGroup.σNat m) := by
  have h : (σ : Fin (m - 1) → BraidGroup m) = BraidGroup.σNat m ∘ Fin.val := by
    funext i
    exact (BraidGroup.σNat_val i).symm
  rw [h, ← List.map_map, List.map_coe_finRange_eq_range]

/-- The product of all Artin generators in increasing order is the ascending product of the
family of generators. -/
theorem prod_map_σ_finRange (m : ℕ) :
    ((List.finRange (m - 1)).map (σ : Fin (m - 1) → BraidGroup m)).prod =
      Garside.ascProd (BraidGroup.σNat m) (m - 1) := by
  rw [map_σ_finRange, ascProd_eq_prod_map_range]

/-- The torus braid is a power of the ascending product of the family of generators. -/
theorem torusBraid_eq_ascProd_zpow (m : ℕ) (n : ℤ) :
    torusBraid m n = Garside.ascProd (BraidGroup.σNat m) (m - 1) ^ n := by
  rw [torusBraid, prod_map_σ_finRange]

/-- For a natural number of twists the torus braid is a power with a natural exponent. -/
theorem torusBraid_natCast (m n : ℕ) :
    torusBraid m (n : ℤ) = ((List.finRange (m - 1)).map σ).prod ^ n :=
  zpow_natCast _ _

/-- The element `δ` is the descending product of the family of generators. -/
theorem dualGarside_eq_σNat_descProd (m : ℕ) :
    dualGarside m = Garside.descProd (BraidGroup.σNat m) (m - 1) := by
  rw [dualGarside_eq_prod, descProd_eq_prod_reverse_range, List.map_reverse, List.map_reverse,
    map_σ_finRange]

/-- The torus braid with no twist is trivial. -/
@[simp]
theorem torusBraid_zero_right (m : ℕ) : torusBraid m 0 = 1 :=
  zpow_zero _

/-- The torus braid with one twist is the product of all generators in increasing order. -/
theorem torusBraid_one_right (m : ℕ) :
    torusBraid m 1 = ((List.finRange (m - 1)).map σ).prod :=
  zpow_one _

/-- Adding twists multiplies torus braids. -/
theorem torusBraid_add (m : ℕ) (a b : ℤ) :
    torusBraid m (a + b) = torusBraid m a * torusBraid m b :=
  zpow_add _ _ _

/-- The torus braid with `-n` twists is the inverse of the torus braid with `n` twists. -/
theorem torusBraid_neg (m : ℕ) (n : ℤ) : torusBraid m (-n) = (torusBraid m n)⁻¹ :=
  zpow_neg _ _

/-- Subtracting twists divides torus braids. -/
theorem torusBraid_sub (m : ℕ) (a b : ℤ) :
    torusBraid m (a - b) = torusBraid m a * (torusBraid m b)⁻¹ :=
  zpow_sub _ _ _

/-- The torus braid with `a * b` twists is the `b`-th power of the one with `a` twists. -/
theorem torusBraid_mul (m : ℕ) (a b : ℤ) : torusBraid m (a * b) = torusBraid m a ^ b :=
  zpow_mul _ _ _

/-- With at most one strand every torus braid is trivial. -/
theorem torusBraid_of_le_one (hm : m ≤ 1) (n : ℤ) : torusBraid m n = 1 := by
  have := subsingleton_of_le_one hm
  exact Subsingleton.elim _ _

/-- On two strands the torus braid with `n` twists is the `n`-th power of the generator. -/
theorem torusBraid_two (n : ℤ) : torusBraid 2 n = σ 0 ^ n := by
  rw [torusBraid]
  congr 1

/-- On three strands the torus braid with `n` twists is the `n`-th power of `σ 0 * σ 1`. -/
theorem torusBraid_three (n : ℤ) : torusBraid 3 n = (σ 0 * σ 1) ^ n := by
  rw [torusBraid]
  congr 1

/-- The torus braid with as many twists as strands is the full twist: the square of the Garside
element. -/
theorem torusBraid_self (m : ℕ) : torusBraid m (m : ℤ) = garside m ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have := subsingleton_of_le_one (n := 0) (by omega)
    exact Subsingleton.elim _ _
  · have h1 : ∀ k : ℕ, k = m - 1 + 1 →
        Garside.ascProd (BraidGroup.σNat m) (m - 1) ^ k =
          Garside.halfTwist (BraidGroup.σNat m) (m - 1) ^ 2 := by
      rintro k rfl
      exact (artinFamily_σNat m).ascProd_pow_succ_eq le_rfl
    rw [torusBraid_eq_ascProd_zpow, zpow_natCast, garside_eq_halfTwist]
    exact h1 m (by omega)

/-- The full twist is central, so every torus braid whose number of twists is a multiple of the
number of strands is central. -/
theorem torusBraid_mul_mem_center (m : ℕ) (k : ℤ) :
    torusBraid m (m * k) ∈ Subgroup.center (BraidGroup m) := by
  rw [torusBraid_mul, torusBraid_self]
  exact Subgroup.zpow_mem _ (garside_sq_mem_center m) k

/-- Taking away as many twists as there are strands divides the torus braid by the full
twist. -/
theorem torusBraid_sub_self (m : ℕ) (n : ℤ) :
    torusBraid m (n - m) = torusBraid m n * (garside m ^ 2)⁻¹ := by
  rw [torusBraid_sub, torusBraid_self]

/-- The exponent sum of the torus braid on `m` strands with `n` twists is `n * (m - 1)`. -/
theorem toAdd_exponentSum_torusBraid (m : ℕ) (n : ℤ) :
    Multiplicative.toAdd (exponentSum m (torusBraid m n)) = n * ((m - 1 : ℕ) : ℤ) := by
  rw [torusBraid, map_zpow, toAdd_zpow, toAdd_exponentSum_prod_map_σ, List.length_finRange]
  simp

/-- The permutation of the product of all generators in increasing order is the cyclic
rotation `x ↦ x + 1`. -/
theorem toPerm_torusBraid_one (m : ℕ) : toPerm m (torusBraid m 1) = finRotate m := by
  rcases m with _ | m
  · exact Subsingleton.elim _ _
  · ext x
    rw [torusBraid_eq_ascProd_zpow, zpow_one, toPerm_ascProd_apply_val le_rfl, coe_finRotate]
    have := x.isLt
    by_cases hx : x = Fin.last m
    · subst hx
      simp
    · have : x.val ≠ m := fun h => hx (Fin.ext h)
      simp only [Nat.add_sub_cancel, hx, if_false]
      split_ifs <;> omega

/-- The permutation of the torus braid with `n` twists is the `n`-th power of the cyclic
rotation `x ↦ x + 1`. -/
theorem toPerm_torusBraid (m : ℕ) (n : ℤ) : toPerm m (torusBraid m n) = finRotate m ^ n := by
  rw [← toPerm_torusBraid_one, ← map_zpow, ← torusBraid_mul, one_mul]

/-- For a natural number `n` of twists the permutation of the torus braid moves the point `x`
to `x + n` modulo the number of strands. -/
theorem toPerm_torusBraid_natCast_apply_val (m n : ℕ) (x : Fin m) :
    (toPerm m (torusBraid m (n : ℤ)) x).val = (x.val + n) % m := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, torusBraid_zero_right, map_one, Equiv.Perm.one_apply, Nat.add_zero,
      Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    rw [Nat.cast_succ, torusBraid_add, map_mul, Equiv.Perm.mul_apply, ih, toPerm_torusBraid_one]
    rcases m with _ | m
    · exact x.elim0
    · rw [coe_finRotate]
      split_ifs with hx
      · rw [hx, Fin.val_last, show m + (n + 1) = n + (m + 1) by omega, Nat.add_mod_right,
          Nat.zero_add]
      · have h1 : (finRotate (m + 1) x).val = x.val + 1 := coe_finRotate_of_ne_last hx
        rw [show x.val + (n + 1) = x.val + 1 + n by omega]

/-- The permutation of the full twist is trivial. -/
theorem toPerm_torusBraid_self (m : ℕ) : toPerm m (torusBraid m (m : ℤ)) = 1 := by
  ext x
  rw [toPerm_torusBraid_natCast_apply_val, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt,
    Equiv.Perm.one_apply]

/-- The permutation of a torus braid depends only on the number of twists modulo the number of
strands. -/
theorem toPerm_torusBraid_emod (m : ℕ) (n : ℤ) :
    toPerm m (torusBraid m (n % m)) = toPerm m (torusBraid m n) := by
  conv_rhs => rw [← Int.emod_add_mul_ediv n m]
  rw [torusBraid_add, torusBraid_mul, map_mul, map_zpow, toPerm_torusBraid_self, one_zpow,
    mul_one]

/-- The permutation of a torus braid moves the point `x` to `x + n` modulo the number of
strands. -/
theorem toPerm_torusBraid_apply_val (m : ℕ) (n : ℤ) (x : Fin m) :
    ((toPerm m (torusBraid m n) x).val : ℤ) = ((x.val : ℤ) + n) % m := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast x.pos.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hm)
  rw [← toPerm_torusBraid_emod, hk, toPerm_torusBraid_natCast_apply_val, Int.natCast_mod,
    Nat.cast_add, ← hk, Int.add_emod_emod]

/-- For a natural number `n` of twists, two strands lie in the same cycle of the permutation of
the torus braid on `m` strands exactly when their numbers are congruent modulo the greatest
common divisor of `m` and `n`. -/
theorem sameCycle_toPerm_torusBraid_natCast_iff (m n : ℕ) (x y : Fin m) :
    (toPerm m (torusBraid m (n : ℤ))).SameCycle x y ↔ x.val ≡ y.val [MOD Nat.gcd m n] := by
  have hm : 0 < m := x.pos
  have hdm : Nat.gcd m n ∣ m := Nat.gcd_dvd_left m n
  have hdn : Nat.gcd m n ∣ n := Nat.gcd_dvd_right m n
  constructor
  · rintro ⟨i, hi⟩
    have step : ∀ z : Fin m,
        (toPerm m (torusBraid m (n : ℤ)) z).val ≡ z.val [MOD Nat.gcd m n] := by
      intro z
      rw [toPerm_torusBraid_natCast_apply_val]
      have h1 : (z.val + n) % m ≡ z.val + n [MOD Nat.gcd m n] :=
        (Nat.mod_modEq _ _).of_dvd hdm
      have h2 : z.val + n ≡ z.val + 0 [MOD Nat.gcd m n] :=
        Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 hdn)
      exact h1.trans h2
    have key : ∀ i : ℤ, ∀ z : Fin m,
        ((toPerm m (torusBraid m (n : ℤ)) ^ i) z).val ≡ z.val [MOD Nat.gcd m n] := by
      intro i
      induction i using Int.induction_on with
      | zero => intro z; rw [zpow_zero]; exact Nat.ModEq.refl _
      | succ i ih =>
        intro z
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact (ih _).trans (step z)
      | pred i ih =>
        intro z
        rw [zpow_sub_one, Equiv.Perm.mul_apply]
        have h := step ((toPerm m (torusBraid m (n : ℤ)))⁻¹ z)
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
        exact (ih _).trans h.symm
    rw [← hi]
    exact (key i x).symm
  · intro h
    by_cases hd : Nat.gcd m n = m
    · rw [hd] at h
      have hxy : x = y := Fin.ext (by
        have := Nat.ModEq.eq_of_lt_of_lt h x.isLt y.isLt
        exact this)
      rw [hxy]
    · have hlt : Nat.gcd n m < m := by
        rw [Nat.gcd_comm]
        exact lt_of_le_of_ne (Nat.le_of_dvd hm hdm) hd
      obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_gcd hlt
      rw [Nat.gcd_comm] at ha
      -- the number of steps
      obtain ⟨t, ht⟩ : Nat.gcd m n ∣ y.val + m - x.val := by
        have h1 : x.val ≡ y.val + m [MOD Nat.gcd m n] :=
          h.trans (by
            have : y.val + 0 ≡ y.val + m [MOD Nat.gcd m n] :=
              Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 hdm).symm
            simpa using this)
        exact (Nat.modEq_iff_dvd' (by have := x.isLt; omega)).1 h1
      refine ⟨((a * t : ℕ) : ℤ), ?_⟩
      rw [← map_zpow, ← torusBraid_mul, ← Nat.cast_mul]
      apply Fin.ext
      rw [toPerm_torusBraid_natCast_apply_val]
      have h2 : n * (a * t) ≡ y.val + m - x.val [MOD m] := by
        have h3 : n * a ≡ Nat.gcd m n [MOD m] := by
          unfold Nat.ModEq
          rw [ha, Nat.mod_eq_of_lt (by rw [Nat.gcd_comm]; exact hlt)]
        calc n * (a * t) = n * a * t := by ring
          _ ≡ Nat.gcd m n * t [MOD m] := h3.mul_right t
          _ = y.val + m - x.val := ht.symm
      have h4 : x.val + n * (a * t) ≡ y.val [MOD m] := by
        have h5 : x.val + n * (a * t) ≡ x.val + (y.val + m - x.val) [MOD m] := h2.add_left _
        have h6 : x.val + (y.val + m - x.val) = y.val + m := by have := x.isLt; omega
        rw [h6] at h5
        exact h5.trans (by simp [Nat.ModEq])
      have h7 := h4
      unfold Nat.ModEq at h7
      rw [h7, Nat.mod_eq_of_lt y.isLt]

/-- Two strands lie in the same cycle of the permutation of the torus braid on `m` strands with
`n` twists exactly when their numbers are congruent modulo the greatest common divisor of `m`
and `n`. -/
theorem sameCycle_toPerm_torusBraid_iff (m : ℕ) (n : ℤ) (x y : Fin m) :
    (toPerm m (torusBraid m n)).SameCycle x y ↔ x.val ≡ y.val [MOD Int.gcd m n] := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast x.pos.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n hm)
  have hg : Int.gcd m n = Nat.gcd m k := by
    rw [← Int.gcd_natCast_natCast, ← hk, Int.gcd_comm (m : ℤ) (n % m), Int.gcd_emod,
      Int.gcd_comm]
  rw [← toPerm_torusBraid_emod, hk, sameCycle_toPerm_torusBraid_natCast_iff, hg]

/-- The permutation of the torus braid on `m ≥ 1` strands with `n` twists has `gcd m n`
cycles, fixed points included. -/
theorem card_quotient_sameCycle_toPerm_torusBraid {m : ℕ} (hm : 0 < m) (n : ℤ) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm m (torusBraid m n)))) =
      Int.gcd m n := by
  have hd : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n (by exact_mod_cast hm.ne')
  have hle : Int.gcd m n ≤ m :=
    Nat.le_of_dvd hm (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left (m : ℤ) n))
  let φ : Quotient (Equiv.Perm.SameCycle.setoid (toPerm m (torusBraid m n))) →
      Fin (Int.gcd m n) :=
    Quotient.lift (fun x : Fin m => (⟨x.val % Int.gcd m n, Nat.mod_lt _ hd⟩ : Fin (Int.gcd m n)))
      (fun x y h => Fin.ext ((sameCycle_toPerm_torusBraid_iff m n x y).1 h))
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y =>
          intro h
          exact Quotient.sound ((sameCycle_toPerm_torusBraid_iff m n x y).2
            (congrArg Fin.val h))
    · intro r
      refine ⟨Quotient.mk _ ⟨r.val, lt_of_lt_of_le r.isLt hle⟩, ?_⟩
      exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Garside element conjugates the torus braid with `n` twists to the `n`-th power of the
product of all generators in decreasing order. -/
theorem garside_mul_torusBraid (m : ℕ) (n : ℤ) :
    garside m * torusBraid m n = dualGarside m ^ n * garside m := by
  have h : SemiconjBy (garside m) (Garside.ascProd (BraidGroup.σNat m) (m - 1))
      (Garside.descProd (BraidGroup.σNat m) (m - 1)) := by
    unfold SemiconjBy
    rw [garside_eq_halfTwist]
    exact (artinFamily_σNat m).halfTwist_mul_ascProd le_rfl
  rw [torusBraid_eq_ascProd_zpow, dualGarside_eq_σNat_descProd]
  exact h.zpow_right n

/-- The torus braid with `n` twists is conjugate to the `n`-th power of the product of all
generators in decreasing order. -/
theorem isConj_torusBraid_dualGarside_zpow (m : ℕ) (n : ℤ) :
    IsConj (torusBraid m n) (dualGarside m ^ n) :=
  isConj_iff.2 ⟨garside m, by rw [garside_mul_torusBraid, mul_inv_cancel_right]⟩

end Braid
