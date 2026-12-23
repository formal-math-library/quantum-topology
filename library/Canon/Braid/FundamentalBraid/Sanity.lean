import Canon.Braid.FundamentalBraid
import Canon.Braid.Positive
import Canon.Braid.Perm
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.ClassicalGarside

/-!
# Tests for the fundamental braid

The word of ascending blocks is computed for up to five strands. It represents the same braid as
the word of descending blocks of `Braid.garside`, and with it the braid is characterised among
positive braids by its length and its permutation, the reversal of the points. Conjugation by it
exchanges the generators `σ i` and `σ (n - 2 - i)`; its square is central and generates the
centre on at least three strands, where the braid itself is not central. Every generator divides
it on both sides; its left divisors are its right divisors, there are `n!` of them, and it divides
every positive braid that all generators divide. The blocks taken in the opposite order, and
blocks that run through the generators backwards from `σ 0`, give other braids.
-/

namespace Braid.FundamentalBraidSanity

/-! ### Values -/

/-- With no strand the fundamental braid is trivial. -/
theorem fundamentalBraid_zero : fundamentalBraid 0 = 1 :=
  rfl

/-- With one strand the fundamental braid is the empty product. -/
theorem fundamentalBraid_one : fundamentalBraid 1 = 1 :=
  rfl

/-- On two strands the fundamental braid is the generator. -/
theorem fundamentalBraid_two : fundamentalBraid 2 = BraidGroup.σ 0 :=
  rfl

/-- On three strands the fundamental braid is `(σ 0 * σ 1) * σ 0`. -/
theorem fundamentalBraid_three :
    fundamentalBraid 3 = BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 0 :=
  rfl

/-- On three strands the fundamental braid is also `σ 1 * σ 0 * σ 1`. -/
theorem fundamentalBraid_three_eq :
    fundamentalBraid 3 = BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 := by
  rw [fundamentalBraid_three]
  exact BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) (by decide)

/-- On four strands the fundamental braid is `(σ 0 * σ 1 * σ 2) * (σ 0 * σ 1) * σ 0`. -/
theorem fundamentalBraid_four :
    fundamentalBraid 4 = BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2 *
      (BraidGroup.σ 0 * BraidGroup.σ 1) * BraidGroup.σ 0 :=
  rfl

/-- On five strands the fundamental braid is
`(σ 0 * σ 1 * σ 2 * σ 3) * (σ 0 * σ 1 * σ 2) * (σ 0 * σ 1) * σ 0`. -/
theorem fundamentalBraid_five :
    fundamentalBraid 5 = BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2 * BraidGroup.σ 3 *
      (BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 2) * (BraidGroup.σ 0 * BraidGroup.σ 1) *
      BraidGroup.σ 0 :=
  rfl

/-! ### The Garside element -/

/-- The word of ascending blocks and the word of descending blocks
`(σ (n - 2) ⋯ σ 0) (σ (n - 2) ⋯ σ 1) ⋯ (σ (n - 2))` represent the same braid. -/
theorem fundamentalBraid_eq_garside (n : ℕ) : fundamentalBraid n = garside n :=
  (Braid.garside_eq_prod_ascending n).symm

/-- The fundamental braid is a positive braid. -/
theorem fundamentalBraid_mem_positiveSubmonoid (n : ℕ) :
    fundamentalBraid n ∈ positiveSubmonoid n := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.garside_mem_positiveSubmonoid n

/-- The exponent sum of the fundamental braid on `n` strands, the length of its word, is
`n (n - 1) / 2`. -/
theorem toAdd_exponentSum_fundamentalBraid (n : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (fundamentalBraid n)) =
      ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.toAdd_exponentSum_garside n

/-- The permutation of the fundamental braid reverses the order of the points: the braid is a
half twist of all the strands. -/
theorem toPerm_fundamentalBraid (n : ℕ) :
    BraidGroup.toPerm n (fundamentalBraid n) = Fin.revPerm := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.toPerm_garside n

/-- The fundamental braid is the only positive braid on `n` strands of exponent sum
`n (n - 1) / 2` whose permutation reverses the order of the points. -/
theorem eq_fundamentalBraid_of_toPerm_eq_revPerm (n : ℕ) (x : BraidGroup n)
    (hx : x ∈ positiveSubmonoid n) (hp : BraidGroup.toPerm n x = Fin.revPerm)
    (hl : Multiplicative.toAdd (BraidGroup.exponentSum n x) = ((n * (n - 1) / 2 : ℕ) : ℤ)) :
    x = fundamentalBraid n := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.eq_garside_of_toPerm_eq_revPerm hx hp hl

/-- With at least two strands the fundamental braid is not trivial. -/
theorem fundamentalBraid_ne_one (n : ℕ) (hn : 2 ≤ n) : fundamentalBraid n ≠ 1 := by
  intro h
  have h1 := toAdd_exponentSum_fundamentalBraid n
  rw [h, map_one, toAdd_one] at h1
  have h2 : 1 ≤ n * (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 1 * 2 = 2 * 1 := rfl
      _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  have h3 : (0 : ℤ) < ((n * (n - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast h2
  omega

/-- On at least three strands no generator is the fundamental braid. -/
theorem σ_ne_fundamentalBraid (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    BraidGroup.σ i ≠ fundamentalBraid n := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.σ_ne_garside hn i

/-! ### Conjugation and the centre -/

/-- Conjugation by the fundamental braid flips the generators:
`σ i * Δ = Δ * σ (n - 2 - i)`. -/
theorem σ_mul_fundamentalBraid (n : ℕ) (i : Fin (n - 1)) :
    BraidGroup.σ i * fundamentalBraid n = fundamentalBraid n * BraidGroup.σ i.rev := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.σ_mul_garside i

/-- On three strands the fundamental braid exchanges the two generators. -/
theorem σ_zero_mul_fundamentalBraid_three :
    BraidGroup.σ 0 * fundamentalBraid 3 = fundamentalBraid 3 * BraidGroup.σ 1 :=
  σ_mul_fundamentalBraid 3 0

/-- The square of the fundamental braid, the full twist, commutes with every braid. -/
theorem fundamentalBraid_sq_mul (n : ℕ) (β : BraidGroup n) :
    fundamentalBraid n ^ 2 * β = β * fundamentalBraid n ^ 2 := by
  rw [fundamentalBraid_eq_garside]
  exact (Subgroup.mem_center_iff.1 (garside_sq_mem_center n) β).symm

/-- With at least three strands the fundamental braid itself is not central. -/
theorem fundamentalBraid_notMem_center (n : ℕ) (hn : 3 ≤ n) :
    fundamentalBraid n ∉ Subgroup.center (BraidGroup n) := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.garside_notMem_center hn

/-- With at least three strands the centre of the braid group is generated by the square of the
fundamental braid. -/
theorem center_eq_zpowers_fundamentalBraid_sq (n : ℕ) (hn : 3 ≤ n) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (fundamentalBraid n ^ 2) := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.center_eq_zpowers_garside_sq hn

/-! ### Divisors -/

/-- Every generator divides the fundamental braid on the left, with a positive quotient. -/
theorem exists_fundamentalBraid_eq_σ_mul (n : ℕ) (i : Fin (n - 1)) :
    ∃ r ∈ positiveSubmonoid n, fundamentalBraid n = BraidGroup.σ i * r := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.exists_garside_eq_σ_mul i

/-- Every generator divides the fundamental braid on the right, with a positive quotient. -/
theorem exists_fundamentalBraid_eq_mul_σ (n : ℕ) (i : Fin (n - 1)) :
    ∃ l ∈ positiveSubmonoid n, fundamentalBraid n = l * BraidGroup.σ i := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.exists_garside_eq_mul_σ i

/-- The left divisors of the fundamental braid are its right divisors: a braid has a positive
right complement into `Δ` exactly when it has a positive left complement. -/
theorem exists_mul_eq_fundamentalBraid_iff (n : ℕ) (x : BraidGroup n) :
    (∃ y ∈ positiveSubmonoid n, x * y = fundamentalBraid n) ↔
      ∃ y ∈ positiveSubmonoid n, y * x = fundamentalBraid n := by
  rw [fundamentalBraid_eq_garside, Braid.exists_mul_eq_garside_iff,
    Braid.exists_mul_eq_garside_iff', Braid.inv_mul_garside_mem_iff]

/-- There are `n!` positive braids that divide the fundamental braid on `n` strands. -/
theorem card_divisors_fundamentalBraid (n : ℕ) :
    Nat.card {x : BraidGroup n //
      x ∈ positiveSubmonoid n ∧ x⁻¹ * fundamentalBraid n ∈ positiveSubmonoid n} =
        n.factorial := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.card_divisors_garside n

/-- The fundamental braid is a least common multiple of the generators: a positive braid that
every generator divides on the left, with positive quotients, is divisible on the left by the
fundamental braid, with a positive quotient. -/
theorem inv_fundamentalBraid_mul_mem_of_forall (m : ℕ) (p : BraidGroup (m + 1))
    (hp : p ∈ positiveSubmonoid (m + 1))
    (h : ∀ k : Fin m, (BraidGroup.σ (n := m + 1) k)⁻¹ * p ∈ positiveSubmonoid (m + 1)) :
    (fundamentalBraid (m + 1))⁻¹ * p ∈ positiveSubmonoid (m + 1) := by
  rw [fundamentalBraid_eq_garside]
  exact Braid.inv_mul_garside_mem_of_forall hp h

/-! ### Other words -/

/-- On three strands the blocks in the opposite order, `σ 0 * (σ 0 * σ 1)`, give a braid whose
permutation is a transposition, so it is not the fundamental braid. -/
theorem σ_mul_σ_mul_σ_ne_fundamentalBraid_three :
    BraidGroup.σ 0 * (BraidGroup.σ 0 * BraidGroup.σ 1) ≠ fundamentalBraid 3 := by
  intro h
  have h1 := congrArg (BraidGroup.toPerm 3) h
  rw [toPerm_fundamentalBraid, map_mul, map_mul, BraidGroup.toPerm_σ, BraidGroup.toPerm_σ] at h1
  revert h1
  decide

/-- On four strands the word `(σ 2 * σ 1 * σ 0) * (σ 1 * σ 0) * σ 0`, whose blocks run through
the generators backwards down to `σ 0`, is not the fundamental braid. -/
theorem descending_to_zero_ne_fundamentalBraid_four :
    BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 * (BraidGroup.σ 1 * BraidGroup.σ 0) *
      BraidGroup.σ 0 ≠ fundamentalBraid 4 := by
  intro h
  have h1 := congrArg (BraidGroup.toPerm 4) h
  rw [toPerm_fundamentalBraid] at h1
  simp only [map_mul, BraidGroup.toPerm_σ] at h1
  revert h1
  decide

end Braid.FundamentalBraidSanity
