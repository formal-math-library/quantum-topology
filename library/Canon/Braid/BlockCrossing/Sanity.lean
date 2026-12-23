import Canon.Braid.BlockCrossing
import Canon.Lemmas.Braid.BlockCrossing

/-!
# Tests for the crossing of two cables

Small cases of `Braid.blockCrossing`, its permutation (the first cable moves past the second;
`gcd m n` cycles), its exponent sum `m * n`, positivity, the passage of the generators of each
cable through the crossing, and the Markov equivalence with the torus braid on `m` strands with
`n` twists, which says that the closure is the torus link of type `(m, n)`; for `(2, 2)` and
`(2, 3)` these are the Hopf link and the trefoil.  The inverse braid is Markov equivalent to the
torus braid with `-n` twists.
-/

namespace Braid

open BraidGroup

section Values

/-- Value. One strand crossing one strand is the generator of the braid group on two
strands. -/
theorem blockCrossing_one_one : blockCrossing 1 1 = σ 0 := by
  simp [blockCrossing, List.finRange_succ]

/-- Value. Two strands crossing one strand: above the crossing the single strand is on the
left, and the first letter, at the top, is its crossing with the first strand of the cable. -/
theorem blockCrossing_two_one : blockCrossing 2 1 = σ (n := 3) 0 * σ 1 := by
  simp [blockCrossing, List.finRange_succ]

/-- Value. One strand crossing two strands. -/
theorem blockCrossing_one_two : blockCrossing 1 2 = σ (n := 3) 1 * σ 0 := by
  simp [blockCrossing, List.finRange_succ]

/-- Value. Two strands crossing two strands: four crossings on four strands. -/
theorem blockCrossing_two_two :
    blockCrossing 2 2 = σ (n := 4) 1 * σ 0 * (σ 2 * σ 1) := by
  simp [blockCrossing, List.finRange_succ]

/-- Value. A cable that crosses no strand is the trivial braid. -/
theorem blockCrossing_zero_strands_right (m : ℕ) : blockCrossing m 0 = 1 :=
  blockCrossing_zero_right m

/-- Value. The empty cable crossing `n` strands is the trivial braid. -/
theorem blockCrossing_zero_strands_left (n : ℕ) : blockCrossing 0 n = 1 :=
  blockCrossing_zero_left n

/-- Value. `X_{m,n}` has `m * n` crossings, all positive: its exponent sum is `m * n`. -/
theorem exponentSum_blockCrossing (m n : ℕ) :
    Multiplicative.toAdd (exponentSum (m + n) (blockCrossing m n)) = m * n :=
  toAdd_exponentSum_blockCrossing m n

/-- Value. The permutation of `X_{m,n}`: the strand that ends at the place `x < m` at the bottom
starts at the place `x + n` at the top, and the strand that ends at `x ≥ m` starts at
`x - m`. So the cable of `m` strands is on the left at the bottom and on the right at the top,
and no two strands of the same cable change their order. -/
theorem toPerm_blockCrossing_val (m n : ℕ) (x : Fin (m + n)) :
    (toPerm (m + n) (blockCrossing m n) x).val = if x.val < m then x.val + n else x.val - m :=
  toPerm_blockCrossing_apply_val m n x

/-- Value. The permutation of `X_{m,n}` is the `n`-th power of the cyclic rotation of the
`m + n` places. -/
theorem toPerm_blockCrossing_eq_rotate (m n : ℕ) :
    toPerm (m + n) (blockCrossing m n) = finRotate (m + n) ^ n :=
  toPerm_blockCrossing m n

/-- Value. The permutation of `X_{m,n}` has `gcd m n` cycles: the closure of `X_{m,n}` has as
many components as the torus link of type `(m, n)`. -/
theorem card_cycles_toPerm_blockCrossing {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (m + n) (blockCrossing m n)))) =
      Nat.gcd m n :=
  card_quotient_sameCycle_toPerm_blockCrossing hm n

end Values

section Properties

/-- Property. `X_{m,n}` is a positive braid. -/
theorem blockCrossing_positive (m n : ℕ) : blockCrossing m n ∈ positiveSubmonoid (m + n) :=
  blockCrossing_mem_positiveSubmonoid m n

/-- Property. A crossing between two neighbouring strands of the first cable passes through
`X_{m,n}`: the first cable occupies the places `n, …, n + m - 1` at the top and the places
`0, …, m - 1` at the bottom. -/
theorem generator_first_cable_mul_blockCrossing {m n i : ℕ} (hi : i + 1 < m) :
    σ (n := m + n) ⟨n + i, by omega⟩ * blockCrossing m n =
      blockCrossing m n * σ ⟨i, by omega⟩ :=
  σ_mul_blockCrossing hi

/-- Property. A crossing between two neighbouring strands of the second cable passes through
`X_{m,n}`: the second cable occupies the places `0, …, n - 1` at the top and the places
`m, …, m + n - 1` at the bottom. -/
theorem generator_second_cable_mul_blockCrossing {m n i : ℕ} (hi : i + 1 < n) :
    σ (n := m + n) ⟨i, by omega⟩ * blockCrossing m n =
      blockCrossing m n * σ ⟨m + i, by omega⟩ :=
  σ_mul_blockCrossing' hi

/-- Property (Proposition 3.1 of the source, for braids). For `m ≥ 1` the braid `X_{m,n}` on
`m + n` strands is Markov equivalent to the torus braid on `m` strands with `n` twists, so the
two braids have the same closure, the torus link of type `(m, n)`. -/
theorem blockCrossing_markovEquiv_torusBraid {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MarkovEquiv ⟨m + n, blockCrossing m n⟩ ⟨m, torusBraid m (n : ℤ)⟩ :=
  markovEquiv_blockCrossing_torusBraid hm n

/-- Property (negative torus links). For `m ≥ 1` the inverse of `X_{m,n}` is Markov equivalent
to the torus braid on `m` strands with `-n` twists, so its closure is the torus link of type
`(m, -n)`. -/
theorem blockCrossing_inv_markovEquiv_torusBraid {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MarkovEquiv ⟨m + n, (blockCrossing m n)⁻¹⟩ ⟨m, torusBraid m (-(n : ℤ))⟩ :=
  markovEquiv_inv_blockCrossing_torusBraid_neg hm n

/-- Example. The closure of `X_{2,2}` is the Hopf link: the braid is Markov equivalent to the
square of the generator on two strands. -/
theorem blockCrossing_two_two_markovEquiv : MarkovEquiv ⟨4, blockCrossing 2 2⟩ ⟨2, σ 0 ^ 2⟩ := by
  have h := markovEquiv_blockCrossing_torusBraid (m := 2) (by norm_num) 2
  rwa [torusBraid_two] at h

/-- Example. The closure of `X_{2,3}` is the trefoil: the braid is Markov equivalent to the
cube of the generator on two strands. -/
theorem blockCrossing_two_three_markovEquiv :
    MarkovEquiv ⟨5, blockCrossing 2 3⟩ ⟨2, σ 0 ^ 3⟩ := by
  have h := markovEquiv_blockCrossing_torusBraid (m := 2) (by norm_num) 3
  rwa [torusBraid_two] at h

end Properties

section NonExamples

/-- Non-example. The word of `X_{1,2}` read backwards is another braid: the order of the
crossings matters. -/
theorem blockCrossing_one_two_ne : blockCrossing 1 2 ≠ σ (n := 3) 0 * σ 1 := by
  rw [blockCrossing_one_two]
  intro h
  have h' := congrArg (fun b => (toPerm 3 b 0).val) h
  simp only [map_mul, Equiv.Perm.mul_apply, toPerm_σ_apply_val] at h'
  revert h'
  decide

/-- Non-example. `X_{1,2}` and `X_{2,1}` are different braids on three strands, although both
close to the unknot. -/
theorem blockCrossing_one_two_ne_two_one : blockCrossing 1 2 ≠ blockCrossing 2 1 := by
  rw [blockCrossing_two_one]
  exact blockCrossing_one_two_ne

/-- Non-example. `X_{1,1}` is not the trivial braid. -/
theorem blockCrossing_one_one_ne_one : blockCrossing 1 1 ≠ 1 := by
  rw [blockCrossing_one_one]
  exact σ_ne_one 0

end NonExamples

end Braid
