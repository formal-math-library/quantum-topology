import Canon.Braid.BlockCrossing
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Braid.NatFamily

/-!
# Lemmas on the crossing of two cables

The first part is about a family `s : ℕ → G` in a group whose first members satisfy the braid
relations, and about the product `D_0 * D_1 * ⋯ * D_{m - 1}` of the descending products
`D_j = s (j + n - 1) * ⋯ * s j`.

* `ArtinFamily.Rel.blockProd_succ_right`: the product for `n + 1` is the ascending product
  `s n * ⋯ * s (n + m - 1)` times the product for `n`.
* `ArtinFamily.Rel.mul_blockProd`, `ArtinFamily.Rel.mul_blockProd'`,
  `ArtinFamily.Rel.ascProd_mul_blockProd`: a generator of either cable, or an ascending product
  of generators of the first cable, passes through the crossing.

The second part applies this to the braid `Braid.blockCrossing m n`.

* `Braid.blockCrossing_eq_blockProd`: the bridge to families indexed by natural numbers.
* `Braid.blockCrossing_succ_right`: the decomposition that splits off the last strand.
* `Braid.toPerm_blockCrossing`: its permutation is the `n`-th power of the cyclic rotation.
* `Braid.toAdd_exponentSum_blockCrossing`: its exponent sum is `m * n`.
* `Braid.blockCrossing_mem_positiveSubmonoid`: it is a positive braid.
* `Braid.σ_mul_blockCrossing`, `Braid.σ_mul_blockCrossing'`: the generators of each cable pass
  through the crossing.
* `Braid.markovEquiv_blockCrossing_torusBraid`: for `m ≥ 1` it is Markov equivalent to the torus
  braid on `m` strands with `n` twists.
* `Braid.MarkovEquiv.inv`, `Braid.markovEquiv_inv_blockCrossing_torusBraid_neg`: inverses of
  Markov equivalent braids are Markov equivalent, so the inverse of the crossing is Markov
  equivalent to the torus braid with `-n` twists.
-/

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The product `D_0 * D_1 * ⋯ * D_{m - 1}` of the descending products
`D_j = s (j + n - 1) * ⋯ * s (j + 1) * s j` of `n` consecutive members of a family. -/
def blockProd (s : ℕ → G) (m n : ℕ) : G :=
  ((List.range m).map fun j => descProd (shift j s) n).prod

@[simp] lemma blockProd_zero_left (n : ℕ) : blockProd s 0 n = 1 := rfl

lemma blockProd_succ_left (m n : ℕ) :
    blockProd s (m + 1) n = blockProd s m n * descProd (shift m s) n := by
  simp [blockProd, List.range_succ]

@[simp] lemma blockProd_zero_right (m : ℕ) : blockProd s m 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [blockProd_succ_left, ih, descProd_zero, mul_one]

/-- A member whose index is at least `m + n` commutes with the product of the blocks
`D_0, …, D_{m - 1}`, which only involve members of index at most `m + n - 2`. -/
lemma Rel.commute_blockProd (h : Rel s M) {m n k : ℕ} (hk : k < M) (hmn : m + n ≤ k) :
    Commute (s k) (blockProd s m n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockProd_succ_left]
    refine (ih (by omega)).mul_right (descProd_commute fun i hi => ?_)
    rw [shift_apply]
    exact h.commute hk (by omega) (Or.inr (by omega))

/-- A member of index `i` commutes with a block `D_j` with `i + 2 ≤ j`. -/
lemma Rel.commute_descProd_shift (h : Rel s M) {i j n : ℕ} (hij : i + 2 ≤ j) (hj : j + n ≤ M) :
    Commute (s i) (descProd (shift j s) n) :=
  descProd_commute fun k hk => by
    rw [shift_apply]
    exact h.commute (by omega) (by omega) (Or.inl (by omega))

/-- Adding one strand to the second cable: the product of the blocks of length `n + 1` is the
ascending product `s n * s (n + 1) * ⋯ * s (n + m - 1)` times the product of the blocks of
length `n`. -/
lemma Rel.blockProd_succ_right (h : Rel s M) {m n : ℕ} (hmn : m + n ≤ M) :
    blockProd s m (n + 1) = Garside.ascProd (shift n s) m * blockProd s m n := by
  induction m with
  | zero => simp [Garside.ascProd_zero]
  | succ m ih =>
    have hc : Commute (s (n + m)) (blockProd s m n) := h.commute_blockProd (by omega) (by omega)
    rw [blockProd_succ_left, ih (by omega), descProd_succ, blockProd_succ_left,
      Garside.ascProd_succ, shift_apply, shift_apply, Nat.add_comm m n]
    simp only [mul_assoc]
    rw [← mul_assoc (blockProd s m n), ← hc.eq, mul_assoc]

/-- A generator of the first cable passes through the crossing: above the crossing the cable
occupies the places `n, …, n + m - 1`, below it the places `0, …, m - 1`. -/
lemma Rel.mul_blockProd (h : Rel s M) {m n i : ℕ} (hi : i + 1 < m) (hmn : m + n ≤ M + 1) :
    s (n + i) * blockProd s m n = blockProd s m n * s i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [blockProd_succ_left]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hc : Commute (s i) (descProd (shift m s) n) :=
        h.commute_descProd_shift (by omega) (by omega)
      rw [← mul_assoc, ih hlt (by omega), mul_assoc, hc.eq, ← mul_assoc]
    · subst heq
      rw [blockProd_succ_left]
      have hc : Commute (s (n + i)) (blockProd s i n) :=
        h.commute_blockProd (by omega) (by omega)
      have hu : Rel (shift i s) (n + 1) := (h.shifted i).mono (by omega)
      have h1 := hu.descProd_mul_descProd_shift (k := n) (by omega)
      have h2 : descProd (shift i s) (n + 1) = descProd (shift 1 (shift i s)) n * s i := by
        rw [descProd_succ_eq]
        simp
      have h3 : shift 1 (shift i s) = shift (i + 1) s := shift_shift 1 i
      have h4 : descProd (shift i s) (n + 1) = s (n + i) * descProd (shift i s) n := by
        rw [descProd_succ, shift_apply, Nat.add_comm]
      rw [h3] at h1 h2
      calc s (n + i) * (blockProd s i n * descProd (shift i s) n * descProd (shift (i + 1) s) n)
          = blockProd s i n * (s (n + i) * descProd (shift i s) n) *
              descProd (shift (i + 1) s) n := by
            rw [← mul_assoc, ← mul_assoc, hc.eq]
            simp only [mul_assoc]
        _ = blockProd s i n *
              (descProd (shift i s) (n + 1) * descProd (shift (i + 1) s) n) := by
            rw [← h4, mul_assoc]
        _ = blockProd s i n * (descProd (shift i s) n * descProd (shift i s) (n + 1)) := by
            rw [h1]
        _ = blockProd s i n * descProd (shift i s) n * descProd (shift (i + 1) s) n * s i := by
            rw [h2]
            simp only [mul_assoc]

/-- A generator of the second cable passes through the crossing: above the crossing the cable
occupies the places `0, …, n - 1`, below it the places `m, …, m + n - 1`. -/
lemma Rel.mul_blockProd' (h : Rel s M) {m n i : ℕ} (hi : i + 1 < n) (hmn : m + n ≤ M + 1) :
    s i * blockProd s m n = blockProd s m n * s (m + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := (h.shifted m).descProd_mul_succ (k := n) (i := i) hi (by omega)
    rw [shift_apply, shift_apply] at h1
    rw [blockProd_succ_left, ← mul_assoc, ih (by omega), mul_assoc, ← h1, ← mul_assoc,
      show m + 1 + i = m + (i + 1) by omega]

/-- An ascending product of generators of the first cable passes through the crossing. -/
lemma Rel.ascProd_mul_blockProd (h : Rel s M) {m n k : ℕ} (hk : k < m) (hmn : m + n ≤ M + 1) :
    Garside.ascProd (shift n s) k * blockProd s m n = blockProd s m n * Garside.ascProd s k := by
  induction k with
  | zero => simp [Garside.ascProd_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, Garside.ascProd_succ, shift_apply, mul_assoc,
      h.mul_blockProd (by omega) hmn, ← mul_assoc, ih (by omega), mul_assoc]

end ArtinFamily

namespace Braid

open BraidGroup ArtinFamily

/-! ### The bridge to families indexed by natural numbers -/

/-- The crossing of two cables is the product of the descending blocks of the family of Artin
generators indexed by the natural numbers. -/
theorem blockCrossing_eq_blockProd (m n : ℕ) :
    blockCrossing m n = blockProd (σNat (m + n)) m n := by
  unfold blockCrossing blockProd
  rw [← List.map_coe_finRange_eq_range (n := m), List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [Function.comp_apply, descProd_eq_prod, ← List.map_coe_finRange_eq_range (n := n),
    ← List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, shift_apply, σNat_of_lt]

/-- A cable of `m` strands that crosses no strand is the trivial braid. -/
@[simp]
theorem blockCrossing_zero_right (m : ℕ) : blockCrossing m 0 = 1 := by
  rw [blockCrossing_eq_blockProd, blockProd_zero_right]

/-- The empty cable crossing `n` strands is the trivial braid. -/
@[simp]
theorem blockCrossing_zero_left (n : ℕ) : blockCrossing 0 n = 1 := by
  rw [blockCrossing_eq_blockProd, blockProd_zero_left]

/-! ### Adding a strand -/

/-- The inclusion `B_N → B_{N+1}` on the family of generators indexed by natural numbers. -/
theorem inclSucc_σNat {N k : ℕ} (h : k < N - 1) :
    inclSucc N (σNat N k) = σNat (N + 1) k := by
  rw [σNat_of_lt h, inclSucc_σ, σNat_of_lt (show k < N + 1 - 1 by omega)]

/-- The inclusion `B_N → B_{N+1}` on a descending block. -/
theorem inclSucc_descProd_shift {N j n : ℕ} (h : j + n ≤ N - 1) :
    inclSucc N (descProd (shift j (σNat N)) n) = descProd (shift j (σNat (N + 1))) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descProd_succ, map_mul, ih (by omega), shift_apply, inclSucc_σNat (by omega),
      descProd_succ, shift_apply]

/-- The inclusion `B_N → B_{N+1}` on an ascending product of generators. -/
theorem inclSucc_ascProd_shift {N j k : ℕ} (h : j + k ≤ N - 1) :
    inclSucc N (Garside.ascProd (shift j (σNat N)) k) =
      Garside.ascProd (shift j (σNat (N + 1))) k := by
  induction k with
  | zero => simp [Garside.ascProd_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, map_mul, ih (by omega), shift_apply, inclSucc_σNat (by omega),
      Garside.ascProd_succ, shift_apply]

/-- The inclusion `B_N → B_{N+1}` on a product of descending blocks. -/
theorem inclSucc_blockProd {N m n : ℕ} (h : m + n ≤ N) :
    inclSucc N (blockProd (σNat N) m n) = blockProd (σNat (N + 1)) m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockProd_succ_left, map_mul, ih (by omega), inclSucc_descProd_shift (by omega),
      blockProd_succ_left]

/-- Splitting off the last strand of the second cable: in `X_{m+1,n+1}` this strand first
crosses the `m + 1` strands of the first cable, and what follows is `X_{m+1,n}` on the other
strands. The last crossing of the first part is the only one that uses the last generator. -/
theorem blockCrossing_succ_right (m n : ℕ) :
    blockCrossing (m + 1) (n + 1) =
      inclSucc (m + 1 + n) (Garside.ascProd (shift n (σNat (m + 1 + n))) m) *
        σNat (m + 1 + n + 1) (n + m) * inclSucc (m + 1 + n) (blockCrossing (m + 1) n) := by
  have h := σNat_rel (m + 1 + n + 1)
  rw [blockCrossing_eq_blockProd, blockCrossing_eq_blockProd, inclSucc_blockProd le_rfl,
    inclSucc_ascProd_shift (by omega)]
  exact h.blockProd_succ_right (m := m + 1) (n := n) (by omega)

/-! ### Permutation, exponent sum, positivity -/

/-- The permutation of a descending block `σ (j + n - 1) * ⋯ * σ j` carries `j` to `j + n` and
lowers the points `j + 1, …, j + n` by one. -/
theorem toPerm_descProd_shift_apply_val {N j n : ℕ} (h : j + n ≤ N - 1) (x : Fin N) :
    (toPerm N (descProd (shift j (σNat N)) n) x).val =
      if x.val = j then j + n else if j < x.val ∧ x.val ≤ j + n then x.val - 1 else x.val := by
  induction n generalizing x with
  | zero =>
    rw [descProd_zero, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ n ih =>
    rw [descProd_succ, map_mul, Equiv.Perm.mul_apply, shift_apply,
      toPerm_σNat_apply_val (by omega), ih (by omega)]
    split_ifs <;> omega

/-- The permutation of a product of descending blocks raises the points `0, …, m - 1` by `n`
and lowers the points `m, …, m + n - 1` by `m`. -/
theorem toPerm_blockProd_apply_val {N m n : ℕ} (h : m + n ≤ N) (x : Fin N) :
    (toPerm N (blockProd (σNat N) m n) x).val =
      if x.val < m then x.val + n else if x.val < m + n then x.val - m else x.val := by
  induction m generalizing x with
  | zero =>
    rw [blockProd_zero_left, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rw [blockProd_succ_left, map_mul, Equiv.Perm.mul_apply, ih (by omega),
      toPerm_descProd_shift_apply_val (by omega)]
    split_ifs <;> omega

/-- The permutation of `X_{m,n}` carries the point `x < m` to `x + n` and the point `x ≥ m` to
`x - m`: read from the bottom to the top, the first cable moves to the right of the second. -/
theorem toPerm_blockCrossing_apply_val (m n : ℕ) (x : Fin (m + n)) :
    (toPerm (m + n) (blockCrossing m n) x).val = if x.val < m then x.val + n else x.val - m := by
  rw [blockCrossing_eq_blockProd, toPerm_blockProd_apply_val le_rfl, if_pos x.isLt]

/-- The permutation of `X_{m,n}` is the `n`-th power of the cyclic rotation of the `m + n`
points: it is the permutation of the torus braid on `m + n` strands with `n` twists. -/
theorem toPerm_blockCrossing (m n : ℕ) :
    toPerm (m + n) (blockCrossing m n) = finRotate (m + n) ^ n := by
  have hrot := toPerm_torusBraid (m + n) (n : ℤ)
  rw [zpow_natCast] at hrot
  rw [← hrot]
  ext x
  rw [toPerm_blockCrossing_apply_val, toPerm_torusBraid_natCast_apply_val]
  have hx := x.isLt
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The exponent sum of a member of the family of generators. -/
theorem toAdd_exponentSum_σNat {N k : ℕ} (h : k < N - 1) :
    Multiplicative.toAdd (exponentSum N (σNat N k)) = 1 := by
  rw [σNat_of_lt h, toAdd_exponentSum_σ]

/-- The exponent sum of a descending block is its number of generators. -/
theorem toAdd_exponentSum_descProd_shift {N j n : ℕ} (h : j + n ≤ N - 1) :
    Multiplicative.toAdd (exponentSum N (descProd (shift j (σNat N)) n)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descProd_succ, toAdd_exponentSum_mul, ih (by omega), shift_apply,
      toAdd_exponentSum_σNat (by omega)]
    push_cast
    ring

/-- The exponent sum of `X_{m,n}` is `m * n`: it has one positive crossing for each pair of a
strand of the first cable and a strand of the second. -/
theorem toAdd_exponentSum_blockCrossing (m n : ℕ) :
    Multiplicative.toAdd (exponentSum (m + n) (blockCrossing m n)) = m * n := by
  rw [blockCrossing_eq_blockProd]
  have key : ∀ k, k ≤ m →
      Multiplicative.toAdd (exponentSum (m + n) (blockProd (σNat (m + n)) k n)) = k * n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [blockProd_succ_left, toAdd_exponentSum_mul, ih (by omega),
        toAdd_exponentSum_descProd_shift (by omega)]
      push_cast
      ring
  exact key m le_rfl

/-- `X_{m,n}` is a positive braid. -/
theorem blockCrossing_mem_positiveSubmonoid (m n : ℕ) :
    blockCrossing m n ∈ positiveSubmonoid (m + n) := by
  unfold blockCrossing
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  apply Submonoid.list_prod_mem
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact Submonoid.subset_closure ⟨_, rfl⟩

/-- The permutation of `X_{m,n}` has `gcd m n` cycles, fixed points included: the closure of
`X_{m,n}` has `gcd m n` components. -/
theorem card_quotient_sameCycle_toPerm_blockCrossing {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (m + n) (blockCrossing m n)))) =
      Nat.gcd m n := by
  have hrot := toPerm_torusBraid (m + n) (n : ℤ)
  rw [zpow_natCast] at hrot
  rw [toPerm_blockCrossing, ← hrot, card_quotient_sameCycle_toPerm_torusBraid (by omega),
    Int.gcd_natCast_natCast, Nat.gcd_add_self_left]

/-! ### Braids in the cables pass through the crossing -/

/-- A generator of the first cable passes through the crossing: the first cable occupies the
places `n, …, n + m - 1` above `X_{m,n}` and the places `0, …, m - 1` below it. -/
theorem σ_mul_blockCrossing {m n i : ℕ} (hi : i + 1 < m) :
    σ (n := m + n) ⟨n + i, by omega⟩ * blockCrossing m n =
      blockCrossing m n * σ ⟨i, by omega⟩ := by
  rw [← σNat_of_lt (n := m + n) (k := n + i), ← σNat_of_lt (n := m + n) (k := i),
    blockCrossing_eq_blockProd]
  exact (σNat_rel (m + n)).mul_blockProd hi (by omega)

/-- A generator of the second cable passes through the crossing: the second cable occupies the
places `0, …, n - 1` above `X_{m,n}` and the places `m, …, m + n - 1` below it. -/
theorem σ_mul_blockCrossing' {m n i : ℕ} (hi : i + 1 < n) :
    σ (n := m + n) ⟨i, by omega⟩ * blockCrossing m n =
      blockCrossing m n * σ ⟨m + i, by omega⟩ := by
  rw [← σNat_of_lt (n := m + n) (k := i), ← σNat_of_lt (n := m + n) (k := m + i),
    blockCrossing_eq_blockProd]
  exact (σNat_rel (m + n)).mul_blockProd' hi (by omega)

/-! ### Markov equivalence with the torus braid -/

/-- One destabilisation of `X_{m+1,n+1}`, followed by a power of the product `σ 0 * ⋯ * σ (m - 1)`
of the generators of the first cable below the crossing: the last strand is removed, and the
product of the generators of the first cable appears once more. -/
theorem markovEquiv_blockCrossing_succ_mul_pow (m n k : ℕ) :
    MarkovEquiv
      ⟨m + 1 + n + 1,
        blockCrossing (m + 1) (n + 1) * Garside.ascProd (σNat (m + 1 + n + 1)) m ^ k⟩
      ⟨m + 1 + n, blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ (k + 1)⟩ := by
  have hrel := σNat_rel (m + 1 + n)
  have hd : Garside.ascProd (σNat (m + 1 + n + 1)) m =
      inclSucc (m + 1 + n) (Garside.ascProd (σNat (m + 1 + n)) m) := by
    have h := inclSucc_ascProd_shift (N := m + 1 + n) (j := 0) (k := m) (by omega)
    rw [shift_zero, shift_zero] at h
    exact h.symm
  have hnat : Garside.ascProd (shift n (σNat (m + 1 + n))) m * blockCrossing (m + 1) n =
      blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m := by
    rw [blockCrossing_eq_blockProd]
    exact hrel.ascProd_mul_blockProd (by omega) (by omega)
  have hstab : IsStabilisation
      ⟨m + 1 + n, blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ k *
        Garside.ascProd (shift n (σNat (m + 1 + n))) m⟩
      ⟨m + 1 + n + 1, inclSucc (m + 1 + n) (blockCrossing (m + 1) n *
        Garside.ascProd (σNat (m + 1 + n)) m ^ k *
          Garside.ascProd (shift n (σNat (m + 1 + n))) m) * σNat (m + 1 + n + 1) (n + m)⟩ := by
    refine ⟨⟨n + m, show n + m < m + 1 + n by omega⟩, show n + m + 1 = m + 1 + n by omega,
      Or.inl ?_⟩
    rw [σNat_of_lt (show n + m < m + 1 + n + 1 - 1 by omega)]
  have h1 : MarkovEquiv
      ⟨m + 1 + n + 1,
        blockCrossing (m + 1) (n + 1) * Garside.ascProd (σNat (m + 1 + n + 1)) m ^ k⟩
      ⟨m + 1 + n + 1, inclSucc (m + 1 + n) (blockCrossing (m + 1) n *
        Garside.ascProd (σNat (m + 1 + n)) m ^ k *
          Garside.ascProd (shift n (σNat (m + 1 + n))) m) * σNat (m + 1 + n + 1) (n + m)⟩ := by
    have h := MarkovEquiv.of_move (MarkovMove.mul_comm
      (inclSucc (m + 1 + n) (Garside.ascProd (shift n (σNat (m + 1 + n))) m) *
        σNat (m + 1 + n + 1) (n + m))
      (inclSucc (m + 1 + n) (blockCrossing (m + 1) n *
        Garside.ascProd (σNat (m + 1 + n)) m ^ k)))
    rw [blockCrossing_succ_right, hd, ← map_pow]
    simp only [map_mul, mul_assoc] at h ⊢
    exact h
  have h2 : MarkovEquiv
      ⟨m + 1 + n, blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ k *
        Garside.ascProd (shift n (σNat (m + 1 + n))) m⟩
      ⟨m + 1 + n, blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ (k + 1)⟩ := by
    have h := MarkovEquiv.of_move (MarkovMove.mul_comm
      (blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ k)
      (Garside.ascProd (shift n (σNat (m + 1 + n))) m))
    have e : Garside.ascProd (shift n (σNat (m + 1 + n))) m *
        (blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ k) =
        blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ (k + 1) := by
      rw [← mul_assoc, hnat, mul_assoc, ← pow_succ']
    rw [e] at h
    exact h
  exact h1.trans ((MarkovEquiv.of_move (.of_isStabilisation_rev hstab)).trans h2)

/-- `X_{m+1,n}` followed by the `k`-th power of the product of the generators of the first cable
is Markov equivalent to the torus braid on `m + 1` strands with `n + k` twists. -/
theorem markovEquiv_blockCrossing_mul_pow (m n k : ℕ) :
    MarkovEquiv
      ⟨m + 1 + n, blockCrossing (m + 1) n * Garside.ascProd (σNat (m + 1 + n)) m ^ k⟩
      ⟨m + 1, torusBraid (m + 1) ((n + k : ℕ) : ℤ)⟩ := by
  induction n generalizing k with
  | zero =>
    rw [blockCrossing_zero_right, one_mul, torusBraid_eq_ascProd_zpow, zpow_natCast,
      Nat.zero_add]
    exact MarkovEquiv.refl _
  | succ n ih =>
    have h := (markovEquiv_blockCrossing_succ_mul_pow m n k).trans (ih (k + 1))
    rw [show n + (k + 1) = n + 1 + k by omega] at h
    exact h

/-- For `m ≥ 1` the braid `X_{m,n}` on `m + n` strands is Markov equivalent to the torus braid
`(σ 0 * ⋯ * σ (m - 2)) ^ n` on `m` strands: the two braids have the same closure, the torus
link of type `(m, n)`. -/
theorem markovEquiv_blockCrossing_torusBraid {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MarkovEquiv ⟨m + n, blockCrossing m n⟩ ⟨m, torusBraid m (n : ℤ)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := markovEquiv_blockCrossing_mul_pow m n 0
  rw [pow_zero, mul_one, Nat.add_zero] at h
  exact h

/-! ### The mirror image -/

/-- The inverses of Markov equivalent braids are Markov equivalent. -/
theorem MarkovEquiv.inv {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    MarkovEquiv ⟨x.1, x.2⁻¹⟩ ⟨y.1, y.2⁻¹⟩ := by
  have key := MarkovEquiv.eq_of_invariant (X := Quot MarkovMove)
    (fun n β => Quot.mk MarkovMove ⟨n, β⁻¹⟩) ?_ ?_ ?_ h
  · exact Quot.eqvGen_exact key
  · intro n α γ
    refine Quot.eqvGen_sound ?_
    have h1 := MarkovEquiv.conj α γ⁻¹
    rw [show α⁻¹ * γ⁻¹ * α = (α⁻¹ * γ * α)⁻¹ by group] at h1
    exact h1.symm
  · intro n γ
    refine Quot.eqvGen_sound ?_
    have h1 := MarkovEquiv.stab_inv γ⁻¹
    have h2 := MarkovEquiv.conj (σ (n := n + 2) (Fin.last n))
      (inclSucc (n + 1) γ⁻¹ * (σ (n := n + 2) (Fin.last n))⁻¹)
    rw [show (σ (n := n + 2) (Fin.last n))⁻¹ *
        (inclSucc (n + 1) γ⁻¹ * (σ (n := n + 2) (Fin.last n))⁻¹) * σ (n := n + 2) (Fin.last n) =
        (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n))⁻¹ by rw [map_inv]; group] at h2
    exact (h1.trans h2).symm
  · intro n γ
    refine Quot.eqvGen_sound ?_
    have h1 := MarkovEquiv.stab γ⁻¹
    have h2 := MarkovEquiv.conj (σ (n := n + 2) (Fin.last n))⁻¹
      (inclSucc (n + 1) γ⁻¹ * σ (n := n + 2) (Fin.last n))
    rw [show ((σ (n := n + 2) (Fin.last n))⁻¹)⁻¹ *
        (inclSucc (n + 1) γ⁻¹ * σ (n := n + 2) (Fin.last n)) * (σ (n := n + 2) (Fin.last n))⁻¹ =
        (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹)⁻¹ by rw [map_inv]; group] at h2
    exact (h1.trans h2).symm

/-- For `m ≥ 1` the inverse of the crossing of a cable of `m` strands with a cable of `n`
strands is Markov equivalent to the torus braid on `m` strands with `-n` twists. -/
theorem markovEquiv_inv_blockCrossing_torusBraid_neg {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MarkovEquiv ⟨m + n, (blockCrossing m n)⁻¹⟩ ⟨m, torusBraid m (-(n : ℤ))⟩ := by
  rw [torusBraid_neg]
  exact (markovEquiv_blockCrossing_torusBraid hm n).inv

end Braid
