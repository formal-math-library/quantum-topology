import Canon.Lemmas.Braid.BlockCrossing

/-!
# The crossing of two adjacent cables

Let `s : ℕ → G` be a family in a group whose first members satisfy the braid relations, thought
of as the Artin generators on strands that are grouped into cables of `m` strands each: the
cable `k` consists of the strands `m k, …, m k + m - 1`. The element
`ArtinFamily.cableGen s m k` crosses the cable `k` with the cable `k + 1`; it is the crossing
`ArtinFamily.blockProd` of two cables of `m` strands, moved to the place `m k`.

* `ArtinFamily.Rel.mul_cableGen`, `ArtinFamily.Rel.mul_cableGen'`: a generator inside one of the
  two cables passes through the crossing and comes out inside the other place.
* `ArtinFamily.Rel.commute_cableGen_of_lt`, `ArtinFamily.Rel.commute_cableGen_of_le`: generators
  away from the two cables commute with the crossing.
* `ArtinFamily.Rel.mul_cableGen_mul_cableGen`: every generator among the strands of the cables
  `k` and `k + 1`, also the one at their common boundary, passes through the product of the
  crossings `k` and `k + 1` and comes out `m` places further.
* `ArtinFamily.Rel.cableGen_rel`: the crossings of adjacent cables satisfy the braid relations.
-/

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The product of the blocks `D_0, …, D_{a + b - 1}` splits after the first `a` blocks. -/
lemma blockProd_add_left (s : ℕ → G) (a b n : ℕ) :
    blockProd s (a + b) n = blockProd s a n * blockProd (shift a s) b n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, blockProd_succ_left, ih, blockProd_succ_left, mul_assoc, shift_shift]

/-- An element that commutes with the members of index below `m + n - 1` commutes with the
product of the blocks `D_0, …, D_{m - 1}` of length `n`. -/
lemma commute_blockProd_of_forall {x : G} {m n : ℕ}
    (hx : ∀ i, i + 1 < m + n → Commute x (s i)) : Commute x (blockProd s m n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockProd_succ_left]
    refine (ih fun i hi => hx i (by omega)).mul_right ?_
    exact descProd_commute fun i hi => by
      rw [shift_apply]
      exact hx _ (by omega)

/-- An element `y` that carries each of the first `K` members of a family `s` to the
corresponding member of a family `t` carries descending products to descending products. -/
lemma descProd_shift_mul_of_forall {t : ℕ → G} {y : G} {K : ℕ}
    (hy : ∀ i, i < K → t i * y = y * s i) (j : ℕ) :
    ∀ k, j + k ≤ K → descProd (shift j t) k * y = y * descProd (shift j s) k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [descProd_succ, descProd_succ, shift_apply, shift_apply, mul_assoc,
      descProd_shift_mul_of_forall hy j k (by omega), ← mul_assoc, hy _ (by omega), mul_assoc]

/-- An element `y` that carries each of the first `K` members of a family `s` to the
corresponding member of a family `t` carries the crossing of two cables to the crossing. -/
lemma blockProd_mul_of_forall {t : ℕ → G} {y : G} {K : ℕ}
    (hy : ∀ i, i < K → t i * y = y * s i) {m n : ℕ} (hmn : m + n ≤ K + 1) :
    blockProd t m n * y = y * blockProd s m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [blockProd_succ_left, blockProd_succ_left, mul_assoc,
        descProd_shift_mul_of_forall hy m n (by omega), ← mul_assoc, ih (by omega), mul_assoc]

/-- The crossing of the cables `k` and `k + 1`, each of `m` strands, the cable `k` consisting of
the strands `m k, …, m k + m - 1`: the crossing `blockProd` of two cables of `m` strands in the
family moved by `m k`. -/
def cableGen (s : ℕ → G) (m k : ℕ) : G :=
  blockProd (shift (m * k) s) m m

lemma cableGen_def (s : ℕ → G) (m k : ℕ) : cableGen s m k = blockProd (shift (m * k) s) m m :=
  rfl

/-- A generator inside the cable `k` passes through the crossing of the cables `k` and `k + 1`
and comes out inside the place of the cable `k + 1`. -/
lemma Rel.mul_cableGen (h : Rel s M) {m k i : ℕ} (hi : i + 1 < m) (hM : m * (k + 2) ≤ M + 1) :
    s (m * k + m + i) * cableGen s m k = cableGen s m k * s (m * k + i) := by
  have hu : Rel (shift (m * k) s) (M - m * k) := h.shifted (m * k)
  have h1 := hu.mul_blockProd (m := m) (n := m) hi (by
    have : m * (k + 2) = m * k + (m + m) := by ring
    omega)
  simpa [cableGen, shift_apply, Nat.add_assoc] using h1

/-- A generator inside the cable `k + 1` passes through the crossing of the cables `k` and
`k + 1` and comes out inside the place of the cable `k`. -/
lemma Rel.mul_cableGen' (h : Rel s M) {m k i : ℕ} (hi : i + 1 < m) (hM : m * (k + 2) ≤ M + 1) :
    s (m * k + i) * cableGen s m k = cableGen s m k * s (m * k + m + i) := by
  have hu : Rel (shift (m * k) s) (M - m * k) := h.shifted (m * k)
  have h1 := hu.mul_blockProd' (m := m) (n := m) hi (by
    have : m * (k + 2) = m * k + (m + m) := by ring
    omega)
  simpa [cableGen, shift_apply, Nat.add_assoc] using h1

/-- A generator to the left of the cable `k`, not touching it, commutes with the crossing of
the cables `k` and `k + 1`. -/
lemma Rel.commute_cableGen_of_lt (h : Rel s M) {m k i : ℕ} (hi : i + 2 ≤ m * k)
    (hM : m * (k + 2) ≤ M + 1) : Commute (s i) (cableGen s m k) := by
  refine commute_blockProd_of_forall fun j hj => ?_
  rw [shift_apply]
  have : m * (k + 2) = m * k + (m + m) := by ring
  exact (h.commute (by omega) (by omega) (Or.inl (by omega)))

/-- A generator to the right of the cable `k + 1`, not touching it, commutes with the crossing
of the cables `k` and `k + 1`. -/
lemma Rel.commute_cableGen_of_le (h : Rel s M) {m k i : ℕ} (hi : m * (k + 2) ≤ i) (hiM : i < M) :
    Commute (s i) (cableGen s m k) := by
  refine commute_blockProd_of_forall fun j hj => ?_
  rw [shift_apply]
  have : m * (k + 2) = m * k + (m + m) := by ring
  exact (h.commute hiM (by omega) (Or.inr (by omega)))

/-- The product of the crossings `k` and `k + 1` is the crossing of the double cable made of the
cables `k` and `k + 1` with the cable `k + 2`. -/
lemma cableGen_mul_cableGen_succ (s : ℕ → G) (m k : ℕ) :
    cableGen s m k * cableGen s m (k + 1) = blockProd (shift (m * k) s) (m + m) m := by
  rw [blockProd_add_left, cableGen, cableGen, shift_shift]
  congr 3

/-- Every generator among the strands of the cables `k` and `k + 1`, also the one at their
common boundary, passes through the product of the crossings `k` and `k + 1` and comes out `m`
places further. -/
lemma Rel.mul_cableGen_mul_cableGen (h : Rel s M) {m k i : ℕ} (hi : i + 1 < m + m)
    (hM : m * (k + 3) ≤ M + 1) :
    s (m * (k + 1) + i) * (cableGen s m k * cableGen s m (k + 1)) =
      cableGen s m k * cableGen s m (k + 1) * s (m * k + i) := by
  have hu : Rel (shift (m * k) s) (M - m * k) := h.shifted (m * k)
  have h1 := hu.mul_blockProd (m := m + m) (n := m) hi (by
    have : m * (k + 3) = m * k + (m + m + m) := by ring
    omega)
  rw [cableGen_mul_cableGen_succ]
  have e : m * (k + 1) + i = m * k + (m + i) := by ring
  rw [e]
  simpa [shift_apply] using h1

/-- The braid relation between the crossings of adjacent cables. -/
lemma Rel.cableGen_braid (h : Rel s M) {m k : ℕ} (hM : m * (k + 3) ≤ M + 1) :
    cableGen s m k * cableGen s m (k + 1) * cableGen s m k =
      cableGen s m (k + 1) * cableGen s m k * cableGen s m (k + 1) := by
  have key : blockProd (shift m (shift (m * k) s)) m m *
      (cableGen s m k * cableGen s m (k + 1)) =
      cableGen s m k * cableGen s m (k + 1) * blockProd (shift (m * k) s) m m := by
    refine blockProd_mul_of_forall (K := m + m - 1) (fun i hi => ?_) (by omega)
    have h1 := h.mul_cableGen_mul_cableGen (k := k) (i := i) (by omega) hM
    rw [shift_apply, shift_apply, shift_apply]
    have e : m * k + (m + i) = m * (k + 1) + i := by ring
    rw [e]
    exact h1
  have e2 : shift m (shift (m * k) s) = shift (m * (k + 1)) s := by
    rw [shift_shift]
    congr 1
  rw [e2] at key
  change cableGen s m (k + 1) * _ = _ * cableGen s m k at key
  rw [← key, mul_assoc]

/-- Crossings of cables that are not adjacent commute. -/
lemma Rel.cableGen_comm (h : Rel s M) {m k k' : ℕ} (hkk : k + 2 ≤ k')
    (hM : m * (k' + 2) ≤ M + 1) :
    cableGen s m k * cableGen s m k' = cableGen s m k' * cableGen s m k := by
  have hc : Commute (cableGen s m k') (cableGen s m k) := by
    refine (commute_blockProd_of_forall fun j hj => ?_).symm
    rw [shift_apply]
    have h1 : m * (k + 2) ≤ m * k' := Nat.mul_le_mul_left m hkk
    have h2 : m * (k' + 2) = m * k' + (m + m) := by ring
    exact (h.commute_cableGen_of_le (by omega) (by omega)).symm
  exact hc.eq.symm

/-- The crossings of adjacent cables satisfy the braid relations: the first `K` of them, when
the `K + 1` cables that they involve lie among the strands of the family. -/
theorem Rel.cableGen_rel (h : Rel s M) {m K : ℕ} (hM : m * (K + 1) ≤ M + 1) :
    Rel (cableGen s m) K where
  comm i j hij hj := by
    have h1 : m * (j + 2) ≤ m * (K + 1) := Nat.mul_le_mul_left m (by omega)
    exact h.cableGen_comm hij (by omega)
  braid i hi := by
    have h1 : m * (i + 3) ≤ m * (K + 1) := Nat.mul_le_mul_left m (by omega)
    exact h.cableGen_braid (by omega)

end ArtinFamily
