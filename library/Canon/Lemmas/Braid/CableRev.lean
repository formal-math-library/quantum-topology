import Canon.Lemmas.Braid.CableGen
import Canon.Lemmas.BraidRep.CableGen

/-!
# The crossing of two cables along its word, read backwards

When a word of crossings acts on the right, as braidings act on morphisms to a tensor power, the
product of the matrices of its letters is taken from the last letter to the first, and when
the strands are counted from the other end the crossing at the position `i` becomes the member
`c - i` of the family. This file shows that both changes together carry the word
`Braid.cableWord m k` of the crossing of two cables to the crossing `ArtinFamily.cableGen` of
the mirrored pair of cables.

* `ArtinFamily.prod_reverse_map_blockWord`: the members of a family listed by
  `Braid.blockWord a b`, multiplied from the last letter to the first, give
  `ArtinFamily.blockProd`.
* `ArtinFamily.Rel.blockProd_reverse`: for a family with the braid relations, counting the
  strands from the other end exchanges the two cables of a crossing.
* `ArtinFamily.Rel.prod_reverse_map_cableWord`: the word of the crossing of the cables `k`,
  `k + 1` of `k + k' + 2` cables gives the crossing of the cables `k'`, `k' + 1`.
* `ArtinFamily.Rel.inv`, `ArtinFamily.Rel.inv_cableGen`: the inverses of a family with the braid
  relations satisfy them, and their crossing of two cables is the inverse of the crossing.
-/

namespace Braid

/-- The word of the crossing of the cables `k`, `k + 1` is the word of the crossing of two
blocks of `m` strands, moved by `m k`. -/
theorem cableWord_eq_map_blockWord (m k : ℕ) :
    cableWord m k = (blockWord m m).map (· + m * k) := by
  simp only [cableWord, blockWord, List.map_flatMap, List.map_map]
  refine List.flatMap_congr fun s _ => List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  omega

end Braid

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- A descending product depends only on the members that occur in it. -/
private lemma descProd_congr_of_lt {s t : ℕ → G} {k : ℕ} (h : ∀ i, i < k → s i = t i) :
    descProd s k = descProd t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descProd_succ, descProd_succ, h k (by omega), ih fun i hi => h i (by omega)]

/-- The crossing of two cables depends only on the members of the family among their
strands. -/
lemma blockProd_congr {s t : ℕ → G} {m n : ℕ} (h : ∀ i, i + 1 < m + n → s i = t i) :
    blockProd s m n = blockProd t m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : descProd (shift m s) n = descProd (shift m t) n :=
      descProd_congr_of_lt fun i hi => by
        rw [shift_apply, shift_apply]
        exact h (m + i) (by omega)
    rw [blockProd_succ_left, blockProd_succ_left, ih fun i hi => h i (by omega), h1]

/-- The first members of a family, multiplied from the last to the first, give the descending
product. -/
lemma prod_reverse_map_range (s : ℕ → G) (b : ℕ) :
    (((List.range b).map s).reverse).prod = descProd s b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append, ih,
      descProd_succ]
    simp

/-- The members of a family listed by the word `Braid.blockWord a b` of the crossing of two
blocks of strands, multiplied from the last letter to the first, give the crossing
`blockProd` of the two cables. -/
lemma prod_reverse_map_blockWord (s : ℕ → G) (a b : ℕ) :
    (((Braid.blockWord a b).map s).reverse).prod = blockProd s a b := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih =>
    have h1 : blockProd s (a + 1) b = descProd s b * blockProd (shift 1 s) a b := by
      rw [Nat.add_comm a 1, blockProd_add_left]
      congr 1
      simp [blockProd]
    have h2 : (s ∘ fun i => i + 1) = shift 1 s := by
      funext i
      simp [shift, Nat.add_comm]
    rw [Braid.blockWord_succ, List.map_append, List.reverse_append, List.prod_append,
      prod_reverse_map_range, List.map_map, h2, ih, h1]

/-- The descending product of a family read backwards is the ascending product. -/
lemma descProd_reverse (s : ℕ → G) (b : ℕ) :
    descProd (fun i => s (b - 1 - i)) b = Garside.ascProd s b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [descProd_succ_eq, Garside.ascProd_succ, ← ih]
    congr 1
    · refine descProd_congr_of_lt fun i hi => ?_
      rw [shift_apply]
      congr 1
      omega

/-- Adding one strand on the left of the second cable: the crossing with a cable of `n + 1`
strands is the crossing of the first cable, moved by one, with the last `n` strands, followed
by the ascending product `s 0 * ⋯ * s (m - 1)` that carries the new strand across. -/
lemma Rel.blockProd_succ_right' (h : Rel s M) {m n : ℕ} (hmn : m + n ≤ M) :
    blockProd s m (n + 1) = blockProd (shift 1 s) m n * Garside.ascProd s m := by
  induction n with
  | zero =>
    rw [h.blockProd_succ_right hmn]
    simp
  | succ n ih =>
    have h1 : Rel (shift 1 s) (M - 1) := h.shifted 1
    have h2 : shift n (shift 1 s) = shift (n + 1) s := by
      rw [shift_shift, Nat.add_comm]
    rw [h.blockProd_succ_right hmn, ih (by omega), ← mul_assoc,
      h1.blockProd_succ_right (m := m) (n := n) (by omega), h2]

/-- For a family with the braid relations, counting the strands of two adjacent cables of `a`
and `b` strands from the other end exchanges the two cables of the crossing. -/
lemma Rel.blockProd_reverse (h : Rel s M) {a b : ℕ} (hab : a + b ≤ M + 1) :
    blockProd (fun i => s (a + b - 2 - i)) a b = blockProd s b a := by
  induction a generalizing s M with
  | zero => simp
  | succ a ih =>
    have h1 : Rel (shift 1 s) (M - 1) := h.shifted 1
    have h2 : blockProd (fun i => s (a + 1 + b - 2 - i)) a b = blockProd (shift 1 s) b a := by
      rw [← ih h1 (by omega)]
      refine blockProd_congr fun i hi => ?_
      rw [shift_apply]
      congr 1
      omega
    have h3 : descProd (shift a fun i => s (a + 1 + b - 2 - i)) b = Garside.ascProd s b := by
      rw [← descProd_reverse]
      refine descProd_congr_of_lt fun i hi => ?_
      rw [shift_apply]
      congr 1
      omega
    rw [blockProd_succ_left, h2, h3, h.blockProd_succ_right' (by omega)]

/-- **The word of a cable crossing, read backwards.** For a family `s` with the braid relations
among the strands of `k + k' + 2` cables of `m` strands, the members `s (c - i)`, with
`c = m (k + k' + 2) - 2` the last position, for the letters `i` of the word `Braid.cableWord m k`
of the crossing of the cables `k`, `k + 1`, multiplied from the last letter to the first, give
the crossing of the cables `k'`, `k' + 1`. -/
theorem Rel.prod_reverse_map_cableWord (h : Rel s M) {m k k' : ℕ}
    (hM : m * (k + k' + 2) ≤ M + 1) :
    (((Braid.cableWord m k).map fun i => s (m * (k + k' + 2) - 2 - i)).reverse).prod =
      cableGen s m k' := by
  have h1 : Rel (shift (m * k') s) (M - m * k') := h.shifted (m * k')
  have e : m * (k + k' + 2) = m * k + m * k' + (m + m) := by ring
  rw [Braid.cableWord_eq_map_blockWord, List.map_map, prod_reverse_map_blockWord, cableGen_def,
    ← h1.blockProd_reverse (by omega)]
  refine blockProd_congr fun i hi => ?_
  simp only [Function.comp_apply, shift_apply]
  congr 1
  omega

/-- The inverses of a family with the braid relations satisfy the braid relations. -/
lemma Rel.inv (h : Rel s M) : Rel (fun i => (s i)⁻¹) M where
  comm i j hij hj := by
    rw [← mul_inv_rev, ← mul_inv_rev, h.comm i j hij hj]
  braid i hi := by
    rw [← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← mul_assoc,
      h.braid i hi]

/-- The inverse of a descending product is the ascending product of the inverses. -/
lemma inv_descProd (s : ℕ → G) (b : ℕ) :
    (descProd s b)⁻¹ = Garside.ascProd (fun i => (s i)⁻¹) b := by
  induction b with
  | zero => simp [Garside.ascProd_zero]
  | succ b ih => rw [descProd_succ, mul_inv_rev, ih, Garside.ascProd_succ]

/-- For a family with the braid relations, the inverse of the crossing of two cables is the
crossing, with the two cables exchanged, in the family of the inverses. -/
lemma Rel.inv_blockProd (h : Rel s M) {a b : ℕ} (hab : a + b ≤ M + 1) :
    (blockProd s a b)⁻¹ = blockProd (fun i => (s i)⁻¹) b a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [blockProd_succ_left, mul_inv_rev, ih (by omega), inv_descProd,
      h.inv.blockProd_succ_right (by omega)]
    rfl

/-- For a family with the braid relations, the crossing of two adjacent cables in the family
of the inverses is the inverse of the crossing. -/
theorem Rel.inv_cableGen (h : Rel s M) {m k : ℕ} (hM : m * (k + 2) ≤ M + 1) :
    cableGen (fun i => (s i)⁻¹) m k = (cableGen s m k)⁻¹ := by
  have h1 : Rel (shift (m * k) s) (M - m * k) := h.shifted (m * k)
  have e : m * (k + 2) = m * k + (m + m) := by ring
  rw [cableGen_def, cableGen_def, h1.inv_blockProd (by omega)]
  rfl

end ArtinFamily
