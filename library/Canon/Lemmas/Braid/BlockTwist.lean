import Canon.Lemmas.Braid.ShuffleTwist
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.BlockCrossing
import Mathlib.Data.Bool.Count

/-!
# Block twists

The homology of the full twist can be computed through complexes indexed by the sequences `v` of
zeros and ones in which the strands of the ones form a block on the left. The braid of the
complex of `v` is built one letter at a time, from the left end of `v` to its right end: a one
adds a strand on the right and moves it next to the block, by conjugation; a zero adds a strand
on the right that runs once around all the strands before it.

This file defines these braids for a family `s : ℕ → G` in a group whose first members satisfy
Artin's braid relations, so that a braid on `n` strands and the same braid with one more straight
strand on its right are the same expression, and proves the identities between them that an
induction over the sequences uses. The last part reads them in the braid groups.

## Main definitions

* `Garside.blockTwist s v`: the block twist `W_v` of a sequence `v`, with `W_[] = 1`,
  `W_{v·1} = (s ℓ * ⋯ * s (n - 1)) * W_v * (s ℓ * ⋯ * s (n - 1))⁻¹` and
  `W_{v·0} = (s (n - 1) * ⋯ * s 0) * (s 0 * ⋯ * s (n - 1)) * W_v`, where `v` has length `n` and
  `ℓ` ones.
* `Braid.blockTwist N v`: the same braid on `N` strands.

## Main results

For a sequence `v` of length `n` with `ℓ` ones and `k` zeros, and a family that satisfies the braid
relations among `s 0, …, s (n - 1)`:

* `Garside.ArtinFamily.blockTwist_false_cons`:
  `W_{0·v} = (s ℓ * ⋯ * s (n - 1)) * W_v * (s (n - 1) * ⋯ * s ℓ)`;
* `Garside.ArtinFamily.blockTwist_true_cons`: `W_{1·v}` is the conjugate of `W_{0·v}` by
  `s (ℓ - 1) * ⋯ * s 0`;
* `Garside.ArtinFamily.ascRun_mul_blockTwist_append_false`: the conjugate of `W_{v·0}` by
  `s ℓ * ⋯ * s (n - 1)` is `W_{0·v}` times the Young–Jucys–Murphy element of the strand `ℓ`;
* `Garside.ArtinFamily.inv_ascRun_mul_mul_ascRun`: the two ways to move a crossing through a run;
* `Garside.ArtinFamily.blockTwist_replicate_false`: the block twist of `n + 1` zeros is the full
  twist on `n + 1` strands, and `Braid.blockTwist_replicate_false`: in the braid group on `n`
  strands the block twist of `n` zeros is the square of the Garside element.
-/

namespace Garside

section Group

variable {G : Type*} [Group G]

/-! ### Moving a run through a longer run -/

namespace ArtinFamily

variable {s : ℕ → G} {m : ℕ}

/-- An ascending run moves through the run that is longer by one member, and is raised by one
index. -/
theorem ascRun_mul_ascRun (h : ArtinFamily s m) {a k : ℕ} (hk : a + k + 1 ≤ m) :
    ascRun s a (k + 1) * ascRun s a k = ascRun s (a + 1) k * ascRun s a (k + 1) := by
  have key : MulAut.conj (ascRun s a (k + 1)) (ascRun s a k) = ascRun s (a + 1) k := by
    rw [← ascRun_shift, ← MonoidHom.coe_coe, map_ascRun]
    refine ascRun_congr fun i hi hik => ?_
    rw [MonoidHom.coe_coe, MulAut.conj_apply, h.ascRun_mul hi (by omega) (by omega),
      mul_inv_cancel_right]
  rw [← key, MulAut.conj_apply, inv_mul_cancel_right]

/-- A descending run moves through the ascending run that is longer by one member, and is raised
by one index. -/
theorem ascRun_mul_descRun (h : ArtinFamily s m) {a k : ℕ} (hk : a + k + 1 ≤ m) :
    ascRun s a (k + 1) * descRun s a k = descRun s (a + 1) k * ascRun s a (k + 1) := by
  have key : MulAut.conj (ascRun s a (k + 1)) (descRun s a k) = descRun s (a + 1) k := by
    rw [← descRun_shift, ← MonoidHom.coe_coe, map_descRun]
    refine descRun_congr fun i hi hik => ?_
    rw [MonoidHom.coe_coe, MulAut.conj_apply, h.ascRun_mul hi (by omega) (by omega),
      mul_inv_cancel_right]
  rw [← key, MulAut.conj_apply, inv_mul_cancel_right]

/-- A crossing in front of a run, conjugated by the run, is the crossing behind the run that
starts one strand earlier, conjugated by the inverse of that run:
`(s (p + 1) * ⋯ * s (p + k))⁻¹ * s p * (s (p + 1) * ⋯ * s (p + k)) =
(s p * ⋯ * s (p + k - 1)) * s (p + k) * (s p * ⋯ * s (p + k - 1))⁻¹`. -/
theorem inv_ascRun_mul_mul_ascRun (h : ArtinFamily s m) {p k : ℕ} (hk : p + k + 1 ≤ m) :
    (ascRun s (p + 1) k)⁻¹ * s p * ascRun s (p + 1) k =
      ascRun s p k * s (p + k) * (ascRun s p k)⁻¹ := by
  rw [mul_assoc, ← ascRun_succ', ← ascRun_succ, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq]
  exact h.ascRun_mul_ascRun hk

end ArtinFamily

/-! ### The block twist of a sequence -/

/-- The block twist of the sequence whose letters are listed from the last to the first. -/
def blockTwistAux (s : ℕ → G) : List Bool → G
  | [] => 1
  | true :: u => ascRun s (u.count true) (u.count false) * blockTwistAux s u *
      (ascRun s (u.count true) (u.count false))⁻¹
  | false :: u => jucysMurphy s 0 u.length * blockTwistAux s u

/-- The block twist `W_v` of a sequence `v` of zeros (`false`) and ones (`true`), for a family `s`
of crossings. It is built from the left end of `v` to its right end. A one at the end of a
sequence with `ℓ` ones and `k` zeros adds a strand on the right and conjugates by the run
`s ℓ * ⋯ * s (ℓ + k - 1)`, which brings the new strand next to the strands of the ones. A zero at
the end of a sequence of length `n` adds a strand on the right that runs once around the `n`
strands before it. -/
def blockTwist (s : ℕ → G) (v : List Bool) : G :=
  blockTwistAux s v.reverse

@[simp]
theorem blockTwist_nil (s : ℕ → G) : blockTwist s [] = 1 := rfl

/-- A one at the end of the sequence conjugates the block twist by the run over the strands of
the zeros. -/
theorem blockTwist_append_true (s : ℕ → G) (v : List Bool) :
    blockTwist s (v ++ [true]) =
      ascRun s (v.count true) (v.count false) * blockTwist s v *
        (ascRun s (v.count true) (v.count false))⁻¹ := by
  simp [blockTwist, blockTwistAux]

/-- A zero at the end of the sequence multiplies the block twist by the Young–Jucys–Murphy
element of the new strand. -/
theorem blockTwist_append_false (s : ℕ → G) (v : List Bool) :
    blockTwist s (v ++ [false]) = jucysMurphy s 0 v.length * blockTwist s v := by
  simp [blockTwist, blockTwistAux]

/-- An element that commutes with `s 0, …, s (n - 2)` commutes with the block twist of a sequence
of length `n`. -/
theorem commute_blockTwist {x : G} {s : ℕ → G} {v : List Bool}
    (h : ∀ i, i + 1 < v.length → Commute x (s i)) : Commute x (blockTwist s v) := by
  induction v using List.reverseRecOn with
  | nil => exact Commute.one_right x
  | append_singleton v b ih =>
    have hlen : (v ++ [b]).length = v.length + 1 := by simp
    have hsum := List.count_true_add_count_false v
    have ih' := ih fun i hi => h i (by omega)
    cases b
    · rw [blockTwist_append_false, jucysMurphy]
      exact ((commute_descRun fun i _ hi => h i (by omega)).mul_right
        (commute_ascRun fun i _ hi => h i (by omega))).mul_right ih'
    · rw [blockTwist_append_true]
      have hA : Commute x (ascRun s (v.count true) (v.count false)) :=
        commute_ascRun fun i _ hi => h i (by omega)
      exact (hA.mul_right ih').mul_right hA.inv_right

/-! ### The identities -/

namespace ArtinFamily

variable {s : ℕ → G} {m : ℕ}

/-- The Young–Jucys–Murphy element of the last strand commutes with the block twist of the
strands before it. -/
theorem commute_jucysMurphy_blockTwist (h : ArtinFamily s m) {v : List Bool} {n : ℕ}
    (hv : v.length ≤ n) (hn : n ≤ m) : Commute (jucysMurphy s 0 n) (blockTwist s v) :=
  commute_blockTwist fun i hi => h.commute_jucysMurphy (Nat.zero_le i) (by omega) (by omega)

/-- A crossing beyond the strands of a block twist commutes with it. -/
theorem commute_blockTwist_of_le (h : ArtinFamily s m) {v : List Bool} {j : ℕ}
    (hv : v.length ≤ j) (hj : j < m) : Commute (blockTwist s v) (s j) :=
  (commute_blockTwist fun i hi => (h.comm i j (by omega) hj).symm).symm

/-- A zero in front of the sequence: the block twist of `v`, between the run over the strands of
the zeros and its reverse, `W_{0·v} = (s ℓ * ⋯ * s (n - 1)) * W_v * (s (n - 1) * ⋯ * s ℓ)`. -/
theorem blockTwist_false_cons (h : ArtinFamily s m) {v : List Bool} (hv : v.length ≤ m) :
    blockTwist s (false :: v) =
      ascRun s (v.count true) (v.count false) * blockTwist s v *
        descRun s (v.count true) (v.count false) := by
  induction v using List.reverseRecOn with
  | nil => simp [blockTwist, blockTwistAux, jucysMurphy]
  | append_singleton v b ih =>
    have hlen : (v ++ [b]).length = v.length + 1 := by simp
    have hsum := List.count_true_add_count_false v
    have ih' := ih (by omega)
    have cW : blockTwist s v * s (v.count true + v.count false) =
        s (v.count true + v.count false) * blockTwist s v :=
      (h.commute_blockTwist_of_le (by omega) (by omega)).eq
    cases b
    · have hY : jucysMurphy s 0 (v.length + 1) =
          s (v.count true + v.count false) * jucysMurphy s 0 v.length *
            s (v.count true + v.count false) := by
        rw [jucysMurphy, jucysMurphy, descRun_succ, ascRun_succ, Nat.zero_add, hsum]
        simp only [mul_assoc]
      have cA : jucysMurphy s 0 (v.length + 1) * ascRun s (v.count true) (v.count false) =
          ascRun s (v.count true) (v.count false) * jucysMurphy s 0 (v.length + 1) :=
        (commute_ascRun fun i _ hi =>
          h.commute_jucysMurphy (Nat.zero_le i) (by omega) (by omega)).eq
      rw [← List.cons_append, blockTwist_append_false, ih', blockTwist_append_false]
      simp only [List.count_append, List.count_cons_self,
        List.count_cons_of_ne (by decide : (false : Bool) ≠ true), List.count_nil,
        List.length_cons, Nat.add_zero, Nat.zero_add]
      rw [ascRun_succ, descRun_succ]
      calc jucysMurphy s 0 (v.length + 1) *
            (ascRun s (v.count true) (v.count false) * blockTwist s v *
              descRun s (v.count true) (v.count false))
          = jucysMurphy s 0 (v.length + 1) * ascRun s (v.count true) (v.count false) *
              blockTwist s v * descRun s (v.count true) (v.count false) := by
            simp only [mul_assoc]
        _ = ascRun s (v.count true) (v.count false) *
              (s (v.count true + v.count false) * jucysMurphy s 0 v.length *
                s (v.count true + v.count false)) *
              blockTwist s v * descRun s (v.count true) (v.count false) := by
            rw [cA, hY]
        _ = ascRun s (v.count true) (v.count false) * s (v.count true + v.count false) *
              jucysMurphy s 0 v.length *
              (s (v.count true + v.count false) * blockTwist s v) *
              descRun s (v.count true) (v.count false) := by
            simp only [mul_assoc]
        _ = ascRun s (v.count true) (v.count false) * s (v.count true + v.count false) *
              (jucysMurphy s 0 v.length * blockTwist s v) *
              (s (v.count true + v.count false) * descRun s (v.count true) (v.count false)) := by
            rw [← cW]
            simp only [mul_assoc]
    · have c1 := h.ascRun_mul_ascRun (a := v.count true) (k := v.count false) (by omega)
      have c2 := h.ascRun_mul_descRun (a := v.count true) (k := v.count false) (by omega)
      rw [← List.cons_append, blockTwist_append_true, ih', blockTwist_append_true]
      simp only [List.count_append, List.count_cons_self,
        List.count_cons_of_ne (by decide : (true : Bool) ≠ false),
        List.count_cons_of_ne (by decide : (false : Bool) ≠ true), List.count_nil,
        Nat.add_zero]
      have hB : ascRun s (v.count true + 1) (v.count false) =
          ascRun s (v.count true) (v.count false + 1) * ascRun s (v.count true) (v.count false) *
            (ascRun s (v.count true) (v.count false + 1))⁻¹ :=
        eq_mul_inv_of_mul_eq c1.symm
      have hD : descRun s (v.count true + 1) (v.count false) =
          ascRun s (v.count true) (v.count false + 1) * descRun s (v.count true) (v.count false) *
            (ascRun s (v.count true) (v.count false + 1))⁻¹ :=
        eq_mul_inv_of_mul_eq c2.symm
      rw [hB, hD, ascRun_succ]
      have cW' : (s (v.count true + v.count false))⁻¹ * blockTwist s v *
          s (v.count true + v.count false) = blockTwist s v := by
        rw [mul_assoc, cW, inv_mul_cancel_left]
      calc ascRun s (v.count true) (v.count false) * s (v.count true + v.count false) *
            (ascRun s (v.count true) (v.count false) * blockTwist s v *
              descRun s (v.count true) (v.count false)) *
            (ascRun s (v.count true) (v.count false) * s (v.count true + v.count false))⁻¹
          = ascRun s (v.count true) (v.count false) * s (v.count true + v.count false) *
              ascRun s (v.count true) (v.count false) *
              ((s (v.count true + v.count false))⁻¹ * blockTwist s v *
                s (v.count true + v.count false)) *
              descRun s (v.count true) (v.count false) *
              (ascRun s (v.count true) (v.count false) * s (v.count true + v.count false))⁻¹ := by
            rw [cW']
            simp only [mul_assoc]
        _ = _ := by group

/-- A one in front of the sequence: `W_{1·v}` is the conjugate of `W_{0·v}` by the run
`s (ℓ - 1) * ⋯ * s 0` over the strands of the ones. -/
theorem blockTwist_true_cons (h : ArtinFamily s m) {v : List Bool} (hv : v.length ≤ m) :
    blockTwist s (true :: v) =
      (descRun s 0 (v.count true))⁻¹ * blockTwist s (false :: v) * descRun s 0 (v.count true) := by
  induction v using List.reverseRecOn with
  | nil => simp [blockTwist, blockTwistAux, jucysMurphy]
  | append_singleton v b ih =>
    have hlen : (v ++ [b]).length = v.length + 1 := by simp
    have hsum := List.count_true_add_count_false v
    have ih' := ih (by omega)
    cases b
    · have cg : Commute (jucysMurphy s 0 (v.length + 1)) (descRun s 0 (v.count true)) :=
        commute_descRun fun i _ hi =>
          h.commute_jucysMurphy (Nat.zero_le i) (by omega) (by omega)
      rw [← List.cons_append, blockTwist_append_false, ih', ← List.cons_append,
        blockTwist_append_false]
      simp only [List.count_append, List.count_cons_of_ne (by decide : (false : Bool) ≠ true),
        List.count_nil, Nat.add_zero, List.length_cons]
      rw [← mul_assoc, ← mul_assoc, cg.inv_right.eq]
      simp only [mul_assoc]
    · have cB : Commute (ascRun s (v.count true + 1) (v.count false))
          (descRun s 0 (v.count true)) :=
        commute_descRun fun i _ hi => (commute_ascRun fun j hj hjk =>
          h.comm i j (by omega) (by omega)).symm
      rw [← List.cons_append, blockTwist_append_true, ih', ← List.cons_append,
        blockTwist_append_true]
      simp only [List.count_append, List.count_cons_self,
        List.count_cons_of_ne (by decide : (true : Bool) ≠ false),
        List.count_cons_of_ne (by decide : (false : Bool) ≠ true), List.count_nil]
      rw [descRun_succ, Nat.zero_add, ascRun_succ' s (v.count true) (v.count false)]
      calc ascRun s (v.count true + 1) (v.count false) *
            ((descRun s 0 (v.count true))⁻¹ * blockTwist s (false :: v) *
              descRun s 0 (v.count true)) *
            (ascRun s (v.count true + 1) (v.count false))⁻¹
          = ascRun s (v.count true + 1) (v.count false) * (descRun s 0 (v.count true))⁻¹ *
              blockTwist s (false :: v) *
              (descRun s 0 (v.count true) * (ascRun s (v.count true + 1) (v.count false))⁻¹) := by
            simp only [mul_assoc]
        _ = (descRun s 0 (v.count true))⁻¹ * ascRun s (v.count true + 1) (v.count false) *
              blockTwist s (false :: v) *
              ((ascRun s (v.count true + 1) (v.count false))⁻¹ * descRun s 0 (v.count true)) := by
            rw [cB.inv_right.eq, cB.inv_left.eq]
        _ = _ := by group

/-- The conjugate of `W_{v·0}` by the run over the strands of the zeros is `W_{0·v}` times the
Young–Jucys–Murphy element of the strand `ℓ`, which runs once around the strands of the ones. -/
theorem ascRun_mul_blockTwist_append_false (h : ArtinFamily s m) {v : List Bool}
    (hv : v.length ≤ m) :
    ascRun s (v.count true) (v.count false) * blockTwist s (v ++ [false]) *
        (ascRun s (v.count true) (v.count false))⁻¹ =
      blockTwist s (false :: v) * jucysMurphy s 0 (v.count true) := by
  have hsum := List.count_true_add_count_false v
  have hY : jucysMurphy s 0 v.length =
      descRun s (v.count true) (v.count false) * jucysMurphy s 0 (v.count true) *
        ascRun s (v.count true) (v.count false) := by
    rw [jucysMurphy, jucysMurphy, ← hsum, descRun_add, ascRun_add, Nat.zero_add]
    simp only [mul_assoc]
  rw [blockTwist_append_false, (h.commute_jucysMurphy_blockTwist le_rfl hv).eq,
    h.blockTwist_false_cons hv, hY]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The block twist of `n + 1` zeros is the full twist on `n + 1` strands. -/
theorem blockTwist_replicate_false (h : ArtinFamily s m) {n : ℕ} (hn : n ≤ m) :
    blockTwist s (List.replicate (n + 1) false) = halfTwist s n ^ 2 := by
  induction n with
  | zero => simp [blockTwist, blockTwistAux, jucysMurphy, halfTwist]
  | succ n ih =>
    have hJ : Commute (jucysMurphy s 0 (n + 1)) (halfTwist s n ^ 2) :=
      (commute_halfTwist fun i hi =>
        h.commute_jucysMurphy (Nat.zero_le i) (by omega) (by omega)).pow_right 2
    rw [List.replicate_succ', blockTwist_append_false, ih (by omega), List.length_replicate,
      hJ.eq, ← h.halfTwist_succ_sq hn]

/-- The block twists of `1·0ᵏ` and of `0ᵏ⁺¹` are equal. -/
theorem blockTwist_true_cons_replicate (h : ArtinFamily s m) {k : ℕ} (hk : k ≤ m) :
    blockTwist s (true :: List.replicate k false) =
      blockTwist s (List.replicate (k + 1) false) := by
  have h0 : List.count true (List.replicate k false) = 0 :=
    List.count_eq_zero.mpr fun h => by simp at h
  rw [h.blockTwist_true_cons (by simpa using hk), h0, List.replicate_succ]
  simp

end ArtinFamily

end Group

end Garside

/-! ### Block twists in the braid groups -/

namespace Braid

open BraidGroup Garside

/-- The block twist of a sequence `v` of zeros and ones as a braid on `N` strands. -/
def blockTwist (N : ℕ) (v : List Bool) : BraidGroup N :=
  Garside.blockTwist (σNat N) v

/-- In the braid group on `n` strands the block twist of `n` zeros is the full twist, the square
of the Garside element. -/
theorem blockTwist_replicate_false (n : ℕ) :
    blockTwist n (List.replicate n false) = garside n ^ 2 := by
  cases n with
  | zero => simp [blockTwist, garside_eq_halfTwist, halfTwist]
  | succ n =>
    rw [blockTwist, (artinFamily_σNat (n + 1)).blockTwist_replicate_false (by omega),
      garside_eq_halfTwist, Nat.add_sub_cancel]

/-- In the braid group on `n + 1` strands the block twist of `1·0ⁿ` is the full twist. -/
theorem blockTwist_true_cons_replicate (n : ℕ) :
    blockTwist (n + 1) (true :: List.replicate n false) = garside (n + 1) ^ 2 := by
  rw [blockTwist, (artinFamily_σNat (n + 1)).blockTwist_true_cons_replicate (by omega),
    ← blockTwist, blockTwist_replicate_false]

end Braid
