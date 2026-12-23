import Canon.Lemmas.Braid.BlockSumFox
import Canon.Lemmas.Braid.TrivialJonesChain

/-!
# Fox colourings of the chains of blocks

The number of vectors over `ℤ/N` fixed by the Burau matrix at `t = -1` is multiplicative on block
sums up to a factor `N` (`Braid.numFixed_blockSum`).  For the chain
`Braid.TrivialJones.chainWord w j`, the block sum of a first word `w` and `j` copies of
`blockWord 0`, this gives the number of fixed vectors of the chain from those of `w` and of
`blockWord 0`; in particular two chains of the same length have different numbers as soon as
their first blocks have.

## Main results

* `Burau.numFixed_pos`: for `N ≠ 0` some vector over `ℤ/N` is fixed, the number is positive.
* `Braid.TrivialJones.numFixed_chainWord`:
  `numFixed N (chainWord w j) * N ^ j = numFixed N w * numFixed N (blockWord 0) ^ j`.
* `Braid.TrivialJones.numFixed_chainWord_ne`: chains whose first blocks have different numbers of
  fixed vectors have different numbers of fixed vectors.
-/

namespace Burau

open Matrix

/-- For `N ≠ 0` the number of vectors over `ℤ/N` fixed by the Burau matrix at `t = -1` of a
braid is positive: the vectors are finitely many and the zero vector is fixed. -/
theorem numFixed_pos (N : ℕ) [NeZero N] {n : ℕ} (β : Braid.BraidGroup n) : 0 < numFixed N β := by
  have : Nonempty {v : Fin n → ZMod N // (rep (-1 : (ZMod N)ˣ) 1 n β).val *ᵥ v = v} :=
    ⟨⟨0, mulVec_zero _⟩⟩
  exact Nat.card_pos

end Burau

namespace Braid

namespace TrivialJones

/-- **Fox colourings of a chain.**  The number of vectors over `ℤ/N` fixed by the Burau matrix
at `t = -1` of the chain of the first block `w` and `j` copies of `blockWord 0`, times `N ^ j`,
is the number for `w` times the `j`-th power of the number for `blockWord 0`. -/
theorem numFixed_chainWord (N : ℕ) (w : List (Fin (8 - 1) × Bool)) (j : ℕ) :
    Burau.numFixed N (BraidGroup.mk (7 * j + 7 + 1) (FreeGroup.mk (chainWord w j))) * N ^ j =
      Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk w)) *
        Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord 0))) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]; rfl
  | succ j ih =>
    have h : Burau.numFixed N (BraidGroup.mk (7 * (j + 1) + 7 + 1)
          (FreeGroup.mk (chainWord w (j + 1)))) * N =
        Burau.numFixed N (BraidGroup.mk (7 * j + 7 + 1) (FreeGroup.mk (chainWord w j))) *
          Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord 0))) :=
      numFixed_blockSum (m := 7 * j + 7) (n := 7) N (chainWord w j) (blockWord 0)
    calc Burau.numFixed N (BraidGroup.mk (7 * (j + 1) + 7 + 1)
            (FreeGroup.mk (chainWord w (j + 1)))) * N ^ (j + 1)
        = Burau.numFixed N (BraidGroup.mk (7 * (j + 1) + 7 + 1)
            (FreeGroup.mk (chainWord w (j + 1)))) * N * N ^ j := by rw [pow_succ']; ring
      _ = Burau.numFixed N (BraidGroup.mk (7 * j + 7 + 1) (FreeGroup.mk (chainWord w j))) * N ^ j *
            Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord 0))) := by rw [h]; ring
      _ = Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk w)) *
            Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord 0))) ^ (j + 1) := by
          rw [ih, pow_succ]; ring

/-- Two chains of the same length whose first blocks have different numbers of fixed vectors
over `ℤ/N`, `N ≠ 0`, have different numbers of fixed vectors. -/
theorem numFixed_chainWord_ne (N : ℕ) [NeZero N] {w w' : List (Fin (8 - 1) × Bool)}
    (h : Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk w)) ≠
      Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk w'))) (j : ℕ) :
    Burau.numFixed N (BraidGroup.mk (7 * j + 7 + 1) (FreeGroup.mk (chainWord w j))) ≠
      Burau.numFixed N (BraidGroup.mk (7 * j + 7 + 1) (FreeGroup.mk (chainWord w' j))) := by
  intro hc
  have h1 := numFixed_chainWord N w j
  have h2 := numFixed_chainWord N w' j
  rw [hc, h2] at h1
  have hpos : 0 < Burau.numFixed N (BraidGroup.mk 8 (FreeGroup.mk (blockWord 0))) ^ j :=
    pow_pos (Burau.numFixed_pos N _) j
  exact h (Nat.eq_of_mul_eq_mul_right hpos h1).symm

end TrivialJones

end Braid
