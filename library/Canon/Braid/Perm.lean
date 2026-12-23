import Canon.Lemmas.Braid.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# The permutation of a braid

The homomorphism from the braid group on `n` strands to the symmetric group on `n` points that
sends each Artin generator to the transposition of two neighbouring points.

## Main definitions

* `Braid.BraidGroup.toPerm n`: the homomorphism `B_n →* Equiv.Perm (Fin n)`.
-/

namespace Braid

namespace BraidGroup

/-- The transposition of the neighbouring points `i` and `i + 1` among `n` points, for
`i = 0, …, n - 2`. -/
def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Transpositions of two disjoint pairs of neighbours commute. -/
theorem adjSwap_comm (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    adjSwap n i * adjSwap n j = adjSwap n j * adjSwap n i := by
  have key : ∀ a b c d : Fin n, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
    intro a b c d hac had hbc hbd
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  apply key <;> · rw [Ne, Fin.ext_iff]; simp only; omega

/-- Transpositions of two overlapping pairs of neighbours satisfy the braid relation. -/
theorem adjSwap_braid (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    adjSwap n i * adjSwap n j * adjSwap n i = adjSwap n j * adjSwap n i * adjSwap n j := by
  have key : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
        Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
    intro a b c hab hac hbc
    rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm a b, Equiv.swap_comm b c,
      Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm, Equiv.swap_comm]
  have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  unfold adjSwap
  rw [hj]
  apply key <;> · rw [Ne, Fin.ext_iff]; simp only; omega

/-- The permutation of a braid: the homomorphism from the braid group on `n` strands to the
symmetric group on `n` points that sends the generator `σ i` to the transposition of the points
`i` and `i + 1`.

See more: birman-brendle-braids-survey p.45
Convention: points are numbered from 0, so `σ i` (the sources' σ_{i+1}) goes to the transposition of `i` and `i + 1`; permutations multiply by composition, as in Mathlib, so in a braid drawn downwards from its first letter `toPerm n β` sends the bottom end of each strand to its top end. -/
def toPerm (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  lift (adjSwap n) (adjSwap_comm n) (adjSwap_braid n)

end BraidGroup

end Braid
