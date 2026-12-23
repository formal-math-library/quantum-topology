/-
The tuples of permutations of three points fixed by the words with trivial Jones polynomial.
-/
import Canon.Lemmas.Braid.ArtinPermThree
import Canon.Lemmas.Braid.TrivialJonesPeriod
import Mathlib.Algebra.Group.ConjFinite

/-!
# Homomorphisms to the symmetric group on three points for the words with trivial Jones polynomial

The homomorphisms from the group of the closure of a braid word on eight strands to the
symmetric group on three points are the tuples `f : Fin 8 → Equiv.Perm (Fin 3)` fixed by the
Artin action of the word.  For the words `Braid.TrivialJones.blockWord (12 * m)` there are
fifty-four of them.  Counted by the value `y` of the last entry, there are twelve with `y = 1`,
three for each of the two rotations and twelve for each of the three transpositions; the first
and the last entry of a fixed tuple are conjugate.  As fifty-four is
not a multiple of four, the closures are not split links.

The fixed tuples of `blockWord 0` are found by the computation of `Braid.PermThree.fixedMask`,
and `blockWord (12 * m)` acts on tuples of permutations of three points as `blockWord 0`
(`Braid.TrivialJones.artinTuple_blockWord_twelve_mul`).

## Main results

* `Braid.TrivialJones.artinTuple_blockWord_eq_self_iff`: the fixed tuples.
* `Braid.TrivialJones.card_fixed_blockWord_last`: their numbers by the last entry.
* `Braid.TrivialJones.isConj_of_artinTuple_blockWord_eq_self`: the first and the last entry of a
  fixed tuple are conjugate.
-/

namespace Braid

namespace TrivialJones

open PermThree

/-- The rows of codes (`Braid.PermThree.code`) of the fifty-four tuples of permutations of three
points that the word `blockWord 0` fixes. -/
def blockSols : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 0], [0, 2, 2, 2, 2, 2, 2, 0],
    [0, 3, 3, 3, 3, 3, 3, 0], [0, 3, 4, 4, 5, 5, 3, 0], [0, 3, 5, 5, 4, 4, 3, 0],
    [0, 4, 3, 3, 5, 5, 4, 0], [0, 4, 4, 4, 4, 4, 4, 0], [0, 4, 5, 5, 3, 3, 4, 0],
    [0, 5, 3, 3, 4, 4, 5, 0], [0, 5, 4, 4, 3, 3, 5, 0], [0, 5, 5, 5, 5, 5, 5, 0],
    [1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 2, 2, 2, 2, 2, 2, 1],
    [2, 0, 0, 0, 0, 0, 0, 2], [2, 1, 1, 1, 1, 1, 1, 2], [2, 2, 2, 2, 2, 2, 2, 2],
    [3, 0, 0, 0, 0, 0, 0, 3], [3, 0, 0, 0, 0, 0, 0, 4], [3, 0, 0, 0, 0, 0, 0, 5],
    [3, 1, 1, 1, 1, 2, 2, 3], [3, 1, 1, 1, 1, 2, 2, 4], [3, 1, 1, 1, 1, 2, 2, 5],
    [3, 2, 2, 2, 2, 1, 1, 3], [3, 2, 2, 2, 2, 1, 1, 4], [3, 2, 2, 2, 2, 1, 1, 5],
    [3, 3, 3, 3, 3, 3, 3, 3], [3, 4, 4, 4, 4, 5, 5, 3], [3, 5, 5, 5, 5, 4, 4, 3],
    [4, 0, 0, 0, 0, 0, 0, 3], [4, 0, 0, 0, 0, 0, 0, 4], [4, 0, 0, 0, 0, 0, 0, 5],
    [4, 1, 1, 1, 1, 2, 2, 3], [4, 1, 1, 1, 1, 2, 2, 4], [4, 1, 1, 1, 1, 2, 2, 5],
    [4, 2, 2, 2, 2, 1, 1, 3], [4, 2, 2, 2, 2, 1, 1, 4], [4, 2, 2, 2, 2, 1, 1, 5],
    [4, 3, 3, 3, 3, 5, 5, 4], [4, 4, 4, 4, 4, 4, 4, 4], [4, 5, 5, 5, 5, 3, 3, 4],
    [5, 0, 0, 0, 0, 0, 0, 3], [5, 0, 0, 0, 0, 0, 0, 4], [5, 0, 0, 0, 0, 0, 0, 5],
    [5, 1, 1, 1, 1, 2, 2, 3], [5, 1, 1, 1, 1, 2, 2, 4], [5, 1, 1, 1, 1, 2, 2, 5],
    [5, 2, 2, 2, 2, 1, 1, 3], [5, 2, 2, 2, 2, 1, 1, 4], [5, 2, 2, 2, 2, 1, 1, 5],
    [5, 3, 3, 3, 3, 4, 4, 5], [5, 4, 4, 4, 4, 3, 3, 5], [5, 5, 5, 5, 5, 5, 5, 5]]

set_option maxRecDepth 100000 in
/-- The binary digits of `fixedMask` for `blockWord 0` are at the indices of the rows of
`blockSols`: one computation with numbers of `6 ^ 8` binary digits. -/
theorem fixedMask_blockWord_zero :
    fixedMask 8 ((blockWord 0).map fun x => (x.1.val, x.2)) = maskOf (blockSols.map index) := by
  decide +kernel

/-- Every row of `blockSols` has eight entries, each a code of a permutation of three points
(a number below six). -/
theorem blockSols_valid : ∀ l ∈ blockSols, l.length = 8 ∧ ∀ c ∈ l, c < 6 := by decide

/-- The rows of `blockSols` are pairwise distinct. -/
theorem blockSols_nodup : blockSols.Nodup := by decide

/-- The tuples of permutations of three points fixed by `blockWord (12 * m)` are the tuples
whose row of codes is in `blockSols`. -/
theorem artinTuple_blockWord_eq_self_iff (m : ℕ) (f : Fin 8 → Equiv.Perm (Fin 3)) :
    artinTuple (blockWord (12 * m)) f = f ↔ codeRow f ∈ blockSols := by
  rw [artinTuple_blockWord_twelve_mul]
  exact artinTuple_eq_self_iff_mem (blockWord 0) blockSols blockSols_valid
    fixedMask_blockWord_zero f

/-- The number of rows of `blockSols` whose last entry is the code of `y`: twelve for `y = 1`,
three for each rotation and twelve for each transposition. -/
theorem length_filter_blockSols_last : ∀ y : Equiv.Perm (Fin 3),
    (blockSols.filter fun l => l.getD 7 0 = code y).length =
      if y = 1 then 12 else if Equiv.Perm.sign y = 1 then 3 else 12 := by
  decide

/-- The tuples of permutations of three points fixed by `blockWord (12 * m)` whose last entry
is `y`: twelve for `y = 1`, three for each rotation and twelve for each transposition. -/
theorem card_fixed_blockWord_last (m : ℕ) (y : Equiv.Perm (Fin 3)) :
    Nat.card {f : Fin 8 → Equiv.Perm (Fin 3) //
        artinTuple (blockWord (12 * m)) f = f ∧ f 7 = y} =
      if y = 1 then 12 else if Equiv.Perm.sign y = 1 then 3 else 12 := by
  simp only [artinTuple_blockWord_twelve_mul]
  rw [← length_filter_blockSols_last y]
  exact card_fixed_apply_eq (blockWord 0) blockSols blockSols_valid blockSols_nodup
    fixedMask_blockWord_zero 7 y

/-- Two permutations of three points are conjugate when they have the same code or both codes
are at least three (the codes of the three transpositions). -/
theorem isConj_of_code : ∀ a b : Equiv.Perm (Fin 3),
    code a = code b ∨ 3 ≤ code a ∧ 3 ≤ code b → IsConj a b := by
  decide

/-- In every row of `blockSols` the first and the last entry are equal, or both are at least
three (codes of transpositions). -/
theorem blockSols_first_last : ∀ l ∈ blockSols,
    l.getD 0 0 = l.getD 7 0 ∨ 3 ≤ l.getD 0 0 ∧ 3 ≤ l.getD 7 0 := by
  decide

/-- The first and the last entry of a tuple of permutations of three points fixed by
`blockWord (12 * m)` are conjugate. -/
theorem isConj_of_artinTuple_blockWord_eq_self (m : ℕ) (f : Fin 8 → Equiv.Perm (Fin 3))
    (hf : artinTuple (blockWord (12 * m)) f = f) : IsConj (f 0) (f 7) := by
  have h := blockSols_first_last _ ((artinTuple_blockWord_eq_self_iff m f).1 hf)
  have h0 : (codeRow f).getD 0 0 = code (f 0) := getD_codeRow f 0
  have h7 : (codeRow f).getD 7 0 = code (f 7) := getD_codeRow f 7
  rw [h0, h7] at h
  exact isConj_of_code _ _ h

end TrivialJones

end Braid
