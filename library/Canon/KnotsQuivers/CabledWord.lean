/-
The cable of a braid word by parallel strands.
-/
import Canon.Braid.Basic
import Canon.Braid.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Cables of braid words

* `KnotsQuivers.cableWord r w`: the word on `n * r` strands obtained from the word `w` on `n`
  strands by replacing each strand by `r` parallel ones.
* `KnotsQuivers.labelledCableWord l w`: the same for strands with labels of their own, the strand
  that starts at `k` being replaced by `l k` parallel ones.
-/

namespace KnotsQuivers

/-- The word, on `n * r` strands, in which the blocks `i` and `i + 1` of `r` consecutive strands
cross positively, each strand of one crossing each strand of the other once: the word of
`Braid.blockCrossing r r` moved up by `i * r` strands. -/
def cableLetter (r n : ℕ) (i : Fin (n - 1)) : List (Fin (n * r - 1) × Bool) :=
  (List.finRange r).flatMap fun a => (List.finRange r).reverse.map fun b =>
    (⟨i.val * r + a.val + b.val, by
      have h : (i.val + 2) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul, Nat.two_mul] at h
      omega⟩, true)

/-- The `r`-cable of a braid word on `n` strands all labelled `r`: every strand is replaced by
`r` parallel strands, next to each other and in the blackboard framing, and every crossing by the
crossing of two blocks of `r` strands with the same sign. All strands have one label whenever the
word closes to a knot, as labels are constant along the components of the closure; for the labels
of a link with several components see `KnotsQuivers.labelledCableWord`, of which this is the case
of constant labels.

See more: hogancamp-mellit-torus-link-homology p.18
Convention: the source labels each component and this is its case of equal labels, the only one for a knot (any: `labelledCableWord`); strand `i` becomes the strands `i r, …, i r + r - 1`, counted from `0`; an inverse letter gives the inverse word of the cable of the letter; `r = 0` gives the empty word. -/
def cableWord (r : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool)) : List (Fin (n * r - 1) × Bool) :=
  w.flatMap fun x =>
    if x.2 then cableLetter r n x.1
    else (cableLetter r n x.1).reverse.map fun y => (y.1, false)

/-- The word, on `∑ l` strands, in which the neighbouring blocks `i` and `i + 1`, of `l i` and
`l (i + 1)` consecutive strands, cross positively, each strand of one crossing each strand of the
other once: the strands of the right block pass one after another to the left. -/
def labelledLetter {n : ℕ} (l : Fin n → ℕ) (i : Fin (n - 1)) :
    List (Fin ((∑ k, l k) - 1) × Bool) :=
  (List.finRange (l ⟨i.val + 1, by omega⟩)).flatMap fun a =>
    (List.finRange (l ⟨i.val, by omega⟩)).reverse.map fun b =>
      (⟨(∑ k ∈ Finset.Iio (⟨i.val, by omega⟩ : Fin n), l k) + a.val + b.val, by
        have h : ∑ k ∈ insert (⟨i.val + 1, by omega⟩ : Fin n) (insert ⟨i.val, by omega⟩
            (Finset.Iio ⟨i.val, by omega⟩)), l k ≤ ∑ k, l k :=
          Finset.sum_le_univ_sum_of_nonneg fun k => Nat.zero_le (l k)
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h
        have := a.isLt
        have := b.isLt
        omega⟩, true)

/-- The cable of a braid word whose strands carry labels: the strand that starts at the point `k`
is replaced by `l k` parallel strands, next to each other and in the blackboard framing, and keeps
its label along the word, so that every letter becomes the crossing, of the same sign, of two
blocks with the labels of the two strands that meet in it. When the word is a braid representative
of a coloured link the labels are those inherited from the components, which are the functions
constant along the permutation of the word; then the cable again closes up.

See more: hogancamp-mellit-torus-link-homology p.18
Convention: labels sit at the points where the first letter starts and move with the strands; blocks are ordered as the points, counted from `0`; an inverse letter gives the inverse word of the positive crossing of the same blocks; labels `0` delete strands; boxes at marked points are not part of it. -/
def labelledCableWord {n : ℕ} : (l : Fin n → ℕ) → List (Fin (n - 1) × Bool) →
    List (Fin ((∑ k, l k) - 1) × Bool)
  | _, [] => []
  | l, x :: w =>
    (if x.2 then labelledLetter l x.1
    else ((labelledLetter (l ∘ Braid.BraidGroup.adjSwap n x.1) x.1).reverse.map fun y =>
      (Fin.cast (congrArg (· - 1) (Equiv.sum_comp (Braid.BraidGroup.adjSwap n x.1) l)) y.1,
        false))) ++
      (labelledCableWord (l ∘ Braid.BraidGroup.adjSwap n x.1) w).map fun y =>
        (Fin.cast (congrArg (· - 1) (Equiv.sum_comp (Braid.BraidGroup.adjSwap n x.1) l)) y.1, y.2)

end KnotsQuivers
