import Canon.Lemmas.Garside.WeakMeet
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Basic

/-!
# Thurston's algorithm for the word problem of the braid groups, on tables

This file writes the algorithm that decides whether a word in the Artin generators of the braid
group on `n` strands and their inverses is trivial as functions on lists of integers, the form
in which a machine carries it out. It is the common ground of two proofs: that the functions
decide the word problem, and that a program computes them within a time bound.

A simple braid, the lift of a permutation `v` of `0, …, n - 1`, is stored as the table
`[v 0, …, v (n - 1)]`. A word is a list of non-zero integers: `i + 1` stands for the generator
`σ i` and `-(i + 1)` for its inverse. The word is read from the right. After a suffix has been
read, the state is a number `m` and a list of tables of simple braids `A₁, …, A_k`, one for each
letter read, such that the suffix represents `Δ ^ (-m) * A₁ * ⋯ * A_k`, and such that each
`A_i` is the greatest simple left divisor of `A_i * ⋯ * A_k`. A letter `σ j` is moved across
`Δ ^ (-m)`, where it becomes `σ j` or `σ (n - 2 - j)`, and its table, or the table of
`Δ * (σ j)⁻¹` for an inverse letter, which adds one to `m`, is pushed through the list from the
left: for a simple `C` and the next factor `A`, the largest simple `t` with `C * t` simple and
`t` a left divisor of `A` is found by the sort of `Canon.Lemmas.Garside.WeakMeet`, and `C * t`
takes the place of `A` while `t⁻¹ * A` is pushed further. The word is trivial exactly when, at
the end, the first `m` tables are those of `Δ` and the others those of `1`.

## Main definitions

* `Braid.WordAlgorithm.invTable`: the table of the inverse permutation.
* `Braid.WordAlgorithm.pairStep`, `Braid.WordAlgorithm.cascade`: one step and the whole passage
  of a simple braid through the list of factors.
* `Braid.WordAlgorithm.letterTable`, `Braid.WordAlgorithm.step`, `Braid.WordAlgorithm.run`: the
  table of a letter, the effect of a letter on the state, and the state after a word.
* `Braid.WordAlgorithm.accepts`: the answer of the algorithm.
-/

namespace Braid.WordAlgorithm

open Garside.WeakMeet

/-- The table of the inverse of the permutation with the table `l`: its entry `v` is the place
of `v` in `l`. -/
def invTable (l : List ℤ) : List ℤ :=
  (List.range l.length).map fun v : ℕ => ((l.idxOf (v : ℤ) : ℕ) : ℤ)

/-- One step of the passage of a simple braid with the table `x` through a factor with the
table `b`: the pairs of the entries of `x` and of the inverse table of `b` are sorted; the first
components are the table of the new factor, and the second components the inverse table of the
simple braid that is pushed further. -/
def pairStep (x b : List ℤ) : List ℤ × List ℤ :=
  ((sort Prod.fst Prod.snd (x.zip (invTable b))).map Prod.fst,
    invTable ((sort Prod.fst Prod.snd (x.zip (invTable b))).map Prod.snd))

/-- The passage of a simple braid with the table `x` through the list of factors, from the
left: what is left of it at the end becomes the last factor. -/
def cascade : List ℤ → List (List ℤ) → List (List ℤ)
  | x, [] => [x]
  | x, b :: fs => (pairStep x b).1 :: cascade (pairStep x b).2 fs

/-- The table of the generator `σ j`, which exchanges `j` and `j + 1`, for `neg = false`, and
the table of `Δ * (σ j)⁻¹`, the exchange followed by the reversal `p ↦ n - 1 - p`, for
`neg = true`. -/
def letterTable (n : ℕ) (j : ℤ) (neg : Bool) : List ℤ :=
  (List.range n).map fun p : ℕ =>
    cond neg ((n : ℤ) - 1 - if (p : ℤ) = j then j + 1 else if (p : ℤ) = j + 1 then j else p)
      (if (p : ℤ) = j then j + 1 else if (p : ℤ) = j + 1 then j else p)

/-- The effect of the letter `c` on a state `(m, factors)`: the index `|c| - 1` of the letter
is replaced by `n - 2 - (|c| - 1)` when `m` is odd, and the table of the letter is pushed
through the factors; an inverse letter adds one to `m`. -/
def step (n : ℕ) (c : ℤ) (st : ℕ × List (List ℤ)) : ℕ × List (List ℤ) :=
  if 0 < c then
    (st.1, cascade (letterTable n (if st.1 % 2 = 0 then |c| - 1 else n - 2 - (|c| - 1)) false)
      st.2)
  else
    (st.1 + 1, cascade (letterTable n (if st.1 % 2 = 0 then |c| - 1 else n - 2 - (|c| - 1)) true)
      st.2)

/-- The state after the word `w` has been read from the right. -/
def run (n : ℕ) (w : List ℤ) : ℕ × List (List ℤ) :=
  w.foldr (step n) (0, [])

/-- The answer of the algorithm: the first `m` factors are the table of `Δ`, and the others
the table of `1`. -/
def accepts (n : ℕ) (w : List ℤ) : Bool :=
  (((run n w).2.take (run n w).1).all fun t =>
      decide (t = (List.range n).map fun p : ℕ => (n : ℤ) - 1 - p)) &&
    (((run n w).2.drop (run n w).1).all fun t =>
      decide (t = (List.range n).map fun p : ℕ => (p : ℤ)))

end Braid.WordAlgorithm
