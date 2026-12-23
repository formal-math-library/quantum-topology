import Canon.ColoredJones.Braid
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

/-!
# The coloured Jones function of a braid word with coloured strands

Garoufalidis and Lê define the `sl₂` coloured Jones function of a framed oriented link through
a braid whose closure is the link.  The strands of the braid carry colours `n i`, a strand of
colour `n` stands for the `n`-dimensional module `V(n)` with basis `e_0, …, e_{n-1}`, a crossing
acts by the braiding operator `B₊(n₁, n₂)` or its inverse `B₋(n₁, n₂)`, and the invariant is the
quantum trace of the resulting operator.

This file gives the entries of the braiding operators for two arbitrary colours, the operator
and the quantum trace of a word whose strands carry arbitrary colours, which is what the coloured
Jones function of a link with several components needs.  The module `Canon.ColoredJones.Braid`
treats the words all of whose strands carry one colour; its operators `ColoredJones.bPlus` and
`ColoredJones.bMinus` have the same entries (`ColoredJones.crossingPlus_eq_bPlus` and
`ColoredJones.crossingMinus_eq_bMinus` among the tests).  The ring of values is `ℤ[T;T⁻¹]`, with
`T` standing for `v^{1/2} = q^{1/4}`.

## Main definitions

* `ColoredJones.tau w n a b`: the entries of the operator `τ(w)` of a braid word `w` whose
  positions carry the colours `n`.  Its crossings act by `ColoredJones.crossingPlus` and
  `ColoredJones.crossingMinus`, the entries of `B₊(n₁, n₂)` and `B₋(n₁, n₂)`.
* `ColoredJones.vermaTau w n a b`: the entries of the action of the word on the tensor product of
  the Verma modules of the colours, with all natural numbers as labels.
* `ColoredJones.quantumTraceB w n`: the quantum trace `tr_q`, the sum of the diagonal entries of
  `τ(w) K⁻¹`.  Where a label tuple of the source labels no basis vector of the target, which
  happens only when the colours do not come back to their places, the entry is that of the
  action on Verma modules.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The left one of the two neighbouring strands crossed by the letter `i` of a braid word on
`m` strands: the strand in position `i`. -/
def leftStrand {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩

/-- The right one of the two neighbouring strands crossed by the letter `i` of a braid word on
`m` strands: the strand in position `i + 1`. -/
def rightStrand {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The colours of the positions at the end of a braid word, when the positions carry the
colours `n` at the start: every letter exchanges the colours of the two strands it crosses.
The letters of a word act from right to left, as in `tau`. -/
def colourAfter {α : Type*} {m : ℕ} : List (Fin (m - 1) × Bool) → (Fin m → α) → Fin m → α
  | [], n => n
  | g :: w, n => colourAfter w n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)

/-- The labels of the basis vectors `e_{a 0} ⊗ ⋯ ⊗ e_{a (m-1)}` of `V(n 0) ⊗ ⋯ ⊗ V(n (m-1))`:
the tuples `a` with `a i < n i` for all `i`. -/
def states {m : ℕ} : (Fin m → ℕ) → Finset (Fin m → ℕ) :=
  fun n => Fintype.piFinset fun i => Finset.range (n i)

/-- The product `{n}_k = {n} {n - 1} ⋯ {n - k + 1}` of `k` factors, where `{j} = v^j - v^{-j}`
for an integer `j` and `v^j` is `T^(2j)`. -/
noncomputable def braceProduct (n : ℤ) (k : ℕ) : LaurentPolynomial ℤ :=
  ∏ i ∈ Finset.range k, (T (2 * (n - i)) - T (-(2 * (n - i))))

/-- The coefficient `f₊(n₁, n₂; a, b, k)` of the braiding operator of two strands of colours
`n₁` and `n₂`, for `k ≥ 0`:
`(-1)^k v^{-((n₁ - 1 - 2a)(n₂ - 1 - 2b) + k(k - 1))/2} [b + k choose k] {n₁ - 1 + k - a}_k`,
with `{n}_k = {n} {n - 1} ⋯ {n - k + 1}` and `{n} = vⁿ - v⁻ⁿ`. -/
noncomputable def coeffPlus (n₁ n₂ a b k : ℕ) : LaurentPolynomial ℤ :=
  (-1) ^ k * T (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1))) *
    QuantumGroup.qBinomial v (b + k) k * braceProduct ((n₁ : ℤ) - 1 + k - a) k

/-- The coefficient `f₋(n₁, n₂; a, b, k)` of the inverse braiding operator of two strands of
colours `n₁` and `n₂`, for `k ≥ 0`:
`v^{((n₁ - 1 - 2a - 2k)(n₂ - 1 - 2b + 2k) + k(k - 1))/2} [a + k choose k] {n₂ - 1 + k - b}_k`. -/
noncomputable def coeffMinus (n₁ n₂ a b k : ℕ) : LaurentPolynomial ℤ :=
  T ((((n₁ : ℤ) - 1 - 2 * a - 2 * k) * ((n₂ : ℤ) - 1 - 2 * b + 2 * k)) + k * ((k : ℤ) - 1)) *
    QuantumGroup.qBinomial v (a + k) k * braceProduct ((n₂ : ℤ) - 1 + k - b) k

/-- The entry of the braiding operator `B₊(n₁, n₂)` from `V(n₁) ⊗ V(n₂)` to `V(n₂) ⊗ V(n₁)`: the
coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`, which is `f₊(n₁, n₂; a, b, c - b)` when
`c - b = a - d ≥ 0` and zero otherwise. -/
noncomputable def crossingPlus (n₁ n₂ a b c d : ℕ) : LaurentPolynomial ℤ :=
  if b ≤ c ∧ c + d = a + b then coeffPlus n₁ n₂ a b (c - b) else 0

/-- The entry of the inverse braiding operator `B₋(n₁, n₂)` from `V(n₁) ⊗ V(n₂)` to
`V(n₂) ⊗ V(n₁)`: the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`, which is
`f₋(n₁, n₂; a, b, b - c)` when `b - c = d - a ≥ 0` and zero otherwise. -/
noncomputable def crossingMinus (n₁ n₂ a b c d : ℕ) : LaurentPolynomial ℤ :=
  if c ≤ b ∧ c + d = a + b then coeffMinus n₁ n₂ a b (b - c) else 0

/-- The entry, from the label tuple `a` to the label tuple `b`, of the operator of one letter
of a braid word on strands of colours `n`: the letter `(i, true)` acts by `B₊` and the letter
`(i, false)` by `B₋` on the strands in positions `i` and `i + 1`, and by the identity on the
other strands. -/
noncomputable def letterEntry {m : ℕ} (g : Fin (m - 1) × Bool) :
    (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ :=
  fun n a b =>
    if ∀ j : Fin m, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j then
      (if g.2 then crossingPlus else crossingMinus) (n (leftStrand g.1)) (n (rightStrand g.1))
        (a (leftStrand g.1)) (a (rightStrand g.1)) (b (leftStrand g.1)) (b (rightStrand g.1))
    else 0

/-- The entry `τ(w)^b_a` of the operator `τ(w)` of a braid word `w` on `m` strands whose
positions carry the colours `n` at the start: the coefficient of `e_b` in the image of `e_a`,
for label tuples `a` with `a i < n i` and `b` below the colours at the end of the word.  A
letter `(i, true)` is the generator `σ_i` crossing the strands in positions `i` and `i + 1`
and acts by `id ⊗ B₊ ⊗ id`; a letter `(i, false)` is its inverse and acts by `id ⊗ B₋ ⊗ id`,
where `B₊(n₁, n₂)` and `B₋(n₁, n₂)` map `V(n₁) ⊗ V(n₂)` to `V(n₂) ⊗ V(n₁)`.  The operator of a
product of words is the composite of the operators, so the last letter of the word acts first.

See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.10
Convention: `T` is `v^{1/2}`; a braid is a word in `(i, true)` for `σ_i` and `(i, false)` for `σ_i⁻¹`, `i` from 0; `tau w n a b` is the coefficient of `e_b` in `τ(w) e_a`, so the first letter acts last; `B₋` is built from `f₋`; for labels outside `states`, outside the source's range, the same sums are kept. -/
noncomputable def tau {m : ℕ} :
    List (Fin (m - 1) × Bool) → (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ
  | [], _, a, b => if a = b then 1 else 0
  | g :: w, n, a, b =>
    ∑ c ∈ states (colourAfter w n), tau w n a c * letterEntry g (colourAfter w n) c b

/-- The entry, from the label tuple `a` to the label tuple `b`, of the action of a braid word
`w` on `m` strands on the tensor product `M(n 0) ⊗ ⋯ ⊗ M(n (m-1))` of Verma modules: the
coefficient of `e_b` in the image of `e_a`, for tuples `a` and `b` of arbitrary natural numbers.
The letters act as in `tau`, by the entries `letterEntry` of the
braiding operators `B₊` and `B₋` read for all labels, the last letter of the word first.  The
sum over the label tuples `c` between two letters runs over all tuples of natural numbers;
only finitely many of them give a nonzero term, since a letter preserves the sum of the
labels. -/
noncomputable def vermaTau {m : ℕ} :
    List (Fin (m - 1) × Bool) → (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ
  | [], _, a, b => if a = b then 1 else 0
  | g :: w, n, a, b =>
    ∑ᶠ c : Fin m → ℕ, vermaTau w n a c * letterEntry g (colourAfter w n) c b

/-- The quantum trace `tr_q(w)(n)` of a braid word `w` whose positions carry the colours `n`:
the sum, over the label tuples `a` with `a i < n i`, of the diagonal entries of `τ(w) K⁻¹`,
where `K` multiplies `e_a` by `v ^ (∑ i, (n i - 1 - 2 a i))` and `v = T²`.  The operator `τ(w)`
(`ColoredJones.tau`) ends in the tensor product of the modules in the order of the colours at
the end of the word.  If `a i` is below that colour in every position `i`, the entry at `a` is
the coefficient of `e_a` in `τ(w) e_a`.  Otherwise `a` labels no basis vector of the target, and
the entry is read from the action of the word on the Verma modules `M(n i)`, in which the labels
between two letters run over all natural numbers (`ColoredJones.vermaTau`).  When the colours
come back to their places, as for colours that are constant along the components of the closed
braid, the second case does not occur, and the value is the trace of `τ(w) K⁻¹`: the coloured
Jones function of the closure at these colours.  The unknot with colour `n` gets `[n]`.

See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.11
Convention: `T` stands for `v^{1/2}`, so that `K⁻¹` multiplies `e_a` by `T^(-2 ∑ i, (n i - 1 - 2 a i))`; the braid is given by a word as in `tau`; a strand of colour 0 carries the zero module and makes the value 0; on no strand the value is 1. -/
noncomputable def quantumTraceB {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    LaurentPolynomial ℤ :=
  ∑ a ∈ states n, (if a ∈ states (colourAfter w n) then tau w n a a else vermaTau w n a a) *
    T (-(2 * ∑ i, ((n i : ℤ) - 1 - 2 * (a i : ℤ))))

end ColoredJones
