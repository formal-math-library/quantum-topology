/-
A square root `k` of the function `S` on the labels of a modular functor, extended to the finite
sequences of labels.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The square root `k` of `S`

A modular functor with the label set `L` determines a function `S` from `L` to the nonzero complex
numbers, which is extended to the finite sequences of labels by the product rule.  A square root
`k(a)` of `S(a)` is fixed for every label `a`, and `k` is extended to the finite sequences of
labels by the same rule, so that `k(x) ^ 2 = S(x)` for every sequence `x`.  The pairing of the
spaces of a surface with the labels `l` and of its reverse is rescaled by `k(l)`.

## Main definitions

* `LabelSquareRoot S`: a choice of the function `k` on the finite sequences of labels, for the
  function `S` on the labels.
-/

/-- A square root `k` of a function `S` from a label set `L` to the nonzero complex numbers,
extended to the finite sequences of labels: a complex number `k(a)` with `k(a) k(a) = S(a)` is
fixed for every label `a`, and the value of `k` on a sequence `a_1 … a_n` is the product
`k(a_1) ⋯ k(a_n)`.  Each `k(a)` is one of the two square roots of `S(a)`, chosen for each label
separately.

See more: standard textbooks
Convention: the label set is any type and `S` any function to the nonzero complex numbers, where the source takes the function determined by a modular functor; a finite sequence of labels is a list, a label `a` being the sequence `[a]`, and the empty sequence has the value `1`. -/
structure LabelSquareRoot {L : Type*} (S : L → ℂˣ) where
  /-- The value `k(x)` on the finite sequence `x` of labels. -/
  k : List L → ℂ
  /-- The number `k(a)` fixed for the label `a` squares to `S(a)`. -/
  k_mul_self : ∀ a, k [a] * k [a] = S a
  /-- The value on a sequence is the product of the numbers fixed for its terms. -/
  k_eq_prod : ∀ x, k x = (x.map fun a => k [a]).prod
