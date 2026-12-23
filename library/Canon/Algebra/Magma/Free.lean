import Mathlib.Algebra.Category.Semigrp.Basic

/-!
# The free magma on a set, graded by length

The free magma on `X` is built as in Hazewinkel's book: sets `X_n` of words of length `n` are
generated from `X_1 = X` by pairing a word of length `p` with a word of length `q` into a word of
length `p + q`, and the free magma is the disjoint union of the `X_n`, with the pairing as its
multiplication.

## Main definitions

* `Magma.Level X n`: the set `X_n` of words of length `n`.
* `Magma.Free X`: the free magma on `X`, a magma in the sense of Mathlib's `MagmaCat` (a type
  with a multiplication): its elements are the pairs of a length `n` and a word in
  `Magma.Level X n`, and the product of two of them is their pair.
* `Magma.Free.length`: the length of an element of the free magma.
* `Magma.Free.of`: the inclusion of `X = X_1` into the free magma.

The tests compare `Magma.Free X` with Mathlib's `FreeMagma X`, the type of binary trees with
leaves in `X`.
-/

universe u

namespace Magma

/-- The sets `X_n` of words of length `n` over a set `X`: a word of length `1` is an element of
`X`, and for words `a` of length `p` and `b` of length `q` the pair `(a, b)` is a word of length
`p + q`. Nothing else is a word. So `Level X 1` is a copy of `X`, and for `n > 1` the type
`Level X n` is the disjoint union of the products `Level X p × Level X q` over the pairs of
positive integers with `p + q = n`.

Convention: the family is indexed by all natural numbers, and `Level X 0` is empty.

See more: hazewinkel-formal-groups p.53; entries p.1658 -/
inductive Level (X : Type u) : ℕ → Type u
  | gen (x : X) : Level X 1
  | pair {p q : ℕ} (a : Level X p) (b : Level X q) : Level X (p + q)

/-- The **free magma** on a set `X`, as a magma: a set with a multiplication, on which no law is
imposed. Its underlying set is the disjoint union of the sets `Level X n` of words of length `n`,
an element being a pair `(n, a)` with `a` in `Level X n`. Its multiplication sends `(n, a)` and
`(m, b)` to `(n + m, Level.pair a b)`: on `Level X n × Level X m` it is the inclusion of this
product into `Level X (n + m)`.

See more: hazewinkel-formal-groups p.53
See more: hazewinkel-formal-groups p.54 -/
def Free (X : Type u) : MagmaCat.{u} where
  carrier := (n : ℕ) × Level X n
  str := ⟨fun a b => ⟨a.1 + b.1, Level.pair a.2 b.2⟩⟩

namespace Free

variable {X : Type u}

/-- The length of an element of the free magma: the `n` with the element in `Level X n`. -/
def length (w : Free X) : ℕ :=
  w.1

/-- The inclusion of `X`, the set of words of length `1`, into the free magma on `X`. -/
def of (x : X) : Free X :=
  ⟨1, Level.gen x⟩

end Free

end Magma
