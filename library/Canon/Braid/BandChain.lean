/-
Positive-equivalence transformations between positive words in the band generators, and their
chain-length.
-/
import Canon.Braid.Band
import Mathlib.Data.Fin.VecNotation

/-!
# Transformations of positive words in the band generators and their chain-length

A positive word in the band generators `a t s`, `s < t`, of the braid group on `n` strands is an
element of the free monoid on the letters `(t, s)`.  The defining relations equate words with
two letters: relation (7) says that `a t s a r q = a r q a t s` when
`(t - r) (t - q) (s - r) (s - q) > 0`, and relation (8) says that
`a t s a s r = a t r a t s = a s r a t r` for `r < s < t`.  A single application of a relation
replaces, inside a positive word, one of the words that a relation equates by another one.  A
positive-equivalence transformation is a sequence of positive words, each obtained from the one
before by a single application, and its chain-length is the number of single applications.

## Main definitions

* `Braid.IsBandApplication n X Y`: the word `Y` comes from the word `X` by a single application
  of a defining relation.
* `Braid.BandTransformation n X Y`: the positive-equivalence transformations from `X` to `Y`;
  the field `Braid.BandTransformation.chainLength` is the chain-length of a transformation.
-/

namespace Braid

open FreeMonoid

/-- The three words that relation (8) equates for the strands `r < s < t`, numbered `0`, `1`,
`2`: the words `a t s a s r`, `a t r a t s` and `a s r a t r`. -/
def bandTriangleWord {n : ℕ} (t s r : Fin n) (hts : s < t) (hsr : r < s) :
    Fin 3 → FreeMonoid (BandIndex n) :=
  ![of ⟨(t, s), hts⟩ * of ⟨(s, r), hsr⟩, of ⟨(t, r), hsr.trans hts⟩ * of ⟨(t, s), hts⟩,
    of ⟨(s, r), hsr⟩ * of ⟨(t, r), hsr.trans hts⟩]

/-- The positive word `Y` in the band generators on `n` strands comes from the positive word `X`
by a *single application of a defining relation*: `X` is `u x v` and `Y` is `u y v` for words
`u`, `v` and two words `x`, `y` that one of the relations (7), (8) equates.  Either `x` is
`a t s a r q` and `y` is `a r q a t s` for two letters with
`(t - r) (t - q) (s - r) (s - q) > 0`; or, for some strands `r < s < t`, the words `x` and `y`
are two different ones among the three words `a t s a s r`, `a t r a t s`, `a s r a t r`. -/
def IsBandApplication (n : ℕ) (X Y : FreeMonoid (BandIndex n)) : Prop :=
  ∃ u v x y : FreeMonoid (BandIndex n), X = u * x * v ∧ Y = u * y * v ∧
    ((∃ (t s r q : Fin n) (hts : s < t) (hrq : q < r),
        0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) ∧
          x = of ⟨(t, s), hts⟩ * of ⟨(r, q), hrq⟩ ∧ y = of ⟨(r, q), hrq⟩ * of ⟨(t, s), hts⟩) ∨
      ∃ (t s r : Fin n) (hts : s < t) (hsr : r < s) (i j : Fin 3), i ≠ j ∧
        x = bandTriangleWord t s r hts hsr i ∧ y = bandTriangleWord t s r hts hsr j)

/-- A *positive-equivalence transformation* from the positive word `X` to the positive word `Y`
in the band generators on `n` strands, together with its *chain-length*: a number `t` and a
sequence of positive words `W₀, W₁, …, W_t` with `W₀ = X` and `W_t = Y` in which every word
after the first comes from the word before it by a single application of a defining relation.
The transformation has chain-length `t`, the number of the single applications that it uses.

See more: standard textbooks
Convention: strands are numbered from 0, so the letter `(t, s)` is the generator a_{t+1,s+1} of the page; a positive word is an element of the free monoid on the letters; relation (8) equates three words, and replacing any one of them by any other, in either direction, is one application. -/
structure BandTransformation (n : ℕ) (X Y : FreeMonoid (BandIndex n)) where
  /-- The chain-length `t` of the transformation: the number of its single applications. -/
  chainLength : ℕ
  /-- The words `W₀, W₁, …, W_t` of the sequence. -/
  word : Fin (chainLength + 1) → FreeMonoid (BandIndex n)
  /-- The first word is `X`. -/
  word_zero : word 0 = X
  /-- The last word is `Y`. -/
  word_last : word (Fin.last chainLength) = Y
  /-- Each word after the first comes from the word before it by a single application of a
  relation. -/
  isBandApplication : ∀ i : Fin chainLength, IsBandApplication n (word i.castSucc) (word i.succ)

end Braid
