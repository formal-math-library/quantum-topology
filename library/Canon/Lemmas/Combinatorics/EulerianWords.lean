import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# Words, descents and Eulerian coefficients

A word is a list of letters from a linearly ordered alphabet. The Eulerian coefficient of a word
of length `n` with `d` descents is `(-1) ^ d / (n * binom (n - 1) d)`; these are the coefficients
of the words in the multilinear part of `log (exp x₁ ⋯ exp xₙ)`, and of the trees of Le, Murakami
and Ohtsuki. This file fixes the notions used in the identities for these coefficients.

## Main definitions

* `EulerianWords.des w`: the number of descents of the word `w`.
* `EulerianWords.eul n d`: the Eulerian coefficient.
* `EulerianWords.shuffles a b`: all shuffles of two words.
* `EulerianWords.splits w`: all ways of dividing a word into two complementary subwords.
* `EulerianWords.words ℓ`: all arrangements of the letters of `ℓ`.
-/

namespace EulerianWords

variable {α : Type*}

/-- The number of descents of a word: the number of places where a letter is followed by a
smaller one. -/
def des [LinearOrder α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => (if y < x then 1 else 0) + des (y :: l)

@[simp]
theorem des_nil [LinearOrder α] : des ([] : List α) = 0 := rfl

@[simp]
theorem des_singleton [LinearOrder α] (x : α) : des [x] = 0 := rfl

theorem des_cons_cons [LinearOrder α] (x y : α) (l : List α) :
    des (x :: y :: l) = (if y < x then 1 else 0) + des (y :: l) := rfl

/-- The Eulerian coefficient of a word of length `n` with `d` descents. -/
def eul (n d : ℕ) : ℚ := (-1) ^ d / (n * (n - 1).choose d)

/-- All shuffles of two words: the words in which the letters of `a` and the letters of `b`
appear, each in their order. A word that arises in several ways is listed as many times. -/
def shuffles : List α → List α → List (List α)
  | [], b => [b]
  | x :: a, [] => [x :: a]
  | x :: a, y :: b => (shuffles a (y :: b)).map (x :: ·) ++ (shuffles (x :: a) b).map (y :: ·)

@[simp]
theorem shuffles_nil_left (b : List α) : shuffles [] b = [b] := by
  rw [shuffles]

@[simp]
theorem shuffles_nil_right (a : List α) : shuffles a [] = [a] := by
  cases a <;> rw [shuffles]

theorem shuffles_cons_cons (x y : α) (a b : List α) :
    shuffles (x :: a) (y :: b) =
      (shuffles a (y :: b)).map (x :: ·) ++ (shuffles (x :: a) b).map (y :: ·) := by
  rw [shuffles]

/-- All ways of dividing a word into two complementary subwords: each letter goes either to the
first subword or to the second, and both keep the order of the word. -/
def splits : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: l => (splits l).map (fun p => (x :: p.1, p.2)) ++ (splits l).map (fun p => (p.1, x :: p.2))

/-- The empty word splits in one way. -/
theorem splits_nil : splits ([] : List α) = [([], [])] := by
  rw [splits]

/-- All arrangements of the letters of a word, as a finite set of words. -/
def words [DecidableEq α] (ℓ : List α) : Finset (List α) := ℓ.permutations.toFinset

@[simp]
theorem mem_words [DecidableEq α] {ℓ w : List α} : w ∈ words ℓ ↔ w.Perm ℓ := by
  simp [words]

end EulerianWords
