import Canon.Complexity.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The class #P

`Complexity.classSharpP` is the set of the counting problems on binary words whose value on a
word is the number of certificates of a fixed polynomial length that a polynomial-time verifier
accepts.
-/

namespace Complexity

/-- The class #P, as a set of counting problems. A counting problem is a function `f` from binary
words to natural numbers. It belongs to the class when there are a polynomial `p` with natural
coefficients and a relation `R` between binary words, decided by a deterministic multi-stack
machine in time polynomial in the total length of the two words, such that for every word `x` the
number `f x` counts the words `y` of length exactly `p |x|` with `R x y`.

See more: standard textbooks
Convention: a pair of words is written on the input stack by Mathlib's product code of two lists (the letters of the first word with the left mark, then those of the second with the right mark), and the verdict is a single letter. -/
def classSharpP : Set (List Bool → ℕ) :=
  {f | ∃ (p : Polynomial ℕ) (R : List Bool → List Bool → Bool),
    InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b]) (fun xy => R xy.1 xy.2) ∧
    ∀ x, f x = Nat.card {y : List Bool // y.length = p.eval x.length ∧ R x y = true}}

end Complexity
