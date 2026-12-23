import Canon.Complexity.Oracle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The counting class #P and #P-hardness

* `Complexity.SharpP g`: the function `g : List Bool → ℕ` counts the certificates of a fixed
  polynomial length that a polynomial-time verifier accepts.
* `Complexity.SharpPHard enc out f`: every function in #P is polynomial-time Turing reducible to
  the problem of computing `out (f a)` from `enc a`.
-/

namespace Complexity

/-- The function `g` on binary words lies in #P: there are a relation `R`, computable in time
polynomial in the total length of its two arguments (a pair `(x, y)` is given to the machine by
Mathlib's product code of two lists, `Computability.encodingProd`: the letters of `x` with the
left mark, then the letters of `y` with the right mark; the answer is one letter), and a
polynomial `q` such that `g x` is the number of words `y` of length `q x.length` with `R x y`.

See more: standard textbooks
Convention: binary alphabet; certificates have length exactly `q x.length`. -/
def SharpP (g : List Bool → ℕ) : Prop :=
  ∃ (R : List Bool → List Bool → Bool) (q : Polynomial ℕ),
    InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b]) (fun xy => R xy.1 xy.2) ∧
    ∀ x, g x = Nat.card {y : List Bool // y.length = q.eval x.length ∧ R x y = true}

/-- The function problem `f`, with instances coded by `enc` and values written by `out`, is
#P-hard: for every `g` in #P, the problem of computing the binary expansion of `g x` from the
word `x` (Mathlib's `Computability.encodeNat`: least significant bit first, the empty word for
`0`) is polynomial-time Turing reducible to the problem of computing `out (f a)` from the code
`enc a`. The oracle is right on the codes of instances and arbitrary on every other word.

See more: standard textbooks
Convention: hardness is under polynomial-time Turing (Cook) reductions, and the values of `g` are output in binary. -/
def SharpPHard {α β Γ Γ' : Type} (enc : α → List Γ) (out : β → List Γ') (f : α → β) : Prop :=
  ∀ g : List Bool → ℕ, SharpP g →
    PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g enc out f

end Complexity
