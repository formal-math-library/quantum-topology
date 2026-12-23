/-
The class P of languages over a finite alphabet.
-/
import Canon.Complexity.Basic
import Mathlib.Computability.Language

/-!
# The class P

A language over a finite alphabet `Γ` is a set of words over `Γ`. It lies in the class P when a
deterministic machine recognises it in polynomial time: for one machine and one polynomial `p`,
the machine started on a word `w` halts after at most `p (length w)` steps, accepting `w` if it
belongs to the language and rejecting it if not. The machines are Mathlib's multi-stack machines
`Turing.FinTM2`, run as in `Complexity.OutputsWithin`.

## Main definitions

* `Complexity.classP Γ`: the class P, a set of languages over `Γ`.

`Sanity.lean` proves that a language is in this class exactly when the decision problem with the
words as instances, each written as itself and measured by its length, is in P in the sense of
`Complexity.InP`, and exactly when its characteristic function is computable in polynomial time
in Mathlib's sense, `Turing.TM2ComputableInPolyTime`.
-/

namespace Complexity

/-- The class P for the finite alphabet `Γ`: the set of the languages `L` over `Γ`, sets of
finite words, that some deterministic machine accepts in polynomial time. That is, there are
one multi-stack machine `M` and one polynomial `p` such that, for every word `w` over `Γ`, the
machine started on `w` halts after at most `p (length w)` steps, with the one-letter output
`true` if `w` lies in `L` and with the one-letter output `false` if it does not.

See more: aks-primes-in-p p.4
See more: aks-primes-in-p p.4
Convention: a Turing machine is one of Mathlib's deterministic multi-stack machines `Turing.FinTM2`; it accepts a word by halting with the output `true` and rejects it by halting with the output `false`, in Mathlib's halting configuration `Turing.haltList`. -/
def classP (Γ : Type) [Finite Γ] : Set (Language Γ) :=
  {L | ∃ (M : Turing.TM2ComputableAux Γ Bool) (p : Polynomial ℕ), ∀ w : List Γ,
    (w ∈ L → OutputsWithin M w [true] (p.eval w.length)) ∧
      (w ∉ L → OutputsWithin M w [false] (p.eval w.length))}

end Complexity
