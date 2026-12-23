/-
The class FP of functional problems.
-/
import Canon.Complexity.Basic

/-!
# The class FP

`Complexity.InFP enc out f` says of a single functional problem that a deterministic Turing
machine solves it in polynomial time. This file gathers these problems into a class. The
questions `a : α` are written as the words `enc a` and the answers `b : β` as the words `out b`;
a functional problem on them is given by the function `f` that sends each question to its
answer, and `Complexity.classFP enc out` is the set of those `f` that are solved in polynomial
time.

## Main definitions

* `Complexity.classFP enc out`: the class FP, a set of functions from questions to answers.
-/

namespace Complexity

/-- The class FP (FPTIME, deterministic polynomial time for functional problems) for the
questions `a : α`, written as the words `enc a`, and the answers `b : β`, written as the words
`out b`. A functional problem on them is given by the function `f` from questions to answers. It
belongs to the class when `Complexity.InFP enc out f` holds: both codes are injective, and some
deterministic Turing machine and some polynomial `p` are such that the machine, started on the
word `enc a`, halts after at most `p n` steps, `n` the length of `enc a`, with the word
`out (f a)` as its output.

See more: edixhoven-couveignes-computational p.109
See more: edixhoven-couveignes-computational p.108
Convention: a functional problem on given questions and answers, with given injective codes over any alphabets, is recorded by its function; the deterministic Turing machines, their halting and their running times are those of `Complexity.InFP`, and for a code that is not injective the class is empty. -/
def classFP {α β Γ₀ Γ₁ : Type} (enc : α → List Γ₀) (out : β → List Γ₁) : Set (α → β) :=
  {f | InFP enc out f}

end Complexity
