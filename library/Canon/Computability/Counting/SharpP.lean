import Canon.Complexity.ClassFP
import Canon.Complexity.Oracle
import Canon.Computability.Quantum.Circuit
import Mathlib.Data.Nat.Digits.Defs

/-!
# Function problems and counting problems

A function problem is a `Computability.ComputingProblem`: for each input length `n` a map from
binary words of length `n` to binary words of length `a(n)`.

* `Computability.ComputingProblem.eval`: the single map on binary words of a function problem.
* `Computability.ComputingProblem.countValue`: the output word read as a natural number written
  in binary, most significant digit first; with this reading a function problem is a counting
  problem.
* `Computability.classFP`: the function problems that are solved in polynomial time.
* `Computability.sharpP`: the class #P. Polynomial time for the verifier is `Complexity.classFP` on
  binary words written as they stand.
* `Computability.ComputingProblem.IsSharpPHard`: the #P-hard function problems.

Cook reductions are those of `Complexity.PolyTimeTuringReducible`. Hardness and completeness for
problems that are given as maps on words are `Complexity.IsSharpPHard` and
`Complexity.IsSharpPComplete`.
-/

namespace Computability

namespace ComputingProblem

/-- A function problem as one map on binary words: the word `w` of length `n` goes to the word
`f_n(w)` of length `a(n)`, letters in order.
See more: none; a convention of this library.
Catalogue: qt-def-counting-problem. -/
def eval (f : ComputingProblem) (w : List (Fin 2)) : List (Fin 2) :=
  List.ofFn (f.toFun w.length w.get)

/-- The counting problem `f`, a function problem whose output word is read as a number: the
natural number that the word `f_n(x)` writes in binary, its first letter being the most
significant digit. Leading zeros do not change this number, the empty word writes `0`, and the
number is less than `2 ^ a(n)`.

See more: standard textbooks
Convention: the output word is a binary numeral in the written order, most significant digit first; an answer is padded to the length `a(n)` by leading zeros. -/
def countValue (f : ComputingProblem) {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (f.toFun n x i : ℕ)).reverse

end ComputingProblem

/-- The function problems on binary words that are solved in polynomial time: those whose map on
words lies in `Complexity.classFP`, words being written as they stand. -/
def classFP : Set ComputingProblem :=
  {f | f.eval ∈ Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id}

/-- Valiant's #P: the counting problems `f` whose output length is a polynomial `q(n)` and for
which there are a polynomial `p` and a decision problem `R` in FP with
`f(x) = #{y ∈ {0,1}^{p(|x|)} | R(x y) = 1}` for every word `x`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §1, prose (pdf p. 2).
Catalogue: qt-def-sharp-p. -/
def sharpP : Set ComputingProblem :=
  {f | (∃ q : Polynomial ℕ, ∀ n, f.outLength n = q.eval n) ∧
    ∃ (p : Polynomial ℕ) (R : ComputingProblem), R.IsDecision ∧
      R.eval ∈ Complexity.classFP (id : List (Fin 2) → List (Fin 2)) id ∧
      ∀ (n : ℕ) (x : Fin n → Fin 2), f.countValue x =
        Fintype.card {y : Fin (p.eval n) → Fin 2 //
          ∀ i, R.toFun (n + p.eval n) (Fin.append x y) i = 1}}

namespace ComputingProblem

/-- `f` is #P-hard: every problem in #P reduces to `f` by a polynomial-time Turing reduction
(`Complexity.PolyTimeTuringReducible`, for the maps on binary words of the two problems). The
machine of a reduction writes its questions letter by letter, so that their length is polynomial
in that of the input.

See more: standard textbooks
See more: standard textbooks
Convention: function problems are here the computing problems of entries p.7674, maps on binary words with one output length for each input length; hardness of maps on words over any finite alphabets, with answers of any length, is `Complexity.IsSharpPHard`. -/
def IsSharpPHard (f : ComputingProblem) : Prop :=
  ∀ g ∈ sharpP, Complexity.PolyTimeTuringReducible (id : List (Fin 2) → List (Fin 2)) id g.eval
    (id : List (Fin 2) → List (Fin 2)) id f.eval

end ComputingProblem

end Computability
