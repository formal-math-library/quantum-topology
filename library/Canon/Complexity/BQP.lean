import Canon.Complexity.ComputableNumber
import Canon.Complexity.Oracle
import Canon.Quantum.Circuit

/-!
# The complexity class BQP

Bounded-error quantum polynomial time, relative to a finite gate set `G : Fin N → Quantum.Gate`.
The source takes `G` universal with efficiently computable matrix entries
(`Quantum.IsUniversalGateSet`, `Complexity.IsEfficientlyComputable`); these two hypotheses are
left to the statements that use the notions below.

* `Complexity.InBQP G R`: the search problem `R` on bit strings is in BQP: it is solved with
  probability at least `3/4`, the threshold of the source, by a polynomial-time uniform family of
  quantum circuits over `G`. A function problem `f` is the relation `fun x y => y = f x`.
* `Complexity.InPromiseBQP G Y No`: the promise problem with yes-instances `Y` and no-instances
  `No` is in BQP: it is decided with probability at least `2/3`, in the sense of
  `Complexity.InBQP.SolvedWith`.
* `Complexity.IsBQPHard G R`: every promise problem in BQP is polynomial-time Turing reducible to
  the search problem `R`, whatever polynomial bound, beyond some bound, is put on the length of
  the answers of its solvers.
* `Complexity.IsBQPComplete G R`: `R` is in BQP and BQP-hard.
-/

namespace Complexity

/-- The word that describes a quantum circuit with steps `c` over a gate set of `N` gates: for
each step `(i, p)` in turn, `i` letters `true`, one letter `false`, `p` letters `true` and one
letter `false` (the index of the gate and the position of its first qubit, in unary). -/
def InBQP.circuitCode {N : ℕ} (c : List (Fin N × ℕ)) : List Bool :=
  c.flatMap fun s => List.replicate s.1 true ++ false :: (List.replicate s.2 true ++ [false])

/-- The search problem `R` on bit strings (`R x y`: the string `y` is a valid answer on the input
`x`) is in BQP over the finite gate set `G`: there are polynomials `a` and `g` with natural values
(the polynomials `P` and `Q`, with rational coefficients) and lengths `m(n)` with
`n + a(n) = m(n) + g(n)`, and a function `δ` in FP, sending the length `n`, given in unary, to the
description of a quantum circuit over `G`, such that for every input `x` of length `n`, when the
circuit `δ n` on `n + a(n)` qubits is applied to the basis state `|x, 0^{a(n)}⟩` and all the qubits
are measured, the first `m(n)` bits of the outcome form a valid answer on `x` with probability at
least `3/4`; the other `g(n)` bits are garbage. The source's definition is the case of a function
problem, `R x y ↔ y = f x`. For a function whose values on inputs of the same length have the same
length, this is the source's definition, by amplitudes (`Complexity.inBQP_eq_iff_amplitudes`), and
it is the same for all universal gate sets with efficiently computable entries
(`Complexity.InBQP.of_isUniversalGateSet`).

See more: rowell-wang-math-tqc p.21
Convention: a problem is a relation between inputs and valid answers, a function `f` being `fun x y => y = f x`; universality and computability of the gate set `G` are left to the statements; the size of the circuit is polynomial because its description is written in polynomial time. -/
def InBQP {N : ℕ} (G : Fin N → Quantum.Gate) (R : List Bool → List Bool → Prop) : Prop :=
  ∃ (a g m : ℕ → ℕ) (P Q : Polynomial ℚ) (δ : ℕ → List (Fin N × ℕ)),
    (∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)) ∧ (∀ n : ℕ, (g n : ℚ) = Q.eval (n : ℚ)) ∧
    (∀ n : ℕ, n + a n = m n + g n) ∧
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
    ∀ x : List Bool,
      3 / 4 ≤ Quantum.measureProb
        (Quantum.circuitMatrix G (x.length + a x.length) (δ x.length))
        (fun i => x.getD i false)
        {y | R x ((List.ofFn y).take (m x.length))}

/-- The search problem `R` on bit strings (`R x y`: the string `y` is a valid answer on the input
`x`) is solved with probability at least `θ` by a polynomial-time uniform family of quantum
circuits over the finite gate set `G`: there are polynomials `a` and `g` with natural coefficients
and `g(n) ≤ n + a(n)`, and a function `δ` in FP, sending the length `n`, given in unary, to the
description of a quantum circuit over `G` on `n + a(n)` qubits, such that for every input `x` of
length `n`, when the circuit `δ n` is applied to the basis state `|x, 0^{a(n)}⟩` and all the qubits
are measured, the first `m(n) = n + a(n) - g(n)` bits of the outcome form a valid answer on `x`
with probability at least `θ`. -/
def InBQP.SolvedWith {N : ℕ} (G : Fin N → Quantum.Gate) (θ : ℝ)
    (R : List Bool → List Bool → Prop) : Prop :=
  ∃ (a g : Polynomial ℕ) (δ : ℕ → List (Fin N × ℕ)),
    (∀ n : ℕ, g.eval n ≤ n + a.eval n) ∧
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
    ∀ x : List Bool,
      θ ≤ Quantum.measureProb
        (Quantum.circuitMatrix G (x.length + a.eval x.length) (δ x.length))
        (fun i => x.getD i false)
        {y | R x ((List.ofFn y).take (x.length + a.eval x.length - g.eval x.length))}

/-- The promise problem with yes-instances `Y` and no-instances `No` is in BQP over the finite
gate set `G`: a polynomial-time uniform family of quantum circuits over `G` outputs the single bit
`true` with probability at least `2/3` on every input in `Y`, and the single bit `false` with
probability at least `2/3` on every input in `No`. Inputs outside `Y ∪ No` carry no requirement.
Equivalently, such a family accepts the inputs in `Y` with probability at least `2/3` and those in
`No` with probability at most `1/3` (`Complexity.inPromiseBQP_iff_acceptance`); over universal gate
sets with efficiently computable entries neither the gate set nor the threshold matters
(`Complexity.inPromiseBQP_iff_of_half_lt`). Over such a gate set `(Y, No)` is in BQP exactly when
the search problem of answering `true` on `Y` and `false` on `No` is
(`Complexity.inPromiseBQP_iff_inBQP`).

See more: standard textbooks
Convention: the answer is the one-letter word read off the first measured qubit; the error probability is at most `1/3`, the usual constant for promise problems. -/
def InPromiseBQP {N : ℕ} (G : Fin N → Quantum.Gate) (Y No : Set (List Bool)) : Prop :=
  InBQP.SolvedWith G (1 - 1 / 3) fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])

/-- The search problem `R` restricted to its short answers: `y` is a valid answer on the instance
`x` when it is one for `R` and its length is at most `B(|x|)`. -/
def IsBQPHard.shortAnswers {Γ Γ' : Type} (B : Polynomial ℕ) (R : List Γ → List Γ' → Prop) :
    List Γ → List Γ' → Prop :=
  fun x y => R x y ∧ y.length ≤ B.eval x.length

/-- The search problem `R` is BQP-hard, for BQP over the finite gate set `G`: for every polynomial
bound `B` on the length of answers beyond some polynomial `B₀`, that is `B = B₀ + C` with `C` any
polynomial, every promise problem `(Y, No)` in BQP over `G`, as the problem of answering `true`
on `Y` and `false` on `No`, is polynomial-time Turing reducible to `R` restricted to the answers
`y` of length at most `B(|x|)` on each instance `x`. For a problem all of whose answers have
polynomially bounded length this says that every promise problem in BQP is polynomial-time Turing
reducible to it: `Complexity.isBQPHard_iff_of_length_le`.

See more: aharonov-jones-landau p.3
Convention: universality and computability of the gate set `G` are left to the statements; reductions are polynomial-time Turing reductions, working with every solver as oracle; as the machine reads an answer letter by letter, solvers have answers of polynomially bounded length, beyond some `B₀`. -/
def IsBQPHard {N : ℕ} (G : Fin N → Quantum.Gate) {Γ Γ' : Type} (R : List Γ → List Γ' → Prop) :
    Prop :=
  ∃ B₀ : Polynomial ℕ, ∀ (C : Polynomial ℕ) (Y No : Set (List Bool)), InPromiseBQP G Y No →
    PolyTimeTuringReducibleRel (fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]))
      (IsBQPHard.shortAnswers (B₀ + C) R)

/-- The search problem `R` on bit strings is BQP-complete, for BQP over the finite gate set `G`:
it is in BQP and it is BQP-hard. An example is the circuit acceptance problem over a gate set with
the NOT gate, the swap gate and the Fredkin gate, whose gates act on at most three qubits
(`Complexity.CircuitAcceptance.isBQPComplete_problem`). Whether the problem of computing a function
is BQP-complete is the same for all universal gate sets with efficiently computable entries
(`Complexity.isBQPComplete_congr_gateSet`).

See more: rowell-wang-math-tqc p.33 -/
def IsBQPComplete {N : ℕ} (G : Fin N → Quantum.Gate) (R : List Bool → List Bool → Prop) : Prop :=
  InBQP G R ∧ IsBQPHard G R

end Complexity
