import Canon.Computability.RandomAccessMachine
import Canon.Computability.Probabilistic.Basic
import Canon.Computability.Probabilistic.Algorithm
import Canon.Complexity.Oracle
import Mathlib.Computability.Language

open scoped ENNReal

noncomputable section

namespace Computability

/-- The cells `y_0, …, y_{k-1} ∈ {0, 1}` of a bit string `y`, output when `RAM.readOutput` is this.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-language-formal-languages-complexity-theory. -/
def bitCells (y : List Bool) : List ℤ := y.map fun b => (b.toNat : ℤ)

/-- The input format of a bit string `x`: `m[0] = |x|`, then its bits (to tell `x` from `x0`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-language-formal-languages-complexity-theory. -/
def encodeBits (x : List Bool) : List ℤ := (x.length : ℤ) :: bitCells x

open Classical in
/-- The characteristic function of a language `L ⊆ {0,1}*`: `f(x) = 1` if `x ∈ L`, else `0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-language-formal-languages-complexity-theory. -/
def _root_.Language.charFun (L : Language Bool) (x : List Bool) : List Bool := [decide (x ∈ L)]

/-- `P[A(x) outputs y]`: the weight `Σ 2^{-|ω|}` of the paths halting with output `y`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7, unnumbered.
Catalogue: nt-def-error-probability. -/
def ProbabilisticExecution.outputProb {β : Type} (p : ProbabilisticExecution β) (y : β) : ℝ≥0∞ :=
  ∑' ω : {ω // ∃ t, p.run ω = some (t, y)}, pathProb ω

namespace RandRAM

/-- The execution law of `P` on `xs`: exact paths `w`, `|w|` steps, the read-off at the halt.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7, unnumbered.
Catalogue: nt-def-error-probability. -/
def execution (P : List Instr) (xs : List ℤ) : ProbabilisticExecution (List ℤ) where
  run w := if w ≠ [] ∧ (drive P w (RAM.initState xs)).isNone then
    (drive P w.dropLast (RAM.initState xs)).map fun s => (w.length, RAM.readOutput s.mem) else none
  prefix_free ω τ r r' h h' := by
    have H : ∀ (u v : List Bool) s, drive P u s = none → drive P (u ++ v) s = none := by
      intro u v
      induction u with
      | nil => intro s h; cases h
      | cons b u ih =>
        intro s h
        cases hs : step P b s with
        | none => simp only [List.cons_append, drive, hs, Option.bind_none]
        | some s' =>
          simp only [drive, hs, Option.bind_some] at h
          simp only [List.cons_append, drive, hs, Option.bind_some]
          exact ih s' h
    by_contra hτ
    have k₁ : drive P ω (RAM.initState xs) = none := by
      split_ifs at h with hc; exact Option.isNone_iff_eq_none.mp hc.2
    have k₂ := H ω τ.dropLast _ k₁
    rw [← List.dropLast_append_of_ne_nil hτ] at k₂
    split_ifs at h'
    simp only [List.length_append, k₂, Option.map_none, reduceCtorEq] at h'
  length_le ω t y h := by
    split_ifs at h
    obtain ⟨s, -, ⟨⟩⟩ := Option.map_eq_some_iff.mp h; exact le_rfl

/-- `P[P(x) outputs y]` for a program `P` on the bit string `x`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7, unnumbered.
Catalogue: nt-def-error-probability. -/
def probOutput (P : List Instr) (x y : List Bool) : ℝ≥0∞ :=
  (execution P (encodeBits x)).outputProb (bitCells y)

/-- The error probability `1 - P[P(x) outputs f(x)]` of `P` on `x` for `f` (not halting: error).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7, unnumbered.
Catalogue: nt-def-error-probability. -/
def errorProb (P : List Instr) (f : List Bool → List Bool) (x : List Bool) : ℝ≥0∞ :=
  1 - probOutput P x (f x)

/-- `P` approximately computes `f`: a constant `ε < 1/2` bounds the error probability on every `x`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7, unnumbered.
Catalogue: nt-def-error-probability. -/
def ApproximatelyComputes (P : List Instr) (f : List Bool → List Bool) : Prop :=
  ∃ ε : ℝ≥0∞, ε < 2⁻¹ ∧ ∀ x, errorProb P f x ≤ ε

/-- Expected polynomial time: `E[time] ≤ a n^b + c`, numbers stored by step `t` `≤ a (n + t)^b + c`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-las-vegas-algorithm. -/
def ExpectedPolyTime (P : List Instr) : Prop :=
  ProbabilisticAlgorithm.ExpectedPolynomialTime (fun x : List Bool => (encodeBits x).length)
      (fun x => execution P (encodeBits x)) ∧
    ∃ a b c : ℕ, ∀ x u : List Bool, ∀ s, drive P u (RAM.initState (encodeBits x)) = some s →
      ∀ i, |s.mem i| ≤ ((a * ((encodeBits x).length + u.length) ^ b + c : ℕ) : ℤ)

/-- A Las Vegas algorithm for `L`: expected polynomial time, error probability `0` on every input.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-las-vegas-algorithm. -/
def IsLasVegas (L : Language Bool) (P : List Instr) : Prop :=
  ExpectedPolyTime P ∧ ∀ x, errorProb P L.charFun x = 0

/-- `P` outputs either `0` or `1`: every halting path outputs a one-bit string.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-monte-carlo-algorithm. -/
def OutputsBit (P : List Instr) : Prop :=
  ∀ (x : List Bool) ω t y, (execution P (encodeBits x)).run ω = some (t, y) →
    ∃ b : Bool, y = bitCells [b]

/-- A Monte Carlo algorithm for `L`: expected poly time, outputs `0`/`1`, `P[1]` `≥ δ > 0` on `L`,
`= 0` off `L`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-monte-carlo-algorithm. -/
def IsMonteCarlo (L : Language Bool) (P : List Instr) : Prop :=
  ExpectedPolyTime P ∧ OutputsBit P ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧
    (∀ x ∈ L, δ ≤ probOutput P x [true]) ∧ ∀ x ∉ L, probOutput P x [true] = 0

/-- An Atlantic City algorithm for `L`: expected polynomial time, outputs `0`/`1`, error `≤ ε < ½`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §9.7.3, unnumbered.
Catalogue: nt-def-atlantic-city-algorithm. -/
def IsAtlanticCity (L : Language Bool) (P : List Instr) : Prop :=
  ExpectedPolyTime P ∧ OutputsBit P ∧ ApproximatelyComputes P L.charFun

end RandRAM

/-- The search problems `S` and `R` are deterministic polynomial-time equivalent: each of them is
polynomial-time Turing reducible to the other (`Complexity.PolyTimeTuringReducibleRel`). Here
`S w v` says that the word `v` solves the instance `w`. A subroutine call counts as one step, and an
algorithm spends further steps on writing the question and on reading the answer.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §11.3, unnumbered
(p. 336).
Catalogue: nt-def-polynomial-time-equivalence. -/
def PolyTimeEquivalent {Γ₁ Γ₁' Γ₂ Γ₂' : Type} (S : List Γ₁ → List Γ₁' → Prop)
    (R : List Γ₂ → List Γ₂' → Prop) : Prop :=
  Complexity.PolyTimeTuringReducibleRel S R ∧ Complexity.PolyTimeTuringReducibleRel R S

end Computability
