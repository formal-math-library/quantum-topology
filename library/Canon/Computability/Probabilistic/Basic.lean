import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Defs
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open scoped ENNReal

noncomputable section

namespace Computability

/-- The integer `I(σ) = Σ b_i 2^i` whose base-2 representation is the string `σ = b_{ℓ-1} … b_0`
(most significant bit first); `I` of the empty string is `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2,
unnumbered (prose defining I(σ)).
Catalogue: nt-def-base-2-value-of-a-bit-string. -/
def bitStringValue (σ : List Bool) : ℕ := Nat.ofDigits 2 (σ.reverse.map Bool.toNat)

/-- The execution of a probabilistic algorithm on a fixed input: `run ω = some (t, y)` exactly when
`ω` lists the bits consumed by RAND instructions along an execution that halts, taking `t` steps
and outputting `y`. Shoup's exact execution path is `ω` padded to length `t` by the bits fed to the
`t - |ω|` other steps; the laws of `Z`, `Y`, `α` and `E[Z]` are the same in both encodings.
This is an execution law, not a program: the table `run` need not come from a RAND-RAM program
(the deterministic RAM is
`Canon.Computability.RandomAccessMachine`), and its step counts are declared, not measured.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
structure ProbabilisticExecution (β : Type) where
  /-- Steps and output along each exact execution path; `none` off the sample space. -/
  run : List Bool → Option (ℕ × β)
  /-- No terminating bit string is a proper prefix of another: if `ω` and `ω ++ τ` both terminate,
then `τ = []`. -/
  prefix_free : ∀ ω τ r r', run ω = some r → run (ω ++ τ) = some r' → τ = []
  /-- Each random bit is read by one RAND instruction, so a path takes at least `|ω|` steps. -/
  length_le : ∀ ω t y, run ω = some (t, y) → ω.length ≤ t

/-- The execution laws of a probabilistic algorithm with inputs `ι` and outputs `β`: an
input-indexed family of `ProbabilisticExecution`s, not a RAND-RAM program. Step counts are those
declared by the constructions, not measured on a machine. The deterministic RAM is
`Canon.Computability.RandomAccessMachine`; the RAND extension and probabilistic algorithms as
programs (nt-def-probabilistic-algorithm) are not formalised here.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
abbrev ProbabilisticAlgorithm (ι : Type*) (β : Type) := ι → ProbabilisticExecution β

namespace ProbabilisticExecution

variable {α β : Type}

/-- The sample space `Ω`, in compressed form: the strings `ω` of RAND-consumed bits along a halting
execution. Shoup's `Ω` of exact execution paths is the set of the strings `ω` padded to length
`Z(ω)`; the laws of `Z`, `Y`, `α` and `E[Z]` agree.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def sampleSpace (p : ProbabilisticExecution β) : Set (List Bool) := {ω | (p.run ω).isSome}

/-- The running-time random variable `Z`: the number of steps taken along `ω`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def runningTime (p : ProbabilisticExecution β) (ω : p.sampleSpace) : ℕ := ((p.run ω).get ω.2).1

/-- The output random variable `Y`: the output produced along `ω`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def output (p : ProbabilisticExecution β) (ω : p.sampleSpace) : β := ((p.run ω).get ω.2).2

/-- The probability `2^{-|ω|}` that the RAND instructions read the bits `ω`. For `ω ∈ Ω` it is the
total probability `2^{Z(ω)-|ω|} · 2^{-Z(ω)}` of Shoup's exact paths, `ω` padded to length `Z(ω)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def pathProb (ω : List Bool) : ℝ≥0∞ := 2⁻¹ ^ ω.length

/-- The halting probability `α = Σ_{ω ∈ Ω} 2^{-|ω|}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def haltingProb (p : ProbabilisticExecution β) : ℝ≥0∞ := ∑' ω : p.sampleSpace, pathProb ω

/-- The distribution `P(ω) = 2^{-|ω|}` on `Ω`, defined when the algorithm halts with probability 1.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def distribution (p : ProbabilisticExecution β) (h : p.haltingProb = 1) : PMF p.sampleSpace :=
  ⟨fun ω => pathProb ω, by rw [haltingProb] at h; rw [← h]; exact ENNReal.summable.hasSum⟩

/-- The distribution of the output random variable `Y`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining Z and Y).
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def outputDistribution (p : ProbabilisticExecution β) (h : p.haltingProb = 1) : PMF β :=
  (p.distribution h).map p.output

/-- The expected running time `E[Z]`; it is `∞` when the algorithm fails to halt with positive
probability (the running time is then infinite on a set of positive probability).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining expected running time).
See more: Lenstra, Algorithms in algebraic number theory, §2.1, unnumbered.
Catalogue: nt-def-expected-running-time. -/
def expectedRunningTime (p : ProbabilisticExecution β) : ℝ≥0∞ :=
  if h : p.haltingProb = 1 then ∑' ω, p.distribution h ω * p.runningTime ω else ⊤

/-- The running time is strictly bounded by `M`: whatever the random bits, the algorithm halts
within `M` steps (Shoup: every execution path of length `M` is complete; here every bit string of
length `M` begins with a path of time `≤ M`). ⸢Strictly⸣ means for every outcome of the coin flips.
The time is the declared step count `Z`, so this is Shoup's notion only when `p` is the execution
of a RAND-RAM program.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining strict polynomial time).
Catalogue: nt-def-strict-polynomial-time. -/
def TimeStrictlyBoundedBy (p : ProbabilisticExecution β) (M : ℕ) : Prop :=
  ∀ σ : List Bool, σ.length = M → ∃ ω τ t y, σ = ω ++ τ ∧ p.run ω = some (t, y) ∧ t ≤ M

/-- The output is uniformly distributed over the finite set `T` (which is then non-empty): the
meaning of the notation `y ← T`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2,
unnumbered (prose defining the y ← T notation).
Catalogue: nt-not-notation-for-sampling-a-uniform-random-element-of-a-finite-s. -/
def IsUniformOn [DecidableEq β] (p : ProbabilisticExecution β) (T : Finset β) : Prop :=
  ∃ h : p.haltingProb = 1, ∀ y, p.outputDistribution h y = if y ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0

/-- The deterministic execution that reads no bit, takes `t` steps and outputs `y`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.3,
unnumbered (construction of C from A and B).
Catalogue: nt-con-rejection-sampling. -/
def deterministic (t : ℕ) (y : β) : ProbabilisticExecution β where
  run ω := if ω = [] then some (t, y) else none
  prefix_free ω τ r r' _ h' := by
    by_cases hω : ω ++ τ = []
    · exact (List.append_eq_nil_iff.mp hω).2
    · rw [if_neg hω] at h'; cases h'
  length_le ω t' y' h := by
    by_cases hω : ω = []
    · rw [hω]; exact Nat.zero_le _
    · rw [if_neg hω] at h; cases h

/-- `σ ← {0,1}^{×n}`: read `n` random bits (one step each) and output them.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2, Algorithm RN.
Catalogue: nt-con-rejection-sampling-for-a-uniform-integer-below-m. -/
def uniformBits (n : ℕ) : ProbabilisticExecution (List Bool) where
  run ω := if ω.length = n then some (n, ω) else none
  prefix_free ω τ r r' h h' := by
    by_cases h₁ : ω.length = n
    · by_cases h₂ : (ω ++ τ).length = n
      · rw [List.length_append] at h₂; exact List.eq_nil_of_length_eq_zero (by omega)
      · rw [if_neg h₂] at h'; cases h'
    · rw [if_neg h₁] at h; cases h
  length_le ω t y h := by
    by_cases h₁ : ω.length = n
    · rw [if_pos h₁] at h; cases h; exact h₁.le
    · rw [if_neg h₁] at h; cases h

/-- Post-processing of the output by a function `f`, at no cost in steps.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2, Algorithm RN.
Catalogue: nt-con-rejection-sampling-for-a-uniform-integer-below-m. -/
def map (f : α → β) (p : ProbabilisticExecution α) : ProbabilisticExecution β where
  run ω := (p.run ω).map fun r => (r.1, f r.2)
  prefix_free ω τ r r' h h' := by
    obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h'
    exact p.prefix_free ω τ s s' hs hs'
  length_le ω t y h := by
    obtain ⟨⟨t', y'⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact p.length_le ω t' y' hs

/-- Split `σ = ω ++ rest` at the first prefix `ω` on which `r` is defined.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.3,
unnumbered (construction of C from A and B).
Catalogue: nt-con-rejection-sampling. -/
def firstSplit {γ : Type} : (List Bool → Option γ) → List Bool → Option (γ × List Bool)
  | r, [] => (r []).map fun g => (g, [])
  | r, b :: σ => match r [] with
    | some g => some (g, b :: σ)
    | none => firstSplit (fun τ => r (b :: τ)) σ

/-- At most `n` rounds of `y ← A; b ← B(y)`, stopping at the first `b = true`, reading exactly `σ`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.3,
unnumbered (construction of C from A and B).
Catalogue: nt-con-rejection-sampling. -/
def rejectionLoop (A : ProbabilisticExecution α) (B : α → ProbabilisticExecution Bool) :
    ℕ → List Bool → Option (ℕ × α)
  | 0, _ => none
  | n + 1, σ => (firstSplit A.run σ).bind fun a => (firstSplit (B a.1.2).run a.2).bind fun b =>
      bif b.1.2 then (if b.2 = [] then some (a.1.1 + b.1.1, a.1.2) else none)
      else (rejectionLoop A B n b.2).map fun r => (a.1.1 + b.1.1 + r.1, r.2)

/-- Generate and test: `C = repeat y ← A until B(y); output y`. (A path of length `|σ|` has at most
`|σ| + 1` rounds: a round reading no bit and rejecting repeats forever.)
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.3,
unnumbered (construction of C from A and B).
Catalogue: nt-con-rejection-sampling. -/
def rejectionSampling (A : ProbabilisticExecution α) (B : α → ProbabilisticExecution Bool) :
    ProbabilisticExecution α where
  run σ := rejectionLoop A B (σ.length + 1) σ
  prefix_free := by
    have L1 : ∀ {γ : Type} (σ : List Bool) (r : List Bool → Option γ) (g : γ) (rest : List Bool),
        firstSplit r σ = some (g, rest) → ∃ ω, σ = ω ++ rest ∧ r ω = some g := by
      intro γ σ
      induction σ with
      | nil =>
        intro r g rest h
        simp only [firstSplit] at h
        obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨[], rfl, hg'⟩
      | cons b σ ih =>
        intro r g rest h
        simp only [firstSplit] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, by assumption⟩
        · obtain ⟨ω, rfl, hω⟩ := ih _ g rest h
          exact ⟨b :: ω, rfl, hω⟩
    have L2 : ∀ {γ : Type} (ω : List Bool) (r : List Bool → Option γ),
        (∀ ω τ g g', r ω = some g → r (ω ++ τ) = some g' → τ = []) →
        ∀ g rest, r ω = some g → firstSplit r (ω ++ rest) = some (g, rest) := by
      intro γ ω
      induction ω with
      | nil =>
        intro r _ g rest hg
        cases rest with
        | nil => simp only [List.append_nil, firstSplit, hg, Option.map_some]
        | cons b σ => simp only [List.nil_append, firstSplit, hg]
      | cons b ω ih =>
        intro r hpf g rest hg
        have h0 : r [] = none := by
          cases h : r [] with
          | none => rfl
          | some g₀ => exact absurd (hpf [] (b :: ω) g₀ g h hg) (List.cons_ne_nil b ω)
        have := ih (fun τ => r (b :: τ)) (fun ω' τ g₁ g₂ h₁ h₂ => hpf (b :: ω') τ g₁ g₂ h₁ h₂) g
          rest hg
        simp only [List.cons_append, firstSplit, h0]
        exact this
    have key : ∀ (n n' : ℕ) (ω τ : List Bool) (r r' : ℕ × α),
        rejectionLoop A B n ω = some r → rejectionLoop A B n' (ω ++ τ) = some r' → τ = [] := by
      intro n
      induction n with
      | zero => intro n' ω τ r r' h; simp only [rejectionLoop, reduceCtorEq] at h
      | succ n ih =>
        intro n' ω τ r r' h h'
        cases n' with
        | zero => simp only [rejectionLoop, reduceCtorEq] at h'
        | succ n' =>
          simp only [rejectionLoop] at h h'
          obtain ⟨⟨⟨t₁, y⟩, ω₁⟩, hA, h₁⟩ := Option.bind_eq_some_iff.mp h
          clear h
          obtain ⟨α₁, rfl, hα⟩ := L1 ω A.run (t₁, y) ω₁ hA
          rw [List.append_assoc, L2 α₁ A.run A.prefix_free (t₁, y) (ω₁ ++ τ) hα,
            Option.bind_some] at h'
          dsimp only at h₁ h'
          obtain ⟨⟨⟨t₂, acc⟩, ω₂⟩, hB, h₂⟩ := Option.bind_eq_some_iff.mp h₁
          clear h₁
          obtain ⟨β₁, rfl, hβ⟩ := L1 ω₁ (B y).run (t₂, acc) ω₂ hB
          rw [List.append_assoc, L2 β₁ (B y).run (B y).prefix_free (t₂, acc) (ω₂ ++ τ) hβ,
            Option.bind_some] at h'
          dsimp only at h₂ h'
          cases acc <;> simp only [cond_true, cond_false] at h₂ h' <;>
          first
          | (rw [Option.map_eq_some_iff] at h₂ h'
             obtain ⟨_, hr, -⟩ := h₂
             obtain ⟨_, hr', -⟩ := h'
             exact ih n' ω₂ τ _ _ hr hr')
          | (split at h' <;> [exact (List.append_eq_nil_iff.mp ‹_›).2; cases h'])
    intro ω τ r r' h h'
    exact key _ _ ω τ r r' h h'
  length_le := by
    have L1 : ∀ {γ : Type} (σ : List Bool) (r : List Bool → Option γ) (g : γ) (rest : List Bool),
        firstSplit r σ = some (g, rest) → ∃ ω, σ = ω ++ rest ∧ r ω = some g := by
      intro γ σ
      induction σ with
      | nil =>
        intro r g rest h
        simp only [firstSplit] at h
        obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨[], rfl, hg'⟩
      | cons b σ ih =>
        intro r g rest h
        simp only [firstSplit] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, by assumption⟩
        · obtain ⟨ω, rfl, hω⟩ := ih _ g rest h
          exact ⟨b :: ω, rfl, hω⟩
    have key : ∀ n ω t y, rejectionLoop A B n ω = some (t, y) → ω.length ≤ t := by
      intro n
      induction n with
      | zero => intro ω t y h; simp only [rejectionLoop, reduceCtorEq] at h
      | succ n ih =>
        intro ω t y h
        simp only [rejectionLoop] at h
        obtain ⟨⟨⟨t₁, y₁⟩, ω₁⟩, hA, hC⟩ := Option.bind_eq_some_iff.mp h
        clear h
        obtain ⟨α₁, rfl, hα⟩ := L1 ω A.run (t₁, y₁) ω₁ hA
        obtain ⟨⟨⟨t₂, acc⟩, ω₂⟩, hB, h⟩ := Option.bind_eq_some_iff.mp hC
        clear hC
        obtain ⟨β₁, rfl, hβ⟩ := L1 ω₁ (B y₁).run (t₂, acc) ω₂ hB
        have h₁ := A.length_le α₁ t₁ y₁ hα
        have h₂ := (B y₁).length_le β₁ t₂ acc hβ
        simp only [List.length_append]
        cases acc <;> simp only [cond_true, cond_false] at h <;>
        first
        | (rw [Option.map_eq_some_iff] at h
           obtain ⟨⟨t₃, y₃⟩, hr, he⟩ := h
           simp only [Prod.mk.injEq] at he
           obtain ⟨rfl, -⟩ := he
           have := ih ω₂ t₃ y₃ hr
           omega)
        | (split at h
           · rename_i hω₂
             simp only [Option.some.injEq, Prod.mk.injEq] at h
             obtain ⟨rfl, -⟩ := h
             subst hω₂
             simp only [List.length_nil]
             omega
           · cases h)
    intro ω t y h
    exact key _ ω t y h

/-- Algorithm RN: with `ℓ = ⌈log₂ m⌉`, repeat `σ ← {0,1}^{×ℓ}`, `y ← I(σ)` until `y < m`; output
`y` (each round costs `ℓ` random bits and one comparison). For `m = 0` it never halts.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2, Algorithm RN.
Catalogue: nt-con-rejection-sampling-for-a-uniform-integer-below-m. -/
def uniformBelow (m : ℕ) : ProbabilisticExecution ℕ :=
  rejectionSampling ((uniformBits (Nat.clog 2 m)).map bitStringValue) fun y =>
    deterministic 1 (decide (y < m))

/-- `y ← {m₁, …, m₂}`: run Algorithm RN on `m₂ - m₁ + 1` and add `m₁`; never halts if `m₁ > m₂`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2,
unnumbered (prose remark following Algorithm RN).
Catalogue: nt-con-generating-a-uniform-random-integer-in-an-arbitrary-interval. -/
def uniformIcc (m₁ m₂ : ℤ) : ProbabilisticExecution ℤ :=
  (uniformBelow (m₂ - m₁ + 1).toNat).map fun y : ℕ => m₁ + y

/-- `y ← ℤ_m`: Algorithm RN on `m`, its output read as a residue class modulo `m`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2,
unnumbered (prose defining the y ← T notation).
Catalogue: nt-not-notation-for-sampling-a-uniform-random-element-of-a-finite-s. -/
def uniformZMod (m : ℕ) : ProbabilisticExecution (ZMod m) :=
  (uniformBelow m).map fun y : ℕ => (y : ZMod m)

/-- Algorithm RN′: with `ℓ = ⌈log₂ m⌉`, `σ ← {0,1}^{×(ℓ+k)}`, output `I(σ) mod m` (no loop; for
`m = 0` Lean's `n % 0 = n` applies, outside the source's range).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.2,
Algorithm RN′ (printed as ⸢RN0⸣ in the source).
Catalogue: nt-con-algorithm-rn-bounded-time-almost-uniform-sampling-below-a-bo. -/
def almostUniformBelow (m k : ℕ) : ProbabilisticExecution ℕ :=
  (uniformBits (Nat.clog 2 m + k)).map fun σ => bitStringValue σ % m

end ProbabilisticExecution

namespace ProbabilisticAlgorithm

variable {ι : Type*} {β : Type}

/-- Strict polynomial time: constants `a, b, c` with the running time on every input `x` of size
`n`, for every outcome of the coin flips, at most `a n^b + c` (every execution path of that length
is complete). This is the source's notion only when `A` is the execution family of a RAND-RAM
program and `size` is the input size under
that program's encoding. Without that, no existence statement should be made with it: step counts are
declared and `size` is free, so every function `f` is in strict polynomial time via
`fun x => deterministic 0 (f x)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining strict polynomial time).
Catalogue: nt-def-strict-polynomial-time. -/
def StrictPolynomialTime (size : ι → ℕ) (A : ProbabilisticAlgorithm ι β) : Prop :=
  ∃ a b c : ℕ, ∀ x, (A x).TimeStrictlyBoundedBy (a * size x ^ b + c)

/-- Expected polynomial time: constants `a, b, c` with the expected running time on every input `x`
of size `n` at most `a n^b + c`. This is the sources' notion (Lenstra's notion of expected
polynomial running time, with `size` the bit length) only when `A` is the execution family of a
RAND-RAM program and `size` is the input size under that program's encoding. Until then no
existence statement should be made with it: step counts are declared and `size` is free, so every
function `f` is in expected polynomial time via `fun x => deterministic 0 (f x)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §9.1,
unnumbered (prose defining expected polynomial time).
See more: Lenstra, Algorithms in algebraic number theory, §2.1, unnumbered.
Catalogue: nt-def-expected-polynomial-time-probabilistic-algorithm. -/
def ExpectedPolynomialTime (size : ι → ℕ) (A : ProbabilisticAlgorithm ι β) : Prop :=
  ∃ a b c : ℕ, ∀ x, (A x).expectedRunningTime ≤ ((a * size x ^ b + c : ℕ) : ℝ≥0∞)

end ProbabilisticAlgorithm

end Computability
