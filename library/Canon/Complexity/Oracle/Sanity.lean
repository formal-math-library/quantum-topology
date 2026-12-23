import Canon.Complexity.Oracle
import Canon.Complexity.Basic.Sanity
import Canon.Complexity.OracleStep.Sanity
import Canon.Lemmas.Complexity.FactorOracle
import Canon.Lemmas.Complexity.OracleClean
import Canon.Lemmas.Complexity.OracleComp
import Canon.Lemmas.Complexity.OracleHead
import Canon.Lemmas.Complexity.OracleRestart
import Canon.Lemmas.Complexity.OracleRun
import Canon.Lemmas.Complexity.OracleTag
import Canon.Lemmas.Complexity.OracleTwice
import Canon.Lemmas.Polynomial.EvalLtTwoPow
import Canon.Lemmas.TM2.BinaryMul
import Canon.Lemmas.TM2.Countable
import Mathlib.Tactic

/-!
# Tests for polynomial-time Turing reductions

For reductions between search problems on words (`Complexity.PolyTimeTuringReducibleRel`):
solutions of a reducible problem are polynomially short, so a problem with exponentially long
solutions reduces to nothing; reductions pass to larger oracle problems and to smaller problems;
a reduction to a problem without instances is a polynomial-time algorithm; a reduction to a total
problem is a machine that works with every total oracle choosing solutions; a machine that
never asks a word outside the domain of its oracle, run by `Complexity.strictOracleStep`, is a
reduction; a problem reduces to every problem that contains a tagged copy of it, in particular
to itself, when its solutions are polynomially short; the answers of the oracle may be of any
length: the problem of giving a word with a prescribed first letter reduces to itself, and so does
the problem of writing this letter behind the instance, which for some choice of the letters is not
solved without oracle; a problem solved in polynomial time without oracle reduces to every problem;
reductions compose through total problems.

For `Complexity.PolyTimeTuringReducible`, the reductions between function problems: the link
with the search problems of finding the value of an instance from its code; oracles exist, and
are the subroutines that are right on every code when codes determine values; the values of a
reducible problem are polynomially long and determined by the codes, so the problem with
exponentially long values reduces to nothing; reductions pass to larger oracle problems and to
smaller problems; a reduction to a problem without instances puts the problem in FP; functions
in FP reduce to everything; a problem reduces to itself; the mirror image reduces to the mirror
image of words with a first letter `true`; checking a factorisation reduces to multiplication,
with one query; a function applied twice reduces to the function, with two queries, and so the
fourth power of a number reduces to squaring; reductions compose, and FP is closed under them,
when every word is a code of the problem in the middle; the requirement that the other stacks be
empty at the end costs nothing, also when the answers are long.
-/

namespace Complexity

open Turing StateTransition

section Properties

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type}

/-- Every search problem has a solver: a function that returns a solution on each instance that
has one. -/
theorem exists_solver (R : List Γ₂ → List Γ₂' → Prop) :
    ∃ O : List Γ₂ → Option (List Γ₂'), ∀ w, (∃ u, R w u) → ∃ u, O w = some u ∧ R w u := by
  classical
  refine ⟨fun w => if h : ∃ u, R w u then some h.choose else none, fun w h => ?_⟩
  exact ⟨h.choose, by simp [h], h.choose_spec⟩

/-- The instances of a reducible problem are words over a finite alphabet. -/
theorem PolyTimeTuringReducibleRel.finite_input {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R) : Finite Γ₁ := by
  obtain ⟨tm, kq, ka, qs, as, e₀, -⟩ := h
  have := tm.Γk₀Fin
  exact Finite.of_equiv _ e₀

/-- The answers of the oracle problem of a reduction are words over a finite alphabet: a machine
reads a letter of an answer through a finite table. -/
theorem PolyTimeTuringReducibleRel.finite_answer {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R) : Finite Γ₂' := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, -, hfin, -⟩ := h
  exact hfin

/-- Solutions found by a reduction are polynomially short, whatever the oracle problem: the
answers of the oracle have to be moved to the output letter by letter. -/
theorem PolyTimeTuringReducibleRel.exists_short_solution {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R) :
    ∃ b : Polynomial ℕ, ∀ w, (∃ v, S w v) → ∃ v, S w v ∧ v.length ≤ b.eval w.length := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨-, -, -, -, hka, -⟩, -, hrun⟩ := h
  obtain ⟨O, hO⟩ := exists_solver R
  refine ⟨Polynomial.X + Polynomial.C (TM2.opsBound tm) * p, fun w hw => ?_⟩
  obtain ⟨c, -, hv, ⟨hev⟩⟩ := hrun O hO w hw
  refine ⟨_, hv, ?_⟩
  have h1 := length_le_of_stepsTo_oracleStep tm kq ka qs as _ (n := hev.steps) hev.evals_in_steps
    hka.symm
  have h0 : ((initList tm (w.map e₀.symm)).stk tm.k₁).length ≤ w.length := by
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  have h2 : TM2.opsBound tm * hev.steps ≤ TM2.opsBound tm * p.eval w.length :=
    Nat.mul_le_mul_left _ hev.steps_le_m
  simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

/-- The problem of writing a word of length `2 ^ n` on an input of length `n` is not reducible
to any problem: no oracle helps to write an exponentially long output. -/
theorem not_polyTimeTuringReducibleRel_exponential (R : List Γ₂ → List Γ₂' → Prop) :
    ¬ PolyTimeTuringReducibleRel (fun w v : List Bool => v.length = 2 ^ w.length) R := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_short_solution
  obtain ⟨n, hn⟩ := Polynomial.exists_eval_lt_two_pow b
  obtain ⟨v, hv, hv'⟩ := hb (List.replicate n true) ⟨List.replicate (2 ^ n) true, by simp⟩
  simp only [List.length_replicate] at hv hv'
  omega

/-- A reduction to a subproblem is a reduction to the problem: if every instance of `R'` is an
instance of `R`, and on the instances of `R'` every solution for `R` is one for `R'`, then
whatever reduces to `R'` reduces to `R`. -/
theorem PolyTimeTuringReducibleRel.of_subproblem {S : List Γ₁ → List Γ₁' → Prop}
    {R R' : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R')
    (h₁ : ∀ w u, R' w u → ∃ u', R w u') (h₂ : ∀ w u u', R' w u' → R w u → R' w u) :
    PolyTimeTuringReducibleRel S R := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO => hrun O fun w ⟨u', hu'⟩ => ?_⟩
  obtain ⟨u, hu, hRu⟩ := hO w (h₁ w u' hu')
  exact ⟨u, hu, h₂ w u u' hu' hRu⟩

/-- Restricting the oracle problem to a set of instances makes reductions harder: whatever
reduces to the restriction of `R` to `D` reduces to `R`. -/
theorem PolyTimeTuringReducibleRel.of_restrict {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (D : Set (List Γ₂))
    (h : PolyTimeTuringReducibleRel S fun w u => w ∈ D ∧ R w u) : PolyTimeTuringReducibleRel S R :=
  h.of_subproblem (fun _ u hu => ⟨u, hu.2⟩) fun _ _ _ hu' hu => ⟨hu'.1, hu⟩

/-- A reducible problem stays reducible when instances are removed: if every instance of `S'`
is an instance of `S`, and on the instances of `S'` every solution for `S` is one for `S'`, then
`S'` reduces to whatever `S` reduces to. -/
theorem PolyTimeTuringReducibleRel.to_subproblem {S S' : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R)
    (h₁ : ∀ w v, S' w v → ∃ v', S w v') (h₂ : ∀ w v v', S' w v' → S w v → S' w v) :
    PolyTimeTuringReducibleRel S' R := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO w ⟨v', hv'⟩ => ?_⟩
  obtain ⟨c, hc, hv, hev⟩ := hrun O hO w (h₁ w v' hv')
  exact ⟨c, hc, h₂ w _ v' hv' hv, hev⟩

/-- A reduction to a problem without instances cannot use its oracle: the reduced problem is
solved in polynomial time by a machine without oracle. The oracle that answers nothing is a
solver of such a problem, and with it every step of the machine is an ordinary one; at the end the
machine without oracle empties the stacks. -/
theorem PolyTimeTuringReducibleRel.exists_machine_of_no_instance {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (h : PolyTimeTuringReducibleRel S R) (hR : ∀ w u, ¬ R w u) :
    ∃ (M : TM2ComputableAux Γ₁ Γ₁') (p : Polynomial ℕ),
      ∀ w, (∃ v, S w v) → ∃ v, S w v ∧ OutputsWithin M w v (p.eval w.length) := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨hqa, -, hq₁, -, ha₁, hne⟩, -, hrun⟩ := h
  refine ⟨⟨cleanMachine tm kq qs [], e₀, e₁⟩,
    p + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound tm) * p) + 4, fun w hw => ?_⟩
  obtain ⟨c, hc, hv, hev⟩ := hrun (fun _ => none) (fun w ⟨u, hu⟩ => (hR w u hu).elim) w hw
  obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1 hev
  obtain ⟨m, hm, hclean⟩ := cleanMachine_step_stepsTo tm kq ka qs as hne hq₁ ha₁ hqa
    (stepsTo_step_of_stepsTo_oracleStep_none tm kq ka qs as hsteps) hc
  refine ⟨_, hv, FinTM2.nonempty_outputsInTime_iff.2 ⟨m, ?_, ?_⟩⟩
  · have := Nat.mul_le_mul_left (TM2.opsBound tm) hn
    simp only [List.length_map, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat] at hm ⊢
    omega
  · have e : ((c.stk tm.k₁).map e₁).map e₁.invFun = c.stk tm.k₁ := by
      simp [List.map_map, Function.comp_def]
    exact e.symm ▸ hclean

/-- Link with the usual Turing reductions: for a total search problem `R`, where every word has a
solution, a reduction to `R` is an oracle machine that works with every total function choosing
a solution of each word as its oracle: the solvers of `R` are these functions, and no query is
left unanswered. -/
theorem polyTimeTuringReducibleRel_iff_of_total {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} (hR : ∀ w, ∃ u, R w u) :
    PolyTimeTuringReducibleRel S R ↔
      ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
        (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ),
        (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧ Finite Γ₂' ∧
        ∀ O : List Γ₂ → List Γ₂', (∀ w, R w (O w)) →
          ∀ w, (∃ v, S w v) → ∃ c : tm.Cfg, c.l = none ∧ S w ((c.stk tm.k₁).map e₁) ∧
            Nonempty (EvalsToInTime
              (oracleStep tm kq ka qs as fun x => some ((O (x.map e₂)).map e₃.symm))
              (initList tm (w.map e₀.symm)) (some c) (p.eval w.length)) := by
  constructor
  · rintro ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hne, hfin, h⟩
    exact ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hne, hfin, fun O hO w hw =>
      h (fun w => some (O w)) (fun w _ => ⟨O w, rfl, hO w⟩) w hw⟩
  · rintro ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hne, hfin, h⟩
    refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hne, hfin, fun O hO w hw => ?_⟩
    have total : ∀ x, ∃ u, O x = some u ∧ R x u := fun x => hO x (hR x)
    choose O' hO' hR' using total
    obtain rfl : O = fun x => some (O' x) := funext hO'
    exact h O' hR' w hw

/-- A sufficient condition: a machine that never asks a word outside the domain of its oracle.
If the machine, run by `Complexity.strictOracleStep`, for which a query that the oracle does not
answer blocks the run, halts in polynomial time with a solution whatever solver of `R` is its
oracle, then it is a reduction of `S` to `R`: a halting run meets no unanswered query, and is
a run of `Complexity.oracleStep`. -/
theorem polyTimeTuringReducibleRel_of_strict {S : List Γ₁ → List Γ₁' → Prop}
    {R : List Γ₂ → List Γ₂' → Prop} [Finite Γ₂'] (tm : FinTM2) (kq ka : tm.K)
    (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁) (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂)
    (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ)
    (hk : kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as)
    (h : ∀ O : List Γ₂ → Option (List Γ₂'), (∀ w, (∃ u, R w u) → ∃ u, O w = some u ∧ R w u) →
      ∀ w, (∃ v, S w v) → ∃ c : tm.Cfg, c.l = none ∧ S w ((c.stk tm.k₁).map e₁) ∧
        Nonempty (EvalsToInTime
          (strictOracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm))
          (initList tm (w.map e₀.symm)) (some c) (p.eval w.length))) :
    PolyTimeTuringReducibleRel S R := by
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, inferInstance, fun O hO w hw => ?_⟩
  obtain ⟨c, hc, hv, hrun⟩ := h O hO w hw
  obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1 hrun
  exact ⟨c, hc, hv, nonempty_evalsToInTime_iff.2
    ⟨n, hn, stepsTo_oracleStep_of_stepsTo_strictOracleStep tm kq ka qs as hsteps hc⟩⟩

end Properties

section Examples

variable {Γ Δ Γ' : Type} [Finite Γ] [Finite Δ] [Finite Γ'] [Nonempty Δ] [Nonempty Γ']

/-- A problem reduces to every problem that contains a tagged copy of it with polynomially short
solutions: if the instance `c ++ w.map ι` of `R` has a solution whenever the instance `w` of `S`
has one, and every solution of the former is a solution of the latter of length at most
`b w.length`, then `S` is reducible to `R`. The machine writes the tagged word on its query
stack, asks once and copies the answer to its output. -/
theorem polyTimeTuringReducibleRel_of_tag (ι : Γ → Δ) (c : List Δ) {S : List Γ → List Γ' → Prop}
    {R : List Δ → List Γ' → Prop} (b : Polynomial ℕ)
    (h₁ : ∀ w, (∃ v, S w v) → ∃ u, R (c ++ w.map ι) u)
    (h₂ : ∀ w u, (∃ v, S w v) → R (c ++ w.map ι) u → S w u ∧ u.length ≤ b.eval w.length) :
    PolyTimeTuringReducibleRel S R := by
  cases nonempty_fintype Γ
  cases nonempty_fintype Δ
  cases nonempty_fintype Γ'
  inhabit Δ
  inhabit Γ'
  refine ⟨tagMachine ι c default default, TagStack.query, TagStack.answer, TagLabel.ask, TagLabel.fetch,
    Equiv.refl Γ, Equiv.refl Γ', Equiv.refl Δ, Equiv.refl Γ',
    2 * Polynomial.X + 2 * b + 5,
    (by decide : TagStack.query ≠ TagStack.answer ∧ TagStack.query ≠ TagStack.input ∧
      TagStack.query ≠ TagStack.output ∧ TagStack.answer ≠ TagStack.input ∧
      TagStack.answer ≠ TagStack.output ∧ TagLabel.ask ≠ TagLabel.fetch), inferInstance, fun O hO w hw => ?_⟩
  obtain ⟨u, hu, hRu⟩ := hO _ (h₁ w hw)
  obtain ⟨hS, hlen⟩ := h₂ w u hw hRu
  refine ⟨haltList (tagMachine ι c default default) (u.map (Equiv.refl Γ').symm), rfl, ?_, ?_⟩
  · rw [FinTM2.haltList_stk_k₁]
    exact ((List.map_id _).trans (List.map_id _)).symm ▸ hS
  have hrun := tagMachine_stepsTo ι c default default
    (fun x => (O (x.map (Equiv.refl Δ))).map (List.map (Equiv.refl Γ').symm)) w (u := u)
    (by simp [hu])
  have e₀ : List.map (⇑(Equiv.refl Γ).symm) w = w := List.map_id w
  have e₁ : List.map (⇑(Equiv.refl Γ').symm) u = u := List.map_id u
  refine nonempty_evalsToInTime_iff.2 ⟨2 * w.length + 2 * u.length + 5, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  · exact (congrArg₂ (StepsTo _ _) (congrArg (initList (tagMachine ι c default default)) e₀)
      (congrArg (haltList (tagMachine ι c default default)) e₁)).mpr hrun

/-- Reducibility is reflexive on problems with polynomially short solutions: the machine passes
its input to the oracle and copies the answer. -/
theorem polyTimeTuringReducibleRel_refl [Nonempty Γ] (R : List Γ → List Γ' → Prop)
    (b : Polynomial ℕ) (hb : ∀ w u, R w u → u.length ≤ b.eval w.length) :
    PolyTimeTuringReducibleRel R R := by
  refine polyTimeTuringReducibleRel_of_tag id [] b (fun w hw => by simpa using hw)
    fun w u _ hu => ?_
  have hu' : R w u := by simpa using hu
  exact ⟨hu', hb w u hu'⟩

/-- The problem `S` reduces to the problem `R` on the same instances when the first letter of each
solution of `R` gives a solution of `S`: either the letter itself, or the instance followed by it.
Solutions of `R` may be of any length: the machine `Complexity.headMachine` asks for its input,
takes the first letter of the answer and leaves the rest where it is. -/
theorem polyTimeTuringReducibleRel_of_head (keep : Bool) {S R : List Γ → List Γ → Prop}
    (h₁ : ∀ w, (∃ v, S w v) → ∃ u, R w u)
    (h₂ : ∀ w u, (∃ v, S w v) → R w u →
      ∃ g u', u = g :: u' ∧ S w (if keep then w ++ [g] else [g])) [Nonempty Γ] :
    PolyTimeTuringReducibleRel S R := by
  cases nonempty_fintype Γ
  inhabit Γ
  refine ⟨headMachine keep (default : Γ), HeadStack.query, HeadStack.answer, HeadLabel.ask,
    HeadLabel.read, Equiv.refl Γ, Equiv.refl Γ, Equiv.refl Γ, Equiv.refl Γ, 3 * Polynomial.X + 5,
    (by decide : HeadStack.query ≠ HeadStack.answer ∧ HeadStack.query ≠ HeadStack.input ∧
      HeadStack.query ≠ HeadStack.output ∧ HeadStack.answer ≠ HeadStack.input ∧
      HeadStack.answer ≠ HeadStack.output ∧ HeadLabel.ask ≠ HeadLabel.read), inferInstance,
    fun O hO w hw => ?_⟩
  obtain ⟨u, hu, hRu⟩ := hO w (h₁ w hw)
  obtain ⟨g, u', rfl, hS⟩ := h₂ w u hw hRu
  obtain ⟨m, c, hm, hc, hout, hrun⟩ := headMachine_stepsTo keep (default : Γ)
    (fun x => (O (x.map (Equiv.refl Γ))).map (List.map (Equiv.refl Γ).symm)) w (g := g) (u := u')
    (by simp [hu])
  refine ⟨c, hc, ?_, nonempty_evalsToInTime_iff.2 ⟨m, ?_, ?_⟩⟩
  · exact ((List.map_id _).trans hout).symm ▸ hS
  · simpa using hm
  · exact (congrArg (fun w => StepsTo _ m (initList (headMachine keep (default : Γ)) w) c)
      (List.map_id w)).mpr hrun

/-- Example with solutions of unbounded length: the problem of giving a word that begins with the
letter `f w` reduces to itself, whatever the function `f` is. -/
theorem polyTimeTuringReducibleRel_head?_self (f : List Γ → Γ) :
    PolyTimeTuringReducibleRel (fun w v => v.head? = some (f w))
      (fun w v => v.head? = some (f w)) := by
  have : Nonempty Γ := ⟨f []⟩
  refine polyTimeTuringReducibleRel_of_head false (fun w hw => hw) fun w u _ hu => ?_
  obtain ⟨u', rfl⟩ := List.head?_eq_some_iff.1 hu
  exact ⟨f w, u', rfl, rfl⟩

/-- Example with a single solution, found from an answer of unbounded length: the problem of writing
the letter `f w` behind the instance `w` reduces to the problem of giving a word that begins with
`f w`. -/
theorem polyTimeTuringReducibleRel_append_head? (f : List Γ → Γ) :
    PolyTimeTuringReducibleRel (fun w v => v = w ++ [f w]) (fun w v => v.head? = some (f w)) := by
  have : Nonempty Γ := ⟨f []⟩
  refine polyTimeTuringReducibleRel_of_head true (fun w _ => ⟨[f w], rfl⟩) fun w u _ hu => ?_
  obtain ⟨u', rfl⟩ := List.head?_eq_some_iff.1 hu
  exact ⟨f w, u', rfl, rfl⟩

/-- In the last example the oracle is needed: for some truth-valued function `f` on words the
problem does not reduce to the problem without instances, as machines compute countably many
functions only. -/
theorem exists_not_polyTimeTuringReducibleRel_append :
    ∃ f : List Bool → Bool, ¬ PolyTimeTuringReducibleRel (fun w v => v = w ++ [f w])
      (fun (_ : List Bool) (_ : List Bool) => False) := by
  by_contra! h
  have hcount := TM2ComputableAux.countable_computed (Γ₀ := Bool) (Γ₁ := Bool)
    (fun w : List Bool => w) (fun v : List Bool => v) Function.injective_id
  have hinj : Function.Injective fun (f : List Bool → Bool) (w : List Bool) => w ++ [f w] :=
    fun f g e => funext fun w => by simpa using congrFun e w
  have huniv : (Set.univ : Set (List Bool → Bool)).Countable := by
    refine (hcount.preimage hinj).mono fun f _ => ?_
    obtain ⟨M, p, hM⟩ := (h f).exists_machine_of_no_instance fun _ _ h => h
    refine ⟨M, fun w => ?_⟩
    obtain ⟨v, rfl, hv⟩ := hM w ⟨_, rfl⟩
    exact ⟨_, hv⟩
  have : Countable (List Bool → Bool) := Set.countable_univ_iff.1 huniv
  have hinj' : Function.Injective fun (s : ℕ → Bool) (w : List Bool) => s w.length :=
    fun s t e => funext fun n => by simpa using congrFun e (List.replicate n true)
  have : Countable (ℕ → Bool) := hinj'.countable
  obtain ⟨G, hG⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hG fun m => !G m m
  simpa using congrFun hn n

/-- A machine without oracle is an oracle machine that never asks: it gets two idle stacks for
queries and answers. -/
theorem exists_oracleMachine_of_outputsWithin {Γ₁ Γ₁' : Type} (Γ₂ Γ₂' : Type)
    (M : TM2ComputableAux Γ₁ Γ₁') :
    ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
      (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂'),
      (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧
      ∀ (O : List Γ₂ → Option (List Γ₂')) (w : List Γ₁) (v : List Γ₁') (t : ℕ),
        OutputsWithin M w v t → Nonempty (EvalsToInTime
          (oracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm))
          (initList tm (w.map e₀.symm)) (some (haltList tm (v.map e₁.symm))) t) := by
  let tm := M.tm.addStacks fun b : Bool => cond b Γ₂' Γ₂
  refine ⟨tm.twoStateQuery fun _ => false, Sum.inl (Sum.inr false), Sum.inl (Sum.inr true),
    Sum.inr true, Sum.inr false, M.inputAlphabet, M.outputAlphabet, Equiv.refl _, Equiv.refl _,
    ⟨fun h => Bool.false_ne_true (Sum.inr.inj (Sum.inl.inj h)),
      fun h => Sum.inr_ne_inl (Sum.inl.inj h), fun h => Sum.inr_ne_inl (Sum.inl.inj h),
      fun h => Sum.inr_ne_inl (Sum.inl.inj h), fun h => Sum.inr_ne_inl (Sum.inl.inj h), by simp⟩,
    fun O w v t hout => ?_⟩
  obtain ⟨n, hn, hrun⟩ := FinTM2.nonempty_outputsInTime_iff.1 hout
  refine nonempty_evalsToInTime_iff.2 ⟨n, hn, ?_⟩
  rw [FinTM2.initList_twoStateQuery, FinTM2.haltList_twoStateQuery]
  exact stepsTo_twoStateQuery tm _ _ _ (FinTM2.addStacks_stepsTo M.tm _ hrun)

/-- A problem that a machine without oracle solves in polynomial time is reducible to every
problem: the machine never asks. -/
theorem polyTimeTuringReducibleRel_of_outputsWithin {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Finite Γ₂']
    {S : List Γ₁ → List Γ₁' → Prop} (R : List Γ₂ → List Γ₂' → Prop)
    (M : TM2ComputableAux Γ₁ Γ₁') (p : Polynomial ℕ)
    (h : ∀ w, (∃ v, S w v) → ∃ v, S w v ∧ OutputsWithin M w v (p.eval w.length)) :
    PolyTimeTuringReducibleRel S R := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, hk, hrun⟩ :=
    exists_oracleMachine_of_outputsWithin Γ₂ Γ₂' M
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, inferInstance, fun O _ w hw => ?_⟩
  obtain ⟨v, hv, hout⟩ := h w hw
  refine ⟨haltList tm (v.map e₁.symm), rfl, ?_, hrun O w v _ hout⟩
  rw [FinTM2.haltList_stk_k₁]
  simpa [List.map_map, Function.comp_def] using hv

/-- The values of a function in FP, on codes of instances, are found by a reduction to any
problem whatever: the oracle is not needed. -/
theorem polyTimeTuringReducibleRel_of_inFP {α β Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Finite Γ₂']
    (R : List Γ₂ → List Γ₂' → Prop) {enc : α → List Γ₁} {out : β → List Γ₁'} {f : α → β}
    (h : InFP enc out f) :
    PolyTimeTuringReducibleRel (fun w v => ∃ a, enc a = w ∧ out (f a) = v) R := by
  obtain ⟨-, -, M, p, hM⟩ := h
  refine polyTimeTuringReducibleRel_of_outputsWithin R M p fun w hw => ?_
  obtain ⟨v, a, rfl, rfl⟩ := hw
  exact ⟨out (f a), ⟨a, rfl, rfl⟩, hM a⟩

end Examples

section Transitivity

/-- Reductions compose behind a machine that asks only instances. If a machine, run by
`Complexity.strictOracleStep` (a query that the oracle does not answer blocks the run), solves
`S` in polynomial time whatever solver of `R` is its oracle, and `R` is reducible to `T`, then
`S` is reducible to `T`: the machine calls the machine of the reduction of `R` as a subroutine
wherever it asks its oracle. It asks instances of `R` that have a solution only, and on these
the subroutine halts. -/
theorem PolyTimeTuringReducibleRel.comp_strict {Γ₁ Γ₁' Γ₂ Γ₂' Γ₃ Γ₃' : Type}
    {S : List Γ₁ → List Γ₁' → Prop} {R : List Γ₂ → List Γ₂' → Prop}
    {T : List Γ₃ → List Γ₃' → Prop} [Finite Γ₂'] (tm₁ : FinTM2) (kq₁ ka₁ : tm₁.K)
    (qs₁ as₁ : tm₁.Λ) (e₀ : tm₁.Γ tm₁.k₀ ≃ Γ₁) (e₁ : tm₁.Γ tm₁.k₁ ≃ Γ₁')
    (e₂ : tm₁.Γ kq₁ ≃ Γ₂) (e₃ : tm₁.Γ ka₁ ≃ Γ₂') (p₁ : Polynomial ℕ) (hqa₁ : kq₁ ≠ ka₁)
    (H₁ : ∀ O : List Γ₂ → Option (List Γ₂'), (∀ w, (∃ u, R w u) → ∃ u, O w = some u ∧ R w u) →
      ∀ w, (∃ v, S w v) → ∃ c : tm₁.Cfg, c.l = none ∧ S w ((c.stk tm₁.k₁).map e₁) ∧
        Nonempty (EvalsToInTime
          (strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁ fun x => (O (x.map e₂)).map (List.map e₃.symm))
          (initList tm₁ (w.map e₀.symm)) (some c) (p₁.eval w.length)))
    (h₂ : PolyTimeTuringReducibleRel R T) : PolyTimeTuringReducibleRel S T := by
  classical
  obtain ⟨tm₂, kq₂, ka₂, qs₂, as₂, f₀, f₁, f₂, f₃, p₂, ⟨hqa₂, -, -, hka₂₀, hka₂, -⟩, hfin₂, H₂⟩ :=
    h₂
  have : Finite (tm₁.Γ ka₁) := Finite.of_equiv _ e₃.symm
  let _ : Fintype (tm₁.Γ ka₁) := Fintype.ofFinite _
  -- the second machine, made so that it can be called again and again
  let tm := restartMachine tm₂ ka₂ as₂
  let qmap : tm₁.Γ kq₁ → tm.Γ tm.k₀ := fun γ => f₀.symm (e₂ γ)
  let amap : tm.Γ tm.k₁ → tm₁.Γ ka₁ := fun γ => e₃.symm (f₁ γ)
  let Lp : Polynomial ℕ := Polynomial.X + Polynomial.C (TM2.opsBound tm₁) * p₁
  let q₂ : Polynomial ℕ := 2 * p₂ + (Polynomial.X + Polynomial.C (TM2.opsBound tm₂) * p₂) + 1
  refine ⟨compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm qmap amap, Sum.inr (Sum.inl (Sum.inl kq₂)),
    Sum.inr (Sum.inl (Sum.inl ka₂)), Sum.inr (Sum.inl (Sum.inl qs₂)),
    Sum.inr (Sum.inl (Sum.inr CleanLabel.drain)), e₀, e₁, f₂, f₃,
    p₁ * (3 * Lp + 3 * (Lp + Polynomial.C (TM2.opsBound tm) * q₂.comp Lp) + q₂.comp Lp + 6),
    ⟨fun h => hqa₂ (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))), Sum.inr_ne_inl, Sum.inr_ne_inl,
      Sum.inr_ne_inl, Sum.inr_ne_inl, fun h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h))⟩,
    hfin₂, fun O hO w hw => ?_⟩
  -- the solver of `R` that the second machine computes
  have hsol : ∀ x, (∃ u, R x u) → ∃ c : tm₂.Cfg, c.l = none ∧ R x ((c.stk tm₂.k₁).map f₁) ∧
      Nonempty (EvalsToInTime
        (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ fun y => (O (y.map f₂)).map (List.map f₃.symm))
        (initList tm₂ (x.map f₀.symm)) (some c) (p₂.eval x.length)) := H₂ O hO
  let OR : List Γ₂ → Option (List Γ₂') := fun x =>
    if h : ∃ u, R x u then some (((hsol x h).choose.stk tm₂.k₁).map f₁) else none
  have hOR : ∀ x, (∃ u, R x u) → ∃ u, OR x = some u ∧ R x u := fun x h =>
    ⟨_, dif_pos h, (hsol x h).choose_spec.2.1⟩
  obtain ⟨c, hc, hv, hrun⟩ := H₁ OR hOR w hw
  obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1 hrun
  -- the answers of the virtual oracle are computed by the second machine, whatever the call before
  -- has left on its answer stack
  have hans : ∀ (x : List (tm₁.Γ kq₁)) (u : List (tm₁.Γ ka₁)),
      (OR (x.map e₂)).map (List.map e₃.symm) = some u →
      ∀ J : List (tm.Γ (Sum.inl ka₂)), True →
      ∃ (u₂ : List (tm.Γ tm.k₁)) (n₂ : ℕ) (J' : List (tm.Γ (Sum.inl ka₂))), True ∧
        u₂.map amap = u ∧ n₂ ≤ q₂.eval x.length ∧
        StepsTo (oracleStep tm (Sum.inl kq₂) (Sum.inl ka₂) (Sum.inl qs₂) (Sum.inr CleanLabel.drain)
          fun y => (O (y.map f₂)).map (List.map f₃.symm)) n₂
          (callCfg tm (Sum.inl ka₂) J (x.map qmap)) (returnCfg tm (Sum.inl ka₂) J' u₂) := by
    intro x u hu J _
    by_cases hx : ∃ u', R (x.map e₂) u'
    · have e : OR (x.map e₂) = some (((hsol _ hx).choose.stk tm₂.k₁).map f₁) := dif_pos hx
      rw [e, Option.map_some] at hu
      obtain rfl := Option.some.inj hu
      obtain ⟨hc₂, -, hev₂⟩ := (hsol _ hx).choose_spec
      obtain ⟨n₂, hn₂, hsteps₂⟩ := nonempty_evalsToInTime_iff.1 hev₂
      obtain ⟨m, J', hm, hrun₂⟩ := restartMachine_stepsTo tm₂ kq₂ ka₂ qs₂ as₂ _ hqa₂ hka₂₀ hka₂
        hsteps₂ hc₂ J
      refine ⟨(hsol _ hx).choose.stk tm₂.k₁, m, J', trivial, ?_, hm.trans ?_, ?_⟩
      · exact (List.map_map).symm
      · have := Nat.mul_le_mul_left (TM2.opsBound tm₂) hn₂
        simp only [q₂, List.length_map, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
          at hn₂ this ⊢
        omega
      · have e' : (x.map e₂).map f₀.symm = x.map qmap := List.map_map
        exact e' ▸ hrun₂
    · have e : OR (x.map e₂) = none := dif_neg hx
      rw [e] at hu
      cases hu
  obtain ⟨N, J, -, hN, hcomp⟩ := compMachine_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm (Sum.inl kq₂)
    (Sum.inl ka₂) (Sum.inl qs₂) (Sum.inr CleanLabel.drain) qmap amap
    (fun y => (O (y.map f₂)).map (List.map f₃.symm)) hqa₁ (fun h => hka₂₀ (Sum.inl.inj h))
    (fun h => hka₂ (Sum.inl.inj h)) q₂.eval_mono_nat (P := fun _ => True) hans trivial hsteps
  refine ⟨_, ?_, ?_, nonempty_evalsToInTime_iff.2 ⟨N, hN.trans ?_, hcomp⟩⟩
  · exact congrArg (Option.map Sum.inl) hc
  · exact hv
  -- the time bound is a polynomial in the length of the input
  have hL : w.length + TM2.opsBound tm₁ * n ≤ Lp.eval w.length := by
    simp only [Lp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
  have hp := q₂.eval_mono_nat hL
  have hp' := Nat.mul_le_mul_left (TM2.opsBound tm) hp
  simp only [List.length_map, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_ofNat] at hp hp' ⊢
  refine Nat.mul_le_mul hn ?_
  omega

/-- Polynomial-time Turing reducibility is transitive through a total problem, one in which
every word has a solution: the machine of the first reduction calls the machine of the second
one as a subroutine wherever it asks its oracle. On a word without solution the subroutine need
not halt, and the first machine may ask such a word; the general case is not claimed here. -/
theorem PolyTimeTuringReducibleRel.trans {Γ₁ Γ₁' Γ₂ Γ₂' Γ₃ Γ₃' : Type}
    {S : List Γ₁ → List Γ₁' → Prop} {R : List Γ₂ → List Γ₂' → Prop}
    {T : List Γ₃ → List Γ₃' → Prop} (hR : ∀ x, ∃ u, R x u)
    (h₁ : PolyTimeTuringReducibleRel S R) (h₂ : PolyTimeTuringReducibleRel R T) :
    PolyTimeTuringReducibleRel S T := by
  obtain ⟨tm₁, kq₁, ka₁, qs₁, as₁, e₀, e₁, e₂, e₃, p₁, ⟨hqa₁, -, -, -, -, -⟩, hfin₁, H₁⟩ := h₁
  refine PolyTimeTuringReducibleRel.comp_strict tm₁ kq₁ ka₁ qs₁ as₁ e₀ e₁ e₂ e₃ p₁ hqa₁
    (fun O hO w hw => ?_) h₂
  -- a solver of a total problem answers every word, so the strict step is the plain one
  have total : ∀ x, ∃ u, O x = some u ∧ R x u := fun x => hO x (hR x)
  choose O' hO' hR' using total
  obtain rfl : O = fun x => some (O' x) := funext hO'
  obtain ⟨c, hc, hv, hrun⟩ := H₁ _ hO w hw
  refine ⟨c, hc, hv, ?_⟩
  rw [show (fun x : List (tm₁.Γ kq₁) => (some (O' (x.map e₂))).map (List.map e₃.symm)) =
    fun x => some ((O' (x.map e₂)).map e₃.symm) from rfl, strictOracleStep_total]
  exact hrun

/-- A problem that reduces to the problem of finding the values of a function in FP, every word
being the code of an instance, is solved in polynomial time without oracle: the reduction calls
the machine of the function. -/
theorem PolyTimeTuringReducibleRel.exists_machine_of_inFP {α β Γ₁ Γ₁' Γ₂ Γ₂' : Type}
    {S : List Γ₁ → List Γ₁' → Prop} {enc : α → List Γ₂} {out : β → List Γ₂'} {f : α → β}
    (h : PolyTimeTuringReducibleRel S fun w u => ∃ a, enc a = w ∧ out (f a) = u)
    (henc : Function.Surjective enc) (hf : InFP enc out f) :
    ∃ (M : TM2ComputableAux Γ₁ Γ₁') (p : Polynomial ℕ),
      ∀ w, (∃ v, S w v) → ∃ v, S w v ∧ OutputsWithin M w v (p.eval w.length) :=
  (h.trans (fun x => (henc x).elim fun a ha => ⟨out (f a), a, ha, rfl⟩)
    (polyTimeTuringReducibleRel_of_inFP
      (fun (_ : List Empty) (_ : List Empty) => False) hf)).exists_machine_of_no_instance
      fun _ _ h => h

end Transitivity

section FunctionProblems

variable {α₁ β₁ α₂ β₂ α₃ β₃ Γ₁ Γ₁' Γ₂ Γ₂' Γ₃ Γ₃' : Type}

/-- Every function problem has an oracle: a partial function that answers the code of each
instance with the word of the value of an instance with that code. -/
theorem exists_oracle (enc : α₂ → List Γ₂) (out : β₂ → List Γ₂') (f : α₂ → β₂) :
    ∃ O : List Γ₂ → Option (List Γ₂'),
      ∀ b, ∃ b', enc b' = enc b ∧ O (enc b) = some (out (f b')) := by
  obtain ⟨O, hO⟩ := exists_solver fun w u => ∃ b, enc b = w ∧ out (f b) = u
  refine ⟨O, fun b => ?_⟩
  obtain ⟨u, hu, b', hb', rfl⟩ := hO (enc b) ⟨_, b, rfl, rfl⟩
  exact ⟨b', hb', hu⟩

/-- When the code of an instance determines the word of its value, in particular when the code
is injective, the oracles of a function problem are the partial functions that answer the code
of each instance with the word of its value. -/
theorem oracle_iff_of_out_eq {enc : α₂ → List Γ₂} {out : β₂ → List Γ₂'} {f : α₂ → β₂}
    (henc : ∀ b b', enc b = enc b' → out (f b) = out (f b')) (O : List Γ₂ → Option (List Γ₂')) :
    (∀ b, ∃ b', enc b' = enc b ∧ O (enc b) = some (out (f b'))) ↔
      ∀ b, O (enc b) = some (out (f b)) := by
  constructor
  · intro h b
    obtain ⟨b', hb', hO⟩ := h b
    rw [hO, henc b' b hb']
  · exact fun h b => ⟨b, rfl, h b⟩

variable {enc₁ : α₁ → List Γ₁} {out₁ : β₁ → List Γ₁'} {f₁ : α₁ → β₁} {enc₂ : α₂ → List Γ₂}
  {out₂ : β₂ → List Γ₂'} {f₂ : α₂ → β₂} {enc₃ : α₃ → List Γ₃} {out₃ : β₃ → List Γ₃'}
  {f₃ : α₃ → β₃}

/-- Property: emptying the stacks at the end costs nothing. When the code of an instance of the
second problem determines the word of its value, the first problem reduces to the second as soon
as an oracle machine halts in polynomial time with the value on its output stack, whatever is
left on the other stacks and in the register. In particular an algorithm that reads one letter of
an answer of exponential length and stops is a reduction: one more query, on a fixed instance,
replaces that answer by a word of fixed length in one step, and every other stack is polynomially
short. -/
theorem polyTimeTuringReducible_iff_halts_with_output
    (henc : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b')) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ ↔
      ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
        (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ),
        (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧ Finite Γ₂' ∧
        ∀ O : List Γ₂ → Option (List Γ₂'),
          (∀ b, ∃ b', enc₂ b' = enc₂ b ∧ O (enc₂ b) = some (out₂ (f₂ b'))) →
          ∀ a, ∃ c : tm.Cfg, c.l = none ∧ (c.stk tm.k₁).map e₁ = out₁ (f₁ a) ∧
            Nonempty (EvalsToInTime
              (oracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm))
              (initList tm ((enc₁ a).map e₀.symm)) (some c) (p.eval (enc₁ a).length)) := by
  constructor
  · rintro ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩
    refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO a =>
      ⟨_, rfl, ?_, hrun O hO a⟩⟩
    rw [FinTM2.haltList_stk_k₁]
    simp [List.map_map, Function.comp_def]
  rintro ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, ⟨hqa, hq₀, hq₁, ha₀, ha₁, hne⟩, hfin, hrun⟩
  have hin : ∀ (a : α₁) (k : tm.K),
      ((initList tm ((enc₁ a).map e₀.symm)).stk k).length ≤ (enc₁ a).length := fun a k => by
    rw [TM2.length_initList_stk]
    split_ifs <;> simp
  by_cases hα : Nonempty α₂
  · obtain ⟨b₀⟩ := hα
    refine ⟨cleanMachine tm kq qs ((enc₂ b₀).map e₂.symm), kq, ka, Sum.inl qs, Sum.inl as, e₀, e₁,
      e₂, e₃, p + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound tm) * p) +
        Polynomial.C ((out₂ (f₂ b₀)).length + 4),
      ⟨hqa, hq₀, hq₁, ha₀, ha₁, fun h => hne (Sum.inl.inj h)⟩, hfin, fun O hO a => ?_⟩
    obtain ⟨c, hc, hout, hev⟩ := hrun O hO a
    obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1 hev
    have hlast : (O (((enc₂ b₀).map e₂.symm).map e₂)).map (List.map e₃.symm) =
        some ((out₂ (f₂ b₀)).map e₃.symm) := by
      have hb := (oracle_iff_of_out_eq henc O).1 hO b₀
      simp [List.map_map, Function.comp_def, hb]
    have hlen : ∀ k, k ≠ ka → (c.stk k).length ≤
        (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length := fun k hk =>
      (length_le_of_stepsTo_oracleStep tm kq ka qs as _ hsteps hk).trans
        (Nat.add_le_add (hin a k) (Nat.mul_le_mul_left _ hn))
    obtain ⟨m, hm, hclean⟩ := cleanMachine_stepsTo tm kq ka qs as
      ((enc₂ b₀).map e₂.symm) (fun x => (O (x.map e₂)).map (List.map e₃.symm)) hne hq₁ ha₁ hsteps hc
      (N := (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length +
        (out₂ (f₂ b₀)).length) fun k hk => by
      simp only [lastStacks, hlast]
      by_cases h : k = ka
      · subst h
        simp
      · rw [Function.update_of_ne h]
        by_cases h' : k = kq
        · subst h'
          simp
        · rw [Function.update_of_ne h']
          exact (hlen k h).trans (Nat.le_add_right _ _)
    have he : c.stk tm.k₁ = (out₁ (f₁ a)).map e₁.symm := by
      simp [← hout, List.map_map, Function.comp_def]
    rw [he] at hclean
    refine nonempty_evalsToInTime_iff.2 ⟨m, ?_, hclean⟩
    have := hlen kq hqa
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  · refine ⟨(cleanMachine tm kq qs []).twoStateQuery fun _ => false, Sum.inl kq, Sum.inl ka,
      Sum.inr true, Sum.inr false, e₀, e₁, e₂, e₃,
      p + 2 * (Polynomial.X + Polynomial.C (TM2.opsBound tm) * p) + 4,
      ⟨fun h => hqa (Sum.inl.inj h), fun h => hq₀ (Sum.inl.inj h), fun h => hq₁ (Sum.inl.inj h),
        fun h => ha₀ (Sum.inl.inj h), fun h => ha₁ (Sum.inl.inj h), by simp⟩, hfin,
      fun O _ a => ?_⟩
    obtain ⟨c, hc, hout, hev⟩ := hrun (fun _ => none) (fun b => absurd ⟨b⟩ hα) a
    obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1 hev
    have hplain : StepsTo tm.step n (initList tm ((enc₁ a).map e₀.symm)) c :=
      stepsTo_step_of_stepsTo_oracleStep_none tm kq ka qs as hsteps
    have hlen : ∀ k, (c.stk k).length ≤
        (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length := fun k => by
      refine le_trans ?_ (Nat.add_le_add (hin a k) (Nat.mul_le_mul_left _ hn))
      by_cases h : k = kq
      · subst h
        exact length_le_of_stepsTo_oracleStep tm k ka qs as (fun _ => none)
          (by rwa [oracleStep_none]) hqa
      · exact length_le_of_stepsTo_oracleStep tm kq kq qs as (fun _ => none)
          (by rwa [oracleStep_none]) h
    obtain ⟨m, hm, hclean⟩ := cleanMachine_stepsTo tm kq ka qs as [] (fun _ => none) hne hq₁ ha₁
      (by rwa [oracleStep_none]) hc
      (N := (enc₁ a).length + TM2.opsBound tm * p.eval (enc₁ a).length) fun k hk => by
      simp only [lastStacks]
      by_cases h : k = kq
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact hlen k
    have he : c.stk tm.k₁ = (out₁ (f₁ a)).map e₁.symm := by
      simp [← hout, List.map_map, Function.comp_def]
    rw [he] at hclean
    refine nonempty_evalsToInTime_iff.2 ⟨m, ?_, ?_⟩
    · have := hlen kq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    · rw [FinTM2.initList_twoStateQuery, FinTM2.haltList_twoStateQuery]
      exact stepsTo_twoStateQuery (cleanMachine tm kq qs []) kq ka _
        (stepsTo_step_of_stepsTo_oracleStep_none (cleanMachine tm kq qs []) kq ka _ _ hclean)

/-- Property: in a reducible problem the code of an instance determines the word of its value,
since the machine is given the code only. -/
theorem PolyTimeTuringReducible.out_eq_of_enc_eq
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) {a a' : α₁} (e : enc₁ a = enc₁ a') :
    out₁ (f₁ a) = out₁ (f₁ a') := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  obtain ⟨O, hO⟩ := exists_oracle enc₂ out₂ f₂
  obtain ⟨n, -, hn⟩ := nonempty_evalsToInTime_iff.1 (hrun O hO a)
  obtain ⟨n', -, hn'⟩ := nonempty_evalsToInTime_iff.1 (hrun O hO a')
  rw [← e] at hn'
  have := (hn.halt_unique rfl hn' rfl).2
  exact List.map_injective_iff.2 e₁.symm.injective (FinTM2.haltList_injective tm this)

/-- A reduction between two function problems is a reduction between the search problems of
finding, from the code of an instance, the word of its value. -/
theorem PolyTimeTuringReducible.rel (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    PolyTimeTuringReducibleRel (fun w v => ∃ a, enc₁ a = w ∧ out₁ (f₁ a) = v)
      (fun w u => ∃ b, enc₂ b = w ∧ out₂ (f₂ b) = u) := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO w hw => ?_⟩
  obtain ⟨v, a, rfl, rfl⟩ := hw
  refine ⟨haltList tm ((out₁ (f₁ a)).map e₁.symm), rfl, ⟨a, rfl, ?_⟩, hrun O (fun b => ?_) a⟩
  · rw [FinTM2.haltList_stk_k₁]
    simp [List.map_map, Function.comp_def]
  · obtain ⟨u, hu, b', hb', rfl⟩ := hO (enc₂ b) ⟨_, b, rfl, rfl⟩
    exact ⟨b', hb', hu⟩

/-- The link with reductions between search problems, when the code of an instance of the second
problem determines the word of its value: a reduction between two function problems
is a reduction between the search problems of finding, from the code of an instance, the word of
its value, together with the fact that the code of an instance of the first problem determines
the word of its value. In a reduction between search problems the machine may leave letters on its
stacks; by `polyTimeTuringReducible_iff_halts_with_output` this makes no difference here. -/
theorem polyTimeTuringReducible_iff_rel
    (henc₂ : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b')) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ ↔
      (∀ a a', enc₁ a = enc₁ a' → out₁ (f₁ a) = out₁ (f₁ a')) ∧
        PolyTimeTuringReducibleRel (fun w v => ∃ a, enc₁ a = w ∧ out₁ (f₁ a) = v)
          (fun w u => ∃ b, enc₂ b = w ∧ out₂ (f₂ b) = u) := by
  refine ⟨fun h => ⟨fun a a' => h.out_eq_of_enc_eq, h.rel⟩, ?_⟩
  rintro ⟨henc, tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩
  refine (polyTimeTuringReducible_iff_halts_with_output henc₂).2
    ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO a => ?_⟩
  obtain ⟨c, hc, ⟨a', ha', hv⟩, hev⟩ := hrun O (fun w hw => by
    obtain ⟨u, b, rfl, rfl⟩ := hw
    obtain ⟨b', hb', hOb⟩ := hO b
    exact ⟨_, hOb, b', hb', rfl⟩) (enc₁ a) ⟨_, a, rfl, rfl⟩
  exact ⟨c, hc, hv.symm.trans (henc a' a ha'), hev⟩

/-- Property: the instances of a reducible problem are written over a finite alphabet. -/
theorem PolyTimeTuringReducible.finite_input
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) : Finite Γ₁ :=
  h.rel.finite_input

/-- Property: the values of the oracle problem of a reduction are written over a finite
alphabet: a machine reads a letter of an answer through a finite table. -/
theorem PolyTimeTuringReducible.finite_answer
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) : Finite Γ₂' :=
  h.rel.finite_answer

/-- Property: the values of a reducible problem are polynomially long, whatever the oracle
problem: the answers of the oracle have to be moved to the output letter by letter. -/
theorem PolyTimeTuringReducible.exists_length_out_le
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    ∃ b : Polynomial ℕ, ∀ a, (out₁ (f₁ a)).length ≤ b.eval (enc₁ a).length := by
  obtain ⟨b, hb⟩ := h.rel.exists_short_solution
  refine ⟨b, fun a => ?_⟩
  obtain ⟨v, ⟨a', ha', rfl⟩, hv⟩ := hb (enc₁ a) ⟨_, a, rfl, rfl⟩
  rw [h.out_eq_of_enc_eq ha'.symm]
  exact hv

/-- Non-example: the problem of writing `2 ^ n` letters on an input of `n` letters reduces to no
problem at all, not even to itself: a reduction runs in polynomial time. -/
theorem not_polyTimeTuringReducible_exponential (enc₂ : α₂ → List Γ₂) (out₂ : β₂ → List Γ₂')
    (f₂ : α₂ → β₂) :
    ¬ PolyTimeTuringReducible (fun w : List Bool => w) (fun v : List Bool => v)
      (fun w => List.replicate (2 ^ w.length) true) enc₂ out₂ f₂ := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_length_out_le
  obtain ⟨n, hn⟩ := b.exists_eval_lt_two_pow
  have := hb (List.replicate n true)
  simp only [List.length_replicate] at this
  omega

/-- Property: a reduction passes to larger oracle problems. If the first problem reduces to the
second problem restricted to the instances `ι b`, and the code of an instance of the second
problem determines the word of its value, then the first problem reduces to the second. -/
theorem PolyTimeTuringReducible.of_subproblem {α₂' : Type} (ι : α₂' → α₂)
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ (fun b => enc₂ (ι b)) out₂ fun b => f₂ (ι b))
    (henc : ∀ b b', enc₂ b = enc₂ b' → out₂ (f₂ b) = out₂ (f₂ b')) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  refine ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO => hrun O fun b => ?_⟩
  obtain ⟨b', hb', hOb⟩ := hO (ι b)
  exact ⟨b, rfl, by rw [hOb, henc b' (ι b) hb']⟩

/-- Property: a reduction passes to smaller problems: the first problem restricted to the
instances `ι a` reduces to whatever the first problem reduces to. -/
theorem PolyTimeTuringReducible.to_subproblem {α₁' : Type} (ι : α₁' → α₁)
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    PolyTimeTuringReducible (fun a => enc₁ (ι a)) out₁ (fun a => f₁ (ι a)) enc₂ out₂ f₂ := by
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, hrun⟩ := h
  exact ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, hfin, fun O hO a => hrun O hO (ι a)⟩

/-- Property: a reduction to a problem without instances is a polynomial-time algorithm: the
oracle that never answers is an oracle for that problem. The codes of the problem are taken
injective, as `Complexity.InFP` asks. -/
theorem PolyTimeTuringReducible.inFP_of_isEmpty [IsEmpty α₂]
    (henc₁ : Function.Injective enc₁) (hout₁ : Function.Injective out₁)
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂) : InFP enc₁ out₁ f₁ := by
  obtain ⟨M, p, hM⟩ := h.rel.exists_machine_of_no_instance fun w u ⟨b, _⟩ => isEmptyElim b
  refine ⟨henc₁, hout₁, M, p, fun a => ?_⟩
  obtain ⟨v, ⟨a', ha', rfl⟩, hv⟩ := hM (enc₁ a) ⟨_, a, rfl, rfl⟩
  rw [h.out_eq_of_enc_eq ha'] at hv
  exact hv

/-- Example: a function in FP reduces to every problem whose values are written over a finite
alphabet: the oracle is not needed. -/
theorem polyTimeTuringReducible_of_inFP [Finite Γ₂'] (enc₂ : α₂ → List Γ₂)
    (out₂ : β₂ → List Γ₂') (f₂ : α₂ → β₂) (h : InFP enc₁ out₁ f₁) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨-, -, M, p, hM⟩ := h
  obtain ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, hk, hrun⟩ :=
    exists_oracleMachine_of_outputsWithin Γ₂ Γ₂' M
  exact ⟨tm, kq, ka, qs, as, e₀, e₁, e₂, e₃, p, hk, inferInstance, fun O _ a =>
    hrun O _ _ _ (hM a)⟩

/-- Example: a problem with polynomially long values, whose codes determine the words of the
values, reduces to itself: the machine passes its input to the oracle and copies the answer. -/
theorem polyTimeTuringReducible_refl [Finite Γ₂] [Finite Γ₂'] [Nonempty Γ₂] [Nonempty Γ₂']
    (enc : α₂ → List Γ₂) (out : β₂ → List Γ₂') (f : α₂ → β₂) (b : Polynomial ℕ)
    (henc : ∀ a a', enc a = enc a' → out (f a) = out (f a'))
    (hb : ∀ a, (out (f a)).length ≤ b.eval (enc a).length) :
    PolyTimeTuringReducible enc out f enc out f := by
  refine (polyTimeTuringReducible_iff_rel henc).2
    ⟨henc, polyTimeTuringReducibleRel_refl _ b ?_⟩
  rintro w u ⟨a, rfl, rfl⟩
  exact hb a

/-- Example with a query that is not the input: the mirror image of a word is found with an
oracle for the mirror images of the words that begin with the letter `true`, by asking for the
word behind one more letter `true`. The oracle is free on every other word, and is asked none. -/
theorem polyTimeTuringReducible_reverse_tail :
    PolyTimeTuringReducible (fun w : List Bool => w) (fun v : List Bool => v) List.reverse
      (fun w : List Bool => true :: w) (fun v : List Bool => v) List.reverse := by
  refine (polyTimeTuringReducible_iff_rel fun b b' e =>
    congrArg List.reverse (List.cons.inj e).2).2 ⟨fun a a' e => congrArg List.reverse e,
    polyTimeTuringReducibleRel_of_tag id [true] Polynomial.X
      (fun w _ => ⟨w.reverse, w, by simp, rfl⟩) fun w u _ hu => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hu
  obtain rfl : b = w := by simpa using hb
  exact ⟨⟨b, rfl, rfl⟩, by simp⟩

/-- Mathlib's code of a pair of binary words: the letters of the first word marked left, then
the letters of the second word marked right. -/
theorem encodingProd_encode_eq (x y : List Bool) :
    (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode (x, y) =
      x.map Sum.inl ++ y.map Sum.inr :=
  rfl

/-- Multiplication of two numbers given by words of binary digits, lowest first, zeros allowed
at the high end (the two words are coded by Mathlib's product code), is in FP, by the school
method. -/
theorem inFP_bitsVal_mul :
    InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      Computability.encodeNat fun p : List Bool × List Bool =>
        TM2.bitsVal p.1 * TM2.bitsVal p.2 := by
  refine ⟨Computability.Encoding.encode_injective _,
    Computability.encodingNatBool.encode_injective, FinTM2.binMulAux,
    (2 * Polynomial.X + 3) ^ 2, fun p => ?_⟩
  have h := FinTM2.binMulAux_outputsInTime p.1 p.2
  rw [← Computability.encodeNat_eq_bits] at h
  refine OutputsWithin.mono h ?_
  rw [encodingProd_encode_eq]
  simp

/-- The machine `Complexity.factorMachine`, with a subroutine for multiplication as its oracle,
checks a factorisation: on the code of `(x, y)` it halts within `4 * n + 7` steps, `n` the length
of the code, with the truth value of the statement that the two numbers whose binary digits,
lowest first, stand at the even and at the odd places of `y` multiply to the number with the
binary numeral `x`, highest digit first. The run is one of `Complexity.strictOracleStep`: the
machine asks one word, the code of the two factors, and the oracle answers it. -/
theorem factorMachine_evalsToInTime (O : List (Bool ⊕ Bool) → Option (List Bool))
    (hO : ∀ p : List Bool × List Bool, ∃ p',
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode p' =
        (Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode p ∧
      O ((Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode p) =
        some (Computability.encodeNat (TM2.bitsVal p'.1 * TM2.bitsVal p'.2)))
    (x y : List Bool) :
    Nonempty (EvalsToInTime
      (strictOracleStep factorMachine FactorStack.query FactorStack.answer FactorLabel.ask FactorLabel.compare
        fun q => (O (q.map (Equiv.refl (Bool ⊕ Bool)))).map (List.map (Equiv.refl Bool).symm))
      (initList factorMachine (((Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode (x, y)).map (Equiv.refl (Bool ⊕ Bool)).symm))
      (some (haltList factorMachine
        ([decide (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y)) = x.reverse)].map
          (Equiv.refl Bool).symm)))
      ((4 * Polynomial.X + 7 : Polynomial ℕ).eval
        ((Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode (x, y)).length)) := by
  obtain ⟨p', hp', hOp⟩ := hO (evens y, odds y)
  obtain rfl := (Computability.encodingProd (Computability.encodingList Bool)
    (Computability.encodingList Bool)).encode_injective hp'
  rw [encodingProd_encode_eq] at hOp
  have hlen : (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y))).length ≤ y.length := by
    rw [Nat.size_eq_bits_len, Nat.size_le, ← length_evens_add_length_odds y, pow_add]
    exact Nat.mul_lt_mul'' (TM2.bitsVal_lt _) (TM2.bitsVal_lt _)
  have hrun := factorMachine_stepsTo
    (fun q => (O (q.map (Equiv.refl (Bool ⊕ Bool)))).map (List.map (Equiv.refl Bool).symm)) x y
    (w := Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y)))
    (by simp [hOp, Computability.encodeNat_eq_bits])
  have e₀ : List.map (⇑(Equiv.refl (Bool ⊕ Bool)).symm)
      ((Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode (x, y)) =
      x.map Sum.inl ++ y.map Sum.inr := List.map_id _
  have e₁ : List.map (⇑(Equiv.refl Bool).symm)
      [decide (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y)) = x.reverse)] =
      [decide (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y)) = x.reverse)] :=
    List.map_id _
  refine nonempty_evalsToInTime_iff.2 ⟨x.length + 2 * y.length +
    max (Nat.bits (TM2.bitsVal (evens y) * TM2.bitsVal (odds y))).length x.length + 7, ?_, ?_⟩
  · rw [encodingProd_encode_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, List.length_append, List.length_map]
    omega
  · exact (congrArg₂ (StepsTo _ _) (congrArg (initList factorMachine) e₀)
      (congrArg (haltList factorMachine) e₁)).mpr hrun

/-- Example: checking a factorisation reduces to multiplication; the oracle is asked a real
question. Whether the two numbers whose binary digits, lowest first, stand at the even and at
the odd places of a word `y` multiply to the number with the binary numeral `x`, highest digit
first, is decided with one call to a subroutine for multiplication. The machine
`Complexity.factorMachine` keeps `x`, sorts the letters of `y` into the two factors, asks for
their product and compares it with `x`. -/
theorem polyTimeTuringReducible_factor_mul :
    PolyTimeTuringReducible
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b])
      (fun xy : List Bool × List Bool =>
        decide (Nat.bits (TM2.bitsVal (evens xy.2) * TM2.bitsVal (odds xy.2)) = xy.1.reverse))
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      Computability.encodeNat
      (fun p : List Bool × List Bool => TM2.bitsVal p.1 * TM2.bitsVal p.2) := by
  refine ⟨factorMachine, FactorStack.query, FactorStack.answer, FactorLabel.ask, FactorLabel.compare,
    Equiv.refl (Bool ⊕ Bool), Equiv.refl Bool, Equiv.refl (Bool ⊕ Bool), Equiv.refl Bool,
    4 * Polynomial.X + 7,
    (by decide : FactorStack.query ≠ FactorStack.answer ∧ FactorStack.query ≠ FactorStack.input ∧
      FactorStack.query ≠ FactorStack.output ∧ FactorStack.answer ≠ FactorStack.input ∧
      FactorStack.answer ≠ FactorStack.output ∧ FactorLabel.ask ≠ FactorLabel.compare), inferInstance, fun O hO xy => ?_⟩
  obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1
    (factorMachine_evalsToInTime O hO xy.1 xy.2)
  exact nonempty_evalsToInTime_iff.2 ⟨n, hn, stepsTo_oracleStep_of_stepsTo_strictOracleStep
    factorMachine FactorStack.query FactorStack.answer FactorLabel.ask FactorLabel.compare hsteps rfl⟩

/-- Example: checking a factorisation is in FP. The machine of
`polyTimeTuringReducible_factor_mul` asks only the code of a pair of words, so it can call the
machine that multiplies in place of its oracle (`PolyTimeTuringReducibleRel.comp_strict`),
although not every word is such a code. -/
theorem inFP_factor :
    InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b])
      (fun xy : List Bool × List Bool =>
        decide (Nat.bits (TM2.bitsVal (evens xy.2) * TM2.bitsVal (odds xy.2)) = xy.1.reverse)) := by
  have hred := PolyTimeTuringReducibleRel.comp_strict
    (S := fun w v => ∃ xy : List Bool × List Bool,
      (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode xy = w ∧
      [decide (Nat.bits (TM2.bitsVal (evens xy.2) * TM2.bitsVal (odds xy.2)) = xy.1.reverse)] = v)
    factorMachine FactorStack.query FactorStack.answer FactorLabel.ask FactorLabel.compare
    (Equiv.refl (Bool ⊕ Bool)) (Equiv.refl Bool) (Equiv.refl (Bool ⊕ Bool)) (Equiv.refl Bool)
    (4 * Polynomial.X + 7) (fun h => FactorStack.noConfusion h) (fun O hO w hw => ?_)
    (polyTimeTuringReducibleRel_of_inFP (fun (_ : List Empty) (_ : List Empty) => False)
      inFP_bitsVal_mul)
  · obtain ⟨M, p, hM⟩ := hred.exists_machine_of_no_instance fun _ _ h => h
    refine ⟨Computability.Encoding.encode_injective _, fun b b' e => by simpa using e, M, p,
      fun xy => ?_⟩
    obtain ⟨v, ⟨xy', hxy', rfl⟩, hv⟩ := hM _ ⟨_, xy, rfl, rfl⟩
    obtain rfl := (Computability.encodingProd (Computability.encodingList Bool)
      (Computability.encodingList Bool)).encode_injective hxy'
    exact hv
  · obtain ⟨v, xy, rfl, rfl⟩ := hw
    refine ⟨haltList factorMachine _, rfl, ⟨xy, rfl, ?_⟩,
      factorMachine_evalsToInTime O (fun p => ?_) xy.1 xy.2⟩
    · rw [FinTM2.haltList_stk_k₁]
      exact (List.map_id _).symm
    · obtain ⟨u, hu, p', hp', rfl⟩ := hO _ ⟨_, p, rfl, rfl⟩
      exact ⟨p', hp', hu⟩

/-- Example with two queries, the second on the answer to the first: a function applied twice
reduces to the function. Here `f` maps a type to itself, instances and values are written by
the same code, the code of an instance determines the code of its value, and the values are
polynomially long. The machine `Complexity.twiceMachine` asks for the value of its input, asks
again for the value of the answer, and outputs the second answer. -/
theorem polyTimeTuringReducible_comp_self [Finite Γ₂] [Nonempty Γ₂] {α : Type}
    (enc : α → List Γ₂) (f : α → α) (b : Polynomial ℕ)
    (henc : ∀ a a', enc a = enc a' → enc (f a) = enc (f a'))
    (hb : ∀ a, (enc (f a)).length ≤ b.eval (enc a).length) :
    PolyTimeTuringReducible enc enc (f ∘ f) enc enc f := by
  cases nonempty_fintype Γ₂
  inhabit Γ₂
  refine ⟨twiceMachine Γ₂ default, TwiceStack.query, TwiceStack.answer, TwiceLabel.ask, TwiceLabel.fetch,
    Equiv.refl Γ₂, Equiv.refl Γ₂, Equiv.refl Γ₂, Equiv.refl Γ₂,
    2 * Polynomial.X + 2 * b + 2 * b.comp b + 8,
    (by decide : TwiceStack.query ≠ TwiceStack.answer ∧ TwiceStack.query ≠ TwiceStack.input ∧
      TwiceStack.query ≠ TwiceStack.output ∧ TwiceStack.answer ≠ TwiceStack.input ∧
      TwiceStack.answer ≠ TwiceStack.output ∧ TwiceLabel.ask ≠ TwiceLabel.fetch), inferInstance, fun O hO a => ?_⟩
  obtain ⟨a₁, ha₁, hO₁⟩ := hO a
  obtain ⟨a₂, ha₂, hO₂⟩ := hO (f a)
  rw [henc _ _ ha₁] at hO₁
  rw [henc _ _ ha₂] at hO₂
  have hrun := twiceMachine_stepsTo (default : Γ₂)
    (fun x => (O (x.map (Equiv.refl Γ₂))).map (List.map (Equiv.refl Γ₂).symm)) (enc a)
    (u := enc (f a)) (u' := enc (f (f a))) (by simp [hO₁]) (by simp [hO₂])
  refine nonempty_evalsToInTime_iff.2 ⟨2 * (enc a).length + 2 * (enc (f a)).length +
    2 * (enc (f (f a))).length + 8, ?_, ?_⟩
  · have h₁ := hb a
    have h₂ := hb (f a)
    have h₃ : b.eval (enc (f a)).length ≤ b.eval (b.eval (enc a).length) := b.eval_mono_nat h₁
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_comp]
    omega
  · exact (congrArg₂ (StepsTo _ _) (congrArg (initList (twiceMachine Γ₂ default)) (List.map_id _))
      (congrArg (haltList (twiceMachine Γ₂ default)) (List.map_id _))).mpr hrun

/-- Example: the fourth power of a number written in binary reduces to squaring, by two
queries: the machine asks for the square of the number and then for the square of the answer. -/
theorem polyTimeTuringReducible_pow_four_sq :
    PolyTimeTuringReducible Computability.encodeNat Computability.encodeNat (fun n : ℕ => n ^ 4)
      Computability.encodeNat Computability.encodeNat (fun n : ℕ => n ^ 2) := by
  have h := polyTimeTuringReducible_comp_self Computability.encodeNat (fun n : ℕ => n ^ 2)
    (2 * Polynomial.X)
    (fun a a' e => by rw [Computability.encodingNatBool.encode_injective e]) fun a => by
      rw [Computability.encodeNat_eq_bits, Computability.encodeNat_eq_bits,
        Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_le]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_size_self a) (by norm_num)
  have e : ((fun n : ℕ => n ^ 2) ∘ fun n : ℕ => n ^ 2) = fun n : ℕ => n ^ 4 := by
    funext n
    simp [← pow_mul]
  rwa [e] at h

/-- Property: reductions compose, when every word is the code of an instance of the middle
problem: the machine of the first reduction calls the machine of the second one as a subroutine
wherever it asks its oracle. On a word that codes no instance the subroutine need not halt; the
general case is not claimed here. -/
theorem PolyTimeTuringReducible.trans (henc₂ : Function.Surjective enc₂)
    (h₁ : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂)
    (h₂ : PolyTimeTuringReducible enc₂ out₂ f₂ enc₃ out₃ f₃) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₃ out₃ f₃ := by
  choose b hb using henc₂
  obtain ⟨tm₁, kq₁, ka₁, qs₁, as₁, e₀, e₁, e₂, e₃, p₁, ⟨hqa₁, -, -, -, -, -⟩, hfin₁, H₁⟩ := h₁
  obtain ⟨tm₂, kq₂, ka₂, qs₂, as₂, f₀, f₁', f₂', f₃', p₂, ⟨hqa₂, -, -, hka₂₀, hka₂, hne₂⟩, hfin₂,
    H₂⟩ := h₂
  have : Finite (tm₁.Γ ka₁) := Finite.of_equiv _ e₃.symm
  let _ : Fintype (tm₁.Γ ka₁) := Fintype.ofFinite _
  let qmap : tm₁.Γ kq₁ → tm₂.Γ tm₂.k₀ := fun γ => f₀.symm (e₂ γ)
  let amap : tm₂.Γ tm₂.k₁ → tm₁.Γ ka₁ := fun γ => e₃.symm (f₁' γ)
  let Lp : Polynomial ℕ := Polynomial.X + Polynomial.C (TM2.opsBound tm₁) * p₁
  refine ⟨compMachine tm₁ kq₁ ka₁ qs₁ as₁ tm₂ qmap amap, Sum.inr (Sum.inl kq₂),
    Sum.inr (Sum.inl ka₂), Sum.inr (Sum.inl qs₂), Sum.inr (Sum.inl as₂), e₀, e₁, f₂', f₃',
    p₁ * (3 * Lp + 3 * (Lp + Polynomial.C (TM2.opsBound tm₂) * p₂.comp Lp) + p₂.comp Lp + 6),
    ⟨fun h => hqa₂ (Sum.inl.inj (Sum.inr.inj h)), Sum.inr_ne_inl, Sum.inr_ne_inl, Sum.inr_ne_inl,
      Sum.inr_ne_inl, fun h => hne₂ (Sum.inl.inj (Sum.inr.inj h))⟩, hfin₂, fun O hO a => ?_⟩
  -- the second machine, with the oracle `O`, is an oracle for the first one
  obtain ⟨n, hn, hsteps⟩ := nonempty_evalsToInTime_iff.1
    (H₁ (fun x => some (out₂ (f₂ (b x)))) (fun b' => ⟨b (enc₂ b'), hb _, rfl⟩) a)
  have hans : ∀ (x : List (tm₁.Γ kq₁)) (u : List (tm₁.Γ ka₁)),
      (some (out₂ (f₂ (b (x.map e₂))))).map (List.map e₃.symm) = some u →
      ∀ J : List (tm₂.Γ ka₂), J = [] →
      ∃ (u₂ : List (tm₂.Γ tm₂.k₁)) (n₂ : ℕ) (J' : List (tm₂.Γ ka₂)), J' = [] ∧
        u₂.map amap = u ∧ n₂ ≤ p₂.eval x.length ∧
        StepsTo (oracleStep tm₂ kq₂ ka₂ qs₂ as₂ fun y => (O (y.map f₂')).map (List.map f₃'.symm))
          n₂ (callCfg tm₂ ka₂ J (x.map qmap)) (returnCfg tm₂ ka₂ J' u₂) := by
    rintro x u hu - rfl
    obtain rfl := Option.some.inj hu
    obtain ⟨n₂, hn₂, hsteps₂⟩ := nonempty_evalsToInTime_iff.1 (H₂ O hO (b (x.map e₂)))
    refine ⟨(out₂ (f₂ (b (x.map e₂)))).map f₁'.symm, n₂, [], rfl, ?_, ?_, ?_⟩
    · simp [amap, List.map_map, Function.comp_def]
    · simpa [hb] using hn₂
    · rw [callCfg_nil, returnCfg_nil]
      simpa [hb, qmap, List.map_map, Function.comp_def] using hsteps₂
  have hstrict : StepsTo (strictOracleStep tm₁ kq₁ ka₁ qs₁ as₁
      fun x => (some (out₂ (f₂ (b (x.map e₂))))).map (List.map e₃.symm)) n
      (initList tm₁ ((enc₁ a).map e₀.symm)) (haltList tm₁ ((out₁ (f₁ a)).map e₁.symm)) := by
    rw [show (fun x : List (tm₁.Γ kq₁) => (some (out₂ (f₂ (b (x.map e₂))))).map
      (List.map e₃.symm)) = fun x => some ((out₂ (f₂ (b (x.map e₂)))).map e₃.symm) from rfl,
      strictOracleStep_total]
    exact hsteps
  obtain ⟨N, J, rfl, hN, hcomp⟩ := compMachine_stepsTo tm₁ kq₁ ka₁ qs₁ as₁ tm₂ kq₂ ka₂ qs₂ as₂ qmap
    amap (fun y => (O (y.map f₂')).map (List.map f₃'.symm)) hqa₁ hka₂₀ hka₂ p₂.eval_mono_nat
    (P := fun J => J = []) hans rfl hstrict
  rw [compEmb_haltList] at hcomp
  refine nonempty_evalsToInTime_iff.2 ⟨N, hN.trans ?_, hcomp⟩
  -- the time bound is a polynomial in the length of the input
  have hL : (enc₁ a).length + TM2.opsBound tm₁ * n ≤ Lp.eval (enc₁ a).length := by
    simp only [Lp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
  have hp := p₂.eval_mono_nat hL
  have hp' := Nat.mul_le_mul_left (TM2.opsBound tm₂) hp
  simp only [List.length_map, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_ofNat] at hp hp' ⊢
  refine Nat.mul_le_mul hn ?_
  omega

/-- Property: FP is closed under reductions: a problem with injective codes that reduces to a
function in FP, every word being the code of an instance of that function, is in FP, the
reduction calling the machine of the function instead of the oracle. Without the condition on
the codes the machine of the function would have to be stopped by a clock; that case is not
claimed here. -/
theorem PolyTimeTuringReducible.inFP (henc₁ : Function.Injective enc₁)
    (hout₁ : Function.Injective out₁) (henc₂ : Function.Surjective enc₂)
    (h : PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂)
    (hf : InFP enc₂ out₂ f₂) : InFP enc₁ out₁ f₁ :=
  (h.trans henc₂ (polyTimeTuringReducible_of_inFP (fun e : Empty => (e.elim : List Empty))
    (fun e : Empty => (e.elim : List Empty)) id hf)).inFP_of_isEmpty henc₁ hout₁

end FunctionProblems

end Complexity
