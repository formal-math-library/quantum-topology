import Canon.Complexity.Basic
import Canon.Complexity.OracleStep

/-!
# Polynomial-time Turing reductions

A function problem is presented as in `Complexity.InFP`: instances `a : α`, written as words
`enc a`, and values `f a : β`, written as words `out (f a)`.

An oracle machine is one of Mathlib's multi-stack machines `Turing.FinTM2` with a query stack
`kq`, an answer stack `ka`, a query state `qs` and an answer state `as`; its step function for a
given oracle is `Complexity.oracleStep`.

* `Complexity.PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂`: the first function problem is
  solved in polynomial time by an oracle machine, whatever subroutine for the second problem
  serves as the oracle.
* `Complexity.PolyTimeTuringReducibleRel S R`: the same for search problems on strings, given
  by relations `S w v` (the word `v` is a solution of the instance `w`), where only the instances
  that have a solution count, and where the machine may leave letters on its other stacks.
-/

namespace Complexity

open Turing

/-- The function problem `f₁` (instances `a` written as words `enc₁ a`, values written as words
`out₁ (f₁ a)`) is polynomial-time Turing reducible (Cook reducible) to the function problem `f₂`
(codes `enc₂`, values written by `out₂`): there are an oracle machine, with query and answer
stacks distinct from each other and from the input and output stacks, a query state other than
the answer state and a finite answer alphabet, and a polynomial `p` such that, for every oracle
`O` that answers the code of each instance of the second problem with the word of its value, and
for every instance `a` of the first problem, the machine started on `enc₁ a` with oracle `O`
halts after at most `p n` steps,
`n` the length of `enc₁ a`, with `out₁ (f₁ a)` on its output stack and all other stacks empty.
A query is one step, whatever the length of the answer. The oracle is arbitrary on the words that
code no instance: it answers them with any word or not at all, a query that it does not answer
being an ordinary step of the machine, and the machine has to succeed in every case. Where
several instances of the second problem share a code, the oracle answers with the value of any
one of them. Where the code of an instance of the second problem determines the word of its
value, the stacks may as well be left as they are at the end, however long the answers are: one
more query, on a fixed instance, replaces a long answer in one step
(`Complexity.polyTimeTuringReducible_iff_halts_with_output`).

See more: shoup-computational-intro p.354
Convention: function problems on coded instances; any oracle right on codes of instances, a call one step; separate query and answer stacks, finite answer alphabet; all stacks but the output empty at the halt, as in `Turing.haltList`, equivalent to halting with the output where codes determine values. -/
def PolyTimeTuringReducible {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} (enc₁ : α₁ → List Γ₁)
    (out₁ : β₁ → List Γ₁') (f₁ : α₁ → β₁) (enc₂ : α₂ → List Γ₂) (out₂ : β₂ → List Γ₂')
    (f₂ : α₂ → β₂) : Prop :=
  ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
    (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ),
    (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧ Finite Γ₂' ∧
    ∀ O : List Γ₂ → Option (List Γ₂'),
      (∀ b, ∃ b', enc₂ b' = enc₂ b ∧ O (enc₂ b) = some (out₂ (f₂ b'))) →
      ∀ a, Nonempty (StateTransition.EvalsToInTime
        (oracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm))
        (initList tm ((enc₁ a).map e₀.symm)) (some (haltList tm ((out₁ (f₁ a)).map e₁.symm)))
        (p.eval (enc₁ a).length))

/-- The search problem `S` on strings is polynomial-time Turing reducible to the search problem
`R`, where `S w v` says that the word `v` is a solution of the instance `w` and only the
instances that have a solution count: there are an oracle machine, with query and answer stacks
distinct from each other and from the input and output stacks, two distinct states for query and
answer, a finite answer alphabet, and a polynomial `p` such that, for every oracle `O` that
returns a solution of `R` on each instance of `R` that has one, and for every instance `w` of `S`
that has a solution, the machine started on `w` with oracle `O` halts after at most `p w.length`
steps with a solution of `w` on its output stack. Whatever stands on the other stacks at the end
is left there: the solutions that the oracle returns may be of any length, and the machine need
not read them to the end nor take them off its answer stack. For the relations
`w, v ↦ ∃ a, enc a = w ∧ out (f a) = v` of two function problems this is
`Complexity.PolyTimeTuringReducible`, as soon as in both problems the code of an instance
determines the word of its value. -/
def PolyTimeTuringReducibleRel {Γ₁ Γ₁' Γ₂ Γ₂' : Type} (S : List Γ₁ → List Γ₁' → Prop)
    (R : List Γ₂ → List Γ₂' → Prop) : Prop :=
  ∃ (tm : FinTM2) (kq ka : tm.K) (qs as : tm.Λ) (e₀ : tm.Γ tm.k₀ ≃ Γ₁)
    (e₁ : tm.Γ tm.k₁ ≃ Γ₁') (e₂ : tm.Γ kq ≃ Γ₂) (e₃ : tm.Γ ka ≃ Γ₂') (p : Polynomial ℕ),
    (kq ≠ ka ∧ kq ≠ tm.k₀ ∧ kq ≠ tm.k₁ ∧ ka ≠ tm.k₀ ∧ ka ≠ tm.k₁ ∧ qs ≠ as) ∧ Finite Γ₂' ∧
    ∀ O : List Γ₂ → Option (List Γ₂'), (∀ w, (∃ u, R w u) → ∃ u, O w = some u ∧ R w u) →
      ∀ w, (∃ v, S w v) → ∃ c : tm.Cfg, c.l = none ∧ S w ((c.stk tm.k₁).map e₁) ∧
        Nonempty (StateTransition.EvalsToInTime
          (oracleStep tm kq ka qs as fun x => (O (x.map e₂)).map (List.map e₃.symm))
          (initList tm (w.map e₀.symm)) (some c) (p.eval w.length))

end Complexity
