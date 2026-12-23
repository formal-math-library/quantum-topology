import Canon.Complexity.Basic

/-!
# The decision classes P, NP and co-NP

A decision problem is presented by a type `α` of instances, a code `enc : α → List Γ` that writes
an instance on the input stack of a machine, a size `size : α → ℕ` against which time is
measured, and the set `Y : Set α` of the instances whose answer is yes. The size and the length
of the code have to bound each other by polynomials; for such a size a problem is in one of the
classes below exactly when it is in the same class for the length of its code. Machines are
Mathlib's `Turing.FinTM2`, bundled with their alphabets as `Turing.TM2ComputableAux`.

* `Complexity.InP`: one machine answers every instance within polynomially many steps.
* `Complexity.InNP`: one machine, run on an instance and a certificate, stops within polynomially
  many steps, and accepts some certificate exactly for the instances whose answer is yes.
* `Complexity.InCoNP`: the complementary problem lies in NP.
-/

namespace Complexity

/-- The machine `M`, started on the word `w`, reaches a halted configuration after at most `t`
steps: for some `n ≤ t`, its step function can be applied `n` times in a row to the initial
configuration on `w`, and the configuration then reached has no label left to run. Nothing is
asked of the stacks or of the internal state at that moment. -/
def HaltsWithin {Γ₀ Γ₁ : Type} (M : Turing.TM2ComputableAux Γ₀ Γ₁) (w : List Γ₀) (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ c : M.tm.Cfg, c.l = none ∧
    (flip bind M.tm.step)^[n] (some (Turing.initList M.tm (w.map M.inputAlphabet.invFun))) = some c

/-- The word on which a verifier is started: the letters of the instance word `x`, marked
`Sum.inl`, followed by the bits of the certificate `c`, marked `Sum.inr`. -/
def withCertificate {Γ : Type} (x : List Γ) (c : List Bool) : List (Γ ⊕ Bool) :=
  x.map Sum.inl ++ c.map Sum.inr

/-- The decision problem with instances `a : α`, written as the words `enc a` and of sizes
`size a`, whose positive instances form the set `Y`, lies in P: the size of an instance is at
most a polynomial in the length of its code, and one machine and one polynomial `p` exist such
that on every instance `a` the machine halts within `p (size a)` steps, with the one-letter
output `true` if `a ∈ Y` and `false` otherwise; it halts as in Mathlib's `Turing.haltList`, with
every stack but the output stack empty and its internal state back at the initial one. The
machine has then emptied its input stack, so that the length of the code is in turn at most a
polynomial in the size.

See more: lackenby-algorithms-3-manifold-theory p.3
Convention: an algorithm is one of Mathlib's multi-stack machines `Turing.FinTM2`, its running time the number of steps; the size is an argument, polynomially equivalent to the length of the code. -/
def InP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) : Prop :=
  (∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length) ∧
    ∃ f : α → Bool, (∀ a, f a = true ↔ a ∈ Y) ∧
      ∃ (M : Turing.TM2ComputableAux Γ Bool) (p : Polynomial ℕ),
        ∀ a, OutputsWithin M (enc a) [f a] (p.eval (size a))

/-- The decision problem with instances `a : α`, written as the words `enc a` and of sizes
`size a`, whose positive instances form the set `Y`, lies in NP: the size of an instance and the
length of its code are each at most a polynomial in the other, and one verifying machine and one
polynomial `p` exist such that, for every instance `a`, the machine started on `a` together with
any certificate (a finite word of bits) stops within `p (size a)` steps, and `a` is positive
exactly when for some certificate it stops within that time with the single letter `true` as its
output, every other stack empty and its internal state back at the initial one (Mathlib's
halting configuration `Turing.haltList`).

See more: lackenby-algorithms-3-manifold-theory p.4
Convention: an algorithm is one of Mathlib's multi-stack machines `Turing.FinTM2`, its running time the number of steps; a certificate is a word of bits after the code; the size is an argument, polynomially equivalent to the length of the code. -/
def InNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) : Prop :=
  (∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length) ∧
    (∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a)) ∧
    ∃ (V : Turing.TM2ComputableAux (Γ ⊕ Bool) Bool) (p : Polynomial ℕ), ∀ a : α,
      (∀ c : List Bool, HaltsWithin V (withCertificate (enc a) c) (p.eval (size a))) ∧
      (a ∈ Y ↔
        ∃ c : List Bool, OutputsWithin V (withCertificate (enc a) c) [true] (p.eval (size a)))

/-- The decision problem with positive instances `Y` lies in co-NP: its negation, the problem
with the same instances, codes and sizes whose positive instances are those outside `Y`, lies
in NP.

See more: lackenby-algorithms-3-manifold-theory p.5 -/
def InCoNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) : Prop :=
  InNP enc size Yᶜ

end Complexity
