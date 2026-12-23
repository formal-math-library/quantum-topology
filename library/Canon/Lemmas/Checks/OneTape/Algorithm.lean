/-
Partial recursive functions and Turing machines with one tape solve the same problems.
-/
import Canon.Lemmas.Checks.OneTape.FromStacks
import Canon.Lemmas.Checks.OneTape.ToPartrec
import Canon.Lemmas.Checks.OneTape.WordNumber
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.TM2.PartrecCode
import Mathlib.Computability.PartrecBasis

/-!
# Algorithms are Turing machines

An algorithm is a partial recursive function, in Mathlib `Partrec`.  When the inputs and the outputs
are written as words over finite alphabets, in a computable way and distinct ones as distinct words,
a problem is solved by a partial recursive function exactly when it is solved by a Turing machine
with one tape that acts on the words.

## Main results

* `Checks.OneTape.exists_machine_of_partrec`: a machine computes a partial recursive function.
* `Checks.OneTape.exists_partrec_iff_exists_machine`: the equivalence for search problems.
* `Checks.OneTape.computable_iff_exists_machine`: the equivalence for functions.
-/

namespace Checks.OneTape

open Turing

/-- A computable function that is injective is inverted by a partial recursive function. -/
theorem exists_partrec_leftInverse {α β : Type*} [Primcodable α] [Primcodable β] {e : α → β}
    (he : Computable e) (h : e.Injective) :
    ∃ d : β →. α, Partrec d ∧ ∀ a, a ∈ d (e a) := by
  have := Encodable.decidableEqOfEncodable β
  let f (b : β) (n : ℕ) : Option α :=
    (Encodable.decode n).bind fun a => bif decide (e a = b) then some a else none
  have hf : Computable₂ f := .option_bind (Computable.decode.comp .snd)
    (.cond (Primrec.eq.decide.to_comp.comp (he.comp .snd) (.comp .fst .fst))
      (Computable.option_some.comp .snd) (.const none))
  refine ⟨fun b => Nat.rfindOpt (f b), .rfindOpt hf, fun a => ?_⟩
  have h₁ : (Nat.rfindOpt (f (e a))).Dom :=
    Nat.rfindOpt_dom.2 ⟨Encodable.encode a, a, by simp [f]⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem h₁)
  obtain ⟨a', -, ha'⟩ := Option.bind_eq_some_iff.1 hn
  by_cases he' : e a' = e a
  · rw [decide_eq_true he', cond_true, Option.some.injEq] at ha'
    exact ⟨h₁, ha'.symm.trans (h he')⟩
  · rw [decide_eq_false he', cond_false] at ha'
    cases ha'

/-- **Every partial recursive function on words is computed by a machine with one tape.** -/
theorem exists_machine_of_partrec {Γ₀ Γ₁ : Type} [Primcodable Γ₀] [Finite Γ₀] [Primcodable Γ₁]
    [Finite Γ₁] {f : List Γ₀ →. List Γ₁} (hf : Partrec f) :
    ∃ M : Machine Γ₀ Γ₁, ∀ w, ∀ v ∈ f w, ∃ t, M.OutputsWithin w v t := by
  let e₀ := Finite.equivFin Γ₀
  let e₁ := Finite.equivFin Γ₁
  obtain ⟨d, hd, hd'⟩ := exists_partrec_leftInverse (primrec_wordNumber e₀).to_comp
    (wordNumber_injective e₀)
  have hg : Partrec fun n => ((d n).bind f).map (wordNumber e₁) :=
    (hd.bind (hf.comp .snd).to₂).map ((primrec_wordNumber e₁).to_comp.comp .snd).to₂
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  obtain ⟨M₀, h₀⟩ := exists_toNumber e₀
  obtain ⟨M₁, h₁⟩ := exists_ofNumber e₁
  obtain ⟨M, D, hM⟩ := exists_outputsWithin_cost ((M₀.seq c.machine).seq M₁)
  refine ⟨M, fun w v hv => ?_⟩
  have h : [wordNumber e₁ v] ∈ c.eval [wordNumber e₀ w] := by
    have h' := hc ⟨[wordNumber e₀ w], rfl⟩
    rw [h']
    exact Part.mem_map _ (Part.mem_map _ (Part.mem_bind (hd' w) hv))
  obtain ⟨t₀, ht₀⟩ := h₀ w
  obtain ⟨t, ht⟩ := ToPartrec.Code.exists_outputsWithin_machine h
  obtain ⟨t₁, ht₁⟩ := h₁ v
  exact ⟨_, hM _ _ _ (TM2ComputableAux.seq_outputsInTime _ _
    (TM2ComputableAux.seq_outputsInTime _ _ ht₀ ht) ht₁)⟩

/-- **Algorithms are Turing machines.**  Let the inputs and the outputs be written as words over
finite alphabets, in a computable way and distinct ones as distinct words.  Some partial recursive
function gives every input in `D` an answer that is in the relation `R` to it exactly when some
machine with one tape does so with the words. -/
theorem exists_partrec_iff_exists_machine {α β : Type*} [Primcodable α] [Primcodable β]
    {Γ₀ Γ₁ : Type} [Primcodable Γ₀] [Finite Γ₀] [Primcodable Γ₁] [Finite Γ₁] {enc : α → List Γ₀}
    (h₀ : Computable enc) (i₀ : enc.Injective) {out : β → List Γ₁} (h₁ : Computable out)
    (i₁ : out.Injective) {D : Set α} {R : α → β → Prop} :
    (∃ f : α →. β, Partrec f ∧ ∀ a ∈ D, ∃ b ∈ f a, R a b) ↔
      ∃ M : Machine Γ₀ Γ₁, ∀ a ∈ D, ∃ b t, M.OutputsWithin (enc a) (out b) t ∧ R a b := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨d, hd, hd'⟩ := exists_partrec_leftInverse h₀ i₀
    obtain ⟨M, hM⟩ := exists_machine_of_partrec
      ((hd.bind (hf.comp .snd).to₂).map (h₁.comp .snd).to₂)
    refine ⟨M, fun a ha => ?_⟩
    obtain ⟨b, hb, hR⟩ := h a ha
    obtain ⟨t, ht⟩ := hM (enc a) (out b) (Part.mem_map _ (Part.mem_bind (hd' a) hb))
    exact ⟨b, t, ht, hR⟩
  · rintro ⟨M, hM⟩
    obtain ⟨d, hd, hd'⟩ := exists_partrec_leftInverse h₁ i₁
    obtain ⟨f, hf, h⟩ := M.exists_partrec
    refine ⟨fun a => (f (enc a)).bind d, (hf.comp h₀).bind (hd.comp .snd).to₂, fun a ha => ?_⟩
    obtain ⟨b, t, hb, hR⟩ := hM a ha
    exact ⟨b, Part.mem_bind (h _ _ _ hb) (hd' b), hR⟩

/-- A function on words is computable exactly when a machine with one tape computes it. -/
theorem computable_iff_exists_machine {Γ₀ Γ₁ : Type} [Primcodable Γ₀] [Finite Γ₀] [Primcodable Γ₁]
    [Finite Γ₁] {f : List Γ₀ → List Γ₁} :
    Computable f ↔ ∃ M : Machine Γ₀ Γ₁, ∀ w, ∃ t, M.OutputsWithin w (f w) t := by
  constructor
  · intro hf
    obtain ⟨M, hM⟩ := exists_machine_of_partrec hf.partrec
    exact ⟨M, fun w => hM w _ (Part.mem_some _)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨g, hg, h⟩ := M.exists_partrec
    refine hg.of_eq_tot fun w => ?_
    obtain ⟨t, ht⟩ := hM w
    exact h _ _ _ ht

end Checks.OneTape
