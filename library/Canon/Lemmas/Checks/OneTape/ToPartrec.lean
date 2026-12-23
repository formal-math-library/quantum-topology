/-
The function of a machine with one tape is partial recursive.
-/
import Canon.Lemmas.Checks.OneTape.Word
import Mathlib.Computability.Partrec
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Machines with one tape compute partial recursive functions

A configuration of a machine with one tape is given by its state, the letter under the head and the
two words on the sides of the head.  A step is a primitive recursive function of these data, so the
output is a partial recursive function of the input.

## Main definitions

* `Checks.OneTape.Machine.stepWords`: the step on configurations that are given by words.

## Main results

* `Checks.OneTape.Machine.exists_partrec`: the output is a partial recursive function of the input.
-/

/-- A family of primitive recursive functions with finitely many members is primitive recursive. -/
theorem Primrec₂.of_finite {α β σ : Type*} [Finite α] [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → β → σ} (h : ∀ a, Primrec (f a)) : Primrec₂ f := by
  have := Encodable.decidableEqOfEncodable α
  have h₁ : ∀ l : List α, ∃ g : α → β → Option σ,
      Primrec₂ g ∧ ∀ a ∈ l, ∀ b, g a b = some (f a b) := fun l => by
    induction l with
    | nil => exact ⟨fun _ _ => none, .const none, by simp⟩
    | cons a l ih =>
      obtain ⟨g, hg, h'⟩ := ih
      refine ⟨fun x b => if x = a then some (f a b) else g x b,
        .ite (Primrec.eq.comp .fst (.const a)) (Primrec.option_some.comp ((h a).comp .snd)) hg,
        fun x hx b => ?_⟩
      by_cases hxa : x = a
      · simp [hxa]
      · simp only [if_neg hxa]
        exact h' x ((List.mem_cons.1 hx).resolve_left hxa) b
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list α
  obtain ⟨g, hg, h'⟩ := h₁ l
  exact Primrec.option_some_iff.1 (hg.of_eq fun a b => h' a (hl a) b)

namespace Checks.OneTape.Machine

open Turing StateTransition

variable {Γ₀ Γ₁ : Type} (M : Machine Γ₀ Γ₁)

/-- The configuration with the given state, the given letter under the head and the given words to
its left, read from the head, and to its right. -/
def toCfg (c : (M.State × M.Letter) × List M.Letter × List M.Letter) : TM0.Cfg M.Letter M.State :=
  ⟨c.1.1, c.1.2, .mk c.2.1, .mk c.2.2⟩

/-- A step on configurations that are given by words. -/
def stepWords (x : M.State × M.Letter) (y : List M.Letter × List M.Letter) :
    Option ((M.State × M.Letter) × List M.Letter × List M.Letter) :=
  match M.program x.1 x.2 with
  | none => none
  | some (q, .move .left) => some ((q, y.1.headI), y.1.tail, x.2 :: y.2)
  | some (q, .move .right) => some ((q, y.2.headI), x.2 :: y.1, y.2.tail)
  | some (q, .write a) => some ((q, a), y)

/-- A step on words is a step of the machine. -/
theorem step_toCfg (c : (M.State × M.Letter) × List M.Letter × List M.Letter) :
    TM0.step M.program (M.toCfg c) = (M.stepWords c.1 c.2).map M.toCfg := by
  obtain ⟨⟨q, a⟩, l, r⟩ := c
  change (M.program q a).map _ = _
  unfold stepWords
  obtain _ | ⟨q', ⟨_ | _⟩ | b⟩ := M.program q a
  · rfl
  · rfl
  · rfl
  · rfl

variable {M}

/-- A run of the machine that stops is a run on words that stops. -/
theorem exists_mem_eval {n : ℕ} {x : (M.State × M.Letter) × List M.Letter × List M.Letter}
    {c : TM0.Cfg M.Letter M.State} (h : StepsTo (TM0.step M.program) n (M.toCfg x) c)
    (hc : TM0.step M.program c = none) :
    ∃ y ∈ eval (fun x => M.stepWords x.1 x.2) x, M.toCfg y = c := by
  induction n generalizing x with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    rw [step_toCfg, Option.map_eq_none_iff] at hc
    exact ⟨x, mem_eval.2 ⟨.refl, hc⟩, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd, h'⟩ := stepsTo_succ.1 h
    rw [step_toCfg, Option.map_eq_some_iff] at hd
    obtain ⟨x', hx, rfl⟩ := hd
    obtain ⟨y, hy, hyc⟩ := ih h'
    have e := reaches_eval (f := fun x => M.stepWords x.1 x.2) (.single hx)
    exact ⟨y, e ▸ hy, hyc⟩

variable (M)

/-- **The output of a machine with one tape is a partial recursive function of its input.** -/
theorem exists_partrec [Primcodable Γ₀] [Finite Γ₀] [Primcodable Γ₁] :
    ∃ f : List Γ₀ →. List Γ₁, Partrec f ∧ ∀ w v t, M.OutputsWithin w v t → v ∈ f w := by
  let _ : Primcodable M.State := .ofEquiv _ (Finite.equivFin _)
  let _ : Primcodable M.Letter := .ofEquiv _ (Finite.equivFin _)
  have h₁ : Primrec₂ M.stepWords := .of_finite fun x => by
    unfold stepWords
    obtain _ | ⟨q, ⟨_ | _⟩ | a⟩ := M.program x.1 x.2
    · exact .const none
    · exact Primrec.option_some.comp (.pair (.pair (.const q) (Primrec.list_headI.comp .fst))
        (.pair (Primrec.list_tail.comp .fst) (Primrec.list_cons.comp (.const x.2) .snd)))
    · exact Primrec.option_some.comp (.pair (.pair (.const q) (Primrec.list_headI.comp .snd))
        (.pair (Primrec.list_cons.comp (.const x.2) .fst) (Primrec.list_tail.comp .snd)))
    · exact Primrec.option_some.comp (.pair (.const (q, a)) .id)
  have h₂ : Partrec (eval fun x => M.stepWords x.1 x.2) := .fix <| Computable.partrec <|
    Primrec.to_comp <| (Primrec.option_casesOn h₁ Primrec.sumInl
      (Primrec.sumInr.comp .snd).to₂).of_eq fun x => by
        change _ = (M.stepWords x.1 x.2).elim _ _
        cases M.stepWords x.1 x.2 <;> rfl
  have h₃ : Primrec fun w : List Γ₀ => w.map M.input :=
    .list_map .id ((Primrec.dom_finite M.input).comp .snd).to₂
  have h₄ : Primrec fun x : (M.State × M.Letter) × List M.Letter × List M.Letter =>
      (x.2.1.reverse ++ x.1.2 :: x.2.2).filterMap M.read :=
    .listFilterMap (Primrec.list_append.comp (Primrec.list_reverse.comp (.comp .fst .snd))
      (Primrec.list_cons.comp (.comp .snd .fst) (.comp .snd .snd)))
      ((Primrec.dom_finite M.read).comp .snd).to₂
  refine ⟨fun w => (eval (fun x => M.stepWords x.1 x.2)
    ((default, (w.map M.input).headI), [], (w.map M.input).tail)).map fun x =>
      (x.2.1.reverse ++ x.1.2 :: x.2.2).filterMap M.read,
    (h₂.comp (Primrec.pair (.pair (.const _) (Primrec.list_headI.comp h₃))
      (.pair (.const _) (Primrec.list_tail.comp h₃))).to_comp).map (h₄.comp .snd).to_comp.to₂,
    fun w v t h => ?_⟩
  obtain ⟨n, -, c, hc, hc', hv⟩ := h
  obtain ⟨y, hy, rfl⟩ := exists_mem_eval (x := ((default, (w.map M.input).headI), [],
    (w.map M.input).tail)) hc hc'
  exact Part.mem_map_iff _ |>.2 ⟨y, hy, M.filterMap_read_of_shows hv⟩

end Checks.OneTape.Machine
