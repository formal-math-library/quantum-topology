/-
Every machine with one tape is carried out by a machine with several stacks.
-/
import Canon.Lemmas.Checks.OneTape.Word
import Canon.Lemmas.Complexity.OracleComp
import Canon.Complexity.Basic

/-!
# From one tape to several stacks

A machine with one tape is carried out by one of Mathlib's machines with several stacks: one stack
holds the letters to the left of the head, another the letters to its right.

## Main definitions

* `Checks.OneTape.Machine.toStacks`: the machine with several stacks.

## Main results

* `Checks.OneTape.Machine.outputsWithin_toStacks`: it gives the same answers, in linear time.
-/

namespace Checks.OneTape

open Turing StateTransition

/-- The stacks: the input, the output, the letters to the left of the head and the letters to its
right. -/
inductive Stack
  | inp | out | left | right
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.inp, .out, .left, .right}, fun k => by cases k <;> simp⟩

/-- The parts of the program: the input is read, it is turned round, the machine runs, the letters
of the tape are gathered on one stack, and the output is written. -/
inductive Label
  | load | turn | run | gather | write
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.load, .turn, .run, .gather, .write}, fun l => by cases l <;> simp⟩

section Action

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- The direction in which an instruction moves the head. -/
def direction : Option (Λ × TM0.Stmt Γ) → Option Dir
  | some (_, .move d) => some d
  | _ => none

/-- The letter that an instruction writes. -/
def written : Option (Λ × TM0.Stmt Γ) → Γ
  | some (_, .write a) => a
  | _ => default

/-- The state after an instruction. -/
def next (o : Option (Λ × TM0.Stmt Γ)) : Λ :=
  (o.map Prod.fst).getD default

end Action

namespace Machine

variable {Γ₀ Γ₁ : Type} (M : Machine Γ₀ Γ₁)

/-- The alphabets of the stacks. -/
abbrev Alphabet : Stack → Type
  | .inp => Γ₀
  | .out => Γ₁
  | .left => M.Letter
  | .right => M.Letter

/-- The memory: the state of the machine with one tape, the letter under its head, and a letter that
is on its way from one stack to another. -/
abbrev Memory : Type :=
  M.State × M.Letter × Option M.Letter

/-- The contents of the stacks. -/
def contents (i : List Γ₀) (o : List Γ₁) (l r : List M.Letter) : ∀ k, List (M.Alphabet k)
  | .inp => i
  | .out => o
  | .left => l
  | .right => r

/-- What the machine with one tape does next. -/
def action (s : M.Memory) : Option (M.State × TM0.Stmt M.Letter) :=
  M.program s.1 s.2.1

/-- The memory after a step that brings the letter `o`, or else a blank, under the head. -/
def after (s : M.Memory) (o : Option M.Letter) : M.Memory :=
  (next (M.action s), o.getD default, none)

/-- The letters of the output in a list. -/
noncomputable def outputs : List Γ₁ :=
  have := Finite.of_injective M.output M.output_injective
  have := Fintype.ofFinite Γ₁
  Finset.univ.toList

/-- The list is complete. -/
theorem mem_outputs (b : Γ₁) : b ∈ M.outputs := by
  simp [outputs]

/-- The program of the machine with several stacks. -/
noncomputable def stackProgram : Label → TM2.Stmt M.Alphabet Label M.Memory
  | .load => .pop .inp (fun s o => (s.1, s.2.1, o.map M.input)) <|
      .branch (fun s => s.2.2.isSome)
        (.push .left (fun s => s.2.2.getD default) (.goto fun _ => .load))
        (.goto fun _ => .turn)
  | .turn => .pop .left (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.push .right (fun s => s.2.2.getD default) (.goto fun _ => .turn))
        (.pop .right (fun s o => (s.1, o.getD default, none)) (.goto fun _ => .run))
  | .run => .branch (fun s => (M.action s).isNone)
      (.push .left (fun s => s.2.1) (.goto fun _ => .gather)) <|
      .branch (fun s => direction (M.action s) = some .left)
        (.push .right (fun s => s.2.1) <|
          .pop .left M.after (.goto fun _ => .run)) <|
      .branch (fun s => direction (M.action s) = some .right)
        (.push .left (fun s => s.2.1) <|
          .pop .right M.after (.goto fun _ => .run))
        (.load (fun s => (next (M.action s), written (M.action s), none)) (.goto fun _ => .run))
  | .gather => .pop .right (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.push .left (fun s => s.2.2.getD default) (.goto fun _ => .gather))
        (.goto fun _ => .write)
  | .write => .pop .left (fun s o => (s.1, s.2.1, o)) <|
      .branch (fun s => s.2.2.isSome)
        (.pushCases .out (fun s => s.2.2.bind M.read) (.goto fun _ => .write)
          (.goto fun _ => .write) M.outputs)
        (.load (fun _ => (default, default, none)) .halt)

/-- **The machine with several stacks** that carries out the machine with one tape. -/
noncomputable def toStacks : TM2ComputableAux Γ₀ Γ₁ :=
  have := Finite.of_injective M.input M.input_injective
  { tm :=
      { K := Stack
        k₀ := .inp
        k₁ := .out
        Γ := M.Alphabet
        Λ := Label
        main := .load
        σ := M.Memory
        initialState := (default, default, none)
        σFin := Fintype.ofFinite _
        Γk₀Fin := Fintype.ofFinite Γ₀
        m := M.stackProgram }
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _ }

section Steps

variable {M} (i : List Γ₀) (o : List Γ₁) (l r : List M.Letter)

/-- The input changes. -/
theorem update_inp (i' : List Γ₀) :
    Function.update (M.contents i o l r) .inp i' = M.contents i' o l r := by
  funext k
  cases k <;> rfl

/-- The output changes. -/
theorem update_out (o' : List Γ₁) :
    Function.update (M.contents i o l r) .out o' = M.contents i o' l r := by
  funext k
  cases k <;> rfl

/-- The letters on the left change. -/
theorem update_left (l' : List M.Letter) :
    Function.update (M.contents i o l r) .left l' = M.contents i o l' r := by
  funext k
  cases k <;> rfl

/-- The letters on the right change. -/
theorem update_right (r' : List M.Letter) :
    Function.update (M.contents i o l r) .right r' = M.contents i o l r' := by
  funext k
  cases k <;> rfl

variable (M) in
/-- The steps of the machine with several stacks. -/
noncomputable abbrev stackStep :
    TM2.Cfg M.Alphabet Label M.Memory → Option (TM2.Cfg M.Alphabet Label M.Memory) :=
  TM2.step M.stackProgram

variable {i o l r}

/-- The input is read. -/
theorem stepsTo_load (q : M.State) (h : M.Letter) (w : List Γ₀) (l : List M.Letter)
    (x : Option M.Letter) :
    StepsTo M.stackStep (w.length + 1) ⟨some .load, (q, h, x), M.contents w o l r⟩
      ⟨some .turn, (q, h, none), M.contents [] o ((w.map M.input).reverse ++ l) r⟩ := by
  induction w generalizing l x with
  | nil => exact .single (by simp [TM2.step, stackProgram, TM2.stepAux, contents, update_inp])
  | cons a w ih =>
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    refine .head ?_ (ih (M.input a :: l) (some (M.input a)))
    change some (TM2.stepAux _ _
      (Function.update (Function.update (M.contents (a :: w) o l r) .inp w) .left _)) = _
    rw [update_inp, update_left]
    rfl

/-- The letters on the left are turned round, and the head stands on the first of them. -/
theorem stepsTo_turn (q : M.State) (h : M.Letter) (l r : List M.Letter) (x : Option M.Letter) :
    StepsTo M.stackStep (l.length + 1) ⟨some .turn, (q, h, x), M.contents i o l r⟩
      ⟨some .run, (q, (l.reverse ++ r).headI, none),
        M.contents i o [] (l.reverse ++ r).tail⟩ := by
  induction l generalizing r x with
  | nil =>
    refine .single ?_
    change some (TM2.stepAux _ _
      (Function.update (Function.update (M.contents i o [] r) .left []) .right r.tail)) = _
    simp only [update_left, update_right]
    cases r <;> rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine .head ?_ (ih (a :: r) (some a))
    change some (TM2.stepAux _ _
      (Function.update (Function.update (M.contents i o (a :: l) r) .left l) .right _)) = _
    rw [update_left, update_right]
    rfl

/-- A step of the machine with one tape is a step of the machine with several stacks. -/
theorem stackStep_run {q : M.State} {h : M.Letter} {c : TM0.Cfg M.Letter M.State}
    (hc : TM0.step M.program ⟨q, ⟨h, .mk l, .mk r⟩⟩ = some c) :
    ∃ h' l' r', c.Tape = ⟨h', .mk l', .mk r'⟩ ∧ l'.length + r'.length ≤ l.length + r.length + 1 ∧
      M.stackStep ⟨some .run, (q, h, none), M.contents i o l r⟩ =
        some ⟨some .run, (c.q, h', none), M.contents i o l' r'⟩ := by
  obtain ⟨⟨q', s⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 hc
  have ha : M.action (q, h, none) = some (q', s) := hs
  obtain (_ | _) | a := s
  · refine ⟨l.headI, l.tail, h :: r, rfl, by simp; omega, ?_⟩
    cases l <;> simp [TM2.step, stackProgram, TM2.stepAux, ha, direction, next, after,
      update_right, update_left, contents]
  · refine ⟨r.headI, h :: l, r.tail, rfl, by simp; omega, ?_⟩
    cases r <;> simp [TM2.step, stackProgram, TM2.stepAux, ha, direction, next, after,
      update_right, update_left, contents]
  · refine ⟨a, l, r, rfl, by omega, ?_⟩
    simp [TM2.step, stackProgram, TM2.stepAux, ha, direction, next, written]

/-- A run of the machine with one tape is a run of the machine with several stacks. -/
theorem exists_stepsTo_of_stepsTo {n : ℕ} {q : M.State} {h : M.Letter}
    {c : TM0.Cfg M.Letter M.State} (hc : StepsTo (TM0.step M.program) n ⟨q, ⟨h, .mk l, .mk r⟩⟩ c) :
    ∃ h' l' r', c.Tape = ⟨h', .mk l', .mk r'⟩ ∧ l'.length + r'.length ≤ l.length + r.length + n ∧
      StepsTo M.stackStep n ⟨some .run, (q, h, none), M.contents i o l r⟩
        ⟨some .run, (c.q, h', none), M.contents i o l' r'⟩ := by
  induction n generalizing q h l r with
  | zero =>
    obtain rfl := stepsTo_zero.1 hc
    exact ⟨h, l, r, rfl, le_rfl, .refl _ _⟩
  | succ n ih =>
    obtain ⟨⟨q₁, T₁⟩, h₁, h₂⟩ := stepsTo_succ.1 hc
    obtain ⟨h', l', r', hT, hn, hs⟩ := stackStep_run (i := i) (o := o) h₁
    obtain rfl : T₁ = _ := hT
    obtain ⟨h'', l'', r'', hT', hn', hs'⟩ := ih h₂
    exact ⟨h'', l'', r'', hT', by omega, .head hs hs'⟩

/-- When the machine with one tape has stopped, the letters are gathered. -/
theorem stackStep_run_of_eq_none {q : M.State} {h : M.Letter}
    (hc : TM0.step M.program ⟨q, ⟨h, .mk l, .mk r⟩⟩ = none) :
    M.stackStep ⟨some .run, (q, h, none), M.contents i o l r⟩ =
      some ⟨some .gather, (q, h, none), M.contents i o (h :: l) r⟩ := by
  have ha : M.action (q, h, none) = none := Option.map_eq_none_iff.1 hc
  simp [TM2.step, stackProgram, TM2.stepAux, ha, update_left, contents]

/-- All letters of the tape are gathered on one stack. -/
theorem stepsTo_gather (q : M.State) (h : M.Letter) (l r : List M.Letter) (x : Option M.Letter) :
    StepsTo M.stackStep (r.length + 1) ⟨some .gather, (q, h, x), M.contents i o l r⟩
      ⟨some .write, (q, h, none), M.contents i o (r.reverse ++ l) []⟩ := by
  induction r generalizing l x with
  | nil => exact .single (by simp [TM2.step, stackProgram, TM2.stepAux, contents, update_right])
  | cons a r ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine .head ?_ (ih (a :: l) (some a))
    change some (TM2.stepAux _ _
      (Function.update (Function.update (M.contents i o l (a :: r)) .right r) .left _)) = _
    rw [update_right, update_left]
    rfl

/-- The output is written. -/
theorem stepsTo_write (q : M.State) (h : M.Letter) (l : List M.Letter) (o : List Γ₁)
    (x : Option M.Letter) :
    StepsTo M.stackStep (l.length + 1) ⟨some .write, (q, h, x), M.contents i o l r⟩
      ⟨none, (default, default, none),
        M.contents i ((l.filterMap M.read).reverse ++ o) [] r⟩ := by
  induction l generalizing o x with
  | nil => exact .single (by simp [TM2.step, stackProgram, TM2.stepAux, contents, update_left])
  | cons a l ih =>
    cases ha : M.read a with
    | none =>
      rw [List.filterMap_cons_none ha]
      refine .head ?_ (ih o (some a))
      change some (TM2.stepAux (.pushCases .out (fun s => s.2.2.bind M.read) _ _ _) (q, h, some a)
        (Function.update (M.contents i o (a :: l) r) .left l)) = _
      rw [update_left, TM2.stepAux_pushCases_none (Γ := M.Alphabet) _ _ _ _ _ ha]
      rfl
    | some b =>
      rw [List.filterMap_cons_some ha, List.reverse_cons, List.append_assoc]
      refine .head ?_ (ih (b :: o) (some a))
      change some (TM2.stepAux (.pushCases .out (fun s => s.2.2.bind M.read) _ _ _) (q, h, some a)
        (Function.update (M.contents i o (a :: l) r) .left l)) = _
      rw [update_left, TM2.stepAux_pushCases_some (Γ := M.Alphabet) _ _ _ _ ha (M.mem_outputs b)]
      change some (TM2.stepAux _ _ (Function.update (M.contents i o l r) .out (b :: o))) = _
      rw [update_out]
      rfl

end Steps

/-- The first configuration. -/
theorem initList_toStacks (w : List Γ₀) :
    initList M.toStacks.tm (w.map M.toStacks.inputAlphabet.invFun) =
      ⟨some Label.load, (default, default, none), M.contents w [] [] []⟩ := by
  have h : (initList M.toStacks.tm (w.map M.toStacks.inputAlphabet.invFun)).stk =
      M.contents w [] [] [] := by
    funext k
    by_cases hk : k = M.toStacks.tm.k₀
    · subst hk
      exact (FinTM2.initList_stk_k₀ _ _).trans (List.map_id w)
    · rw [FinTM2.initList_stk_of_ne _ _ hk]
      cases k
      exacts [absurd rfl hk, rfl, rfl, rfl]
  rw [← h]
  rfl

/-- The last configuration. -/
theorem haltList_toStacks (v : List Γ₁) :
    haltList M.toStacks.tm (v.map M.toStacks.outputAlphabet.invFun) =
      ⟨none, (default, default, none), M.contents [] v [] []⟩ := by
  have h : (haltList M.toStacks.tm (v.map M.toStacks.outputAlphabet.invFun)).stk =
      M.contents [] v [] [] := by
    funext k
    by_cases hk : k = M.toStacks.tm.k₁
    · subst hk
      exact (FinTM2.haltList_stk_k₁ _ _).trans (List.map_id v)
    · rw [FinTM2.haltList_stk_of_ne _ _ hk]
      cases k
      exacts [rfl, absurd rfl hk, rfl, rfl]
  rw [← h]
  rfl

variable {M}

/-- **The machine with several stacks gives the same answers** as the machine with one tape, in
linear time. -/
theorem outputsWithin_toStacks {w : List Γ₀} {v : List Γ₁} {t : ℕ} (h : M.OutputsWithin w v t) :
    Complexity.OutputsWithin M.toStacks w v (4 * w.length + 3 * t + 6) := by
  obtain ⟨n, hn, c, hs, hc, hv⟩ := h
  refine FinTM2.nonempty_outputsInTime_iff.2 ?_
  have h₁ : StepsTo (TM0.step M.program) n ⟨default, ⟨(w.map M.input).headI, .mk [],
    .mk (w.map M.input).tail⟩⟩ c := hs
  obtain ⟨a, l, r, hT, hl, h₂⟩ := exists_stepsTo_of_stepsTo (i := []) (o := []) h₁
  obtain ⟨q, T⟩ := c
  obtain rfl : T = _ := hT
  have h₃ := stepsTo_load (o := []) (r := []) (default : M.State) default w [] none
  have h₄ := stepsTo_turn (i := []) (o := []) (default : M.State) default
    ((w.map M.input).reverse ++ []) [] none
  have h₅ := stackStep_run_of_eq_none (i := []) (o := []) hc
  have h₆ := stepsTo_gather (i := []) (o := []) q a (a :: l) r none
  have h₇ := stepsTo_write (i := []) (r := []) q a (r.reverse ++ a :: l) [] none
  have h₈ : ((r.reverse ++ a :: l).filterMap M.read).reverse ++ [] = v := by
    rw [← M.filterMap_read_of_shows hv, List.append_nil, ← List.filterMap_reverse]
    simp
  have h₉ : (((w.map M.input).reverse ++ []).reverse ++ []) = w.map M.input := by simp
  rw [h₉] at h₄
  rw [h₈] at h₇
  rw [initList_toStacks, haltList_toStacks]
  refine ⟨_, ?_, h₃.trans (h₄.trans (h₂.trans (.head h₅ (h₆.trans h₇))))⟩
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
    List.length_cons, List.length_tail] at hl ⊢
  omega

end Machine

end Checks.OneTape
