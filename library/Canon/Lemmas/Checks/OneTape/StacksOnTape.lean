/-
Stacks on one tape: the simulation of a stack machine by a Turing machine with one tape.
-/
import Canon.Lemmas.TM2.Run
import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Stacks on one tape

A program for a stack machine whose stacks `K` have letters in one alphabet `A` is carried out by a
Turing machine with one tape.  The stacks lie above each other on the tape, with their bottoms at
one marked cell and their tops to the left, so that the word on a stack can be read from the left to
the right.  To act on a stack the head walks from the mark to the top of the stack and back.

## Main definitions

* `Checks.OneTape.sim`: the machine with one tape.
* `Checks.OneTape.At S h T`: the tape `T` holds the stacks `S`, the head stands `h` cells from the
  mark.

## Main results

* `Checks.OneTape.exists_stepsTo_exec`: the machine carries out a statement.
* `Checks.OneTape.exists_stepsTo_run`: the machine carries out a run, and the time is at most the
  product of the time of the run with the height of the stacks, up to a constant.
-/

namespace Checks.OneTape

open Turing StateTransition

variable {K A Λ σ : Type} [DecidableEq K]

/-- The letters of the tape: a mark for the bottoms of the stacks, and for each stack a letter or
nothing. -/
abbrev Cell (K A : Type) : Type :=
  Bool × (K → Option A)

/-- The cell at the place `i` of the tape, if the mark is at `0` and the stacks are `S`. -/
def column (S : K → List A) : ℤ → Cell K A
  | .ofNat 0 => (true, fun _ => none)
  | .ofNat (_ + 1) => default
  | .negSucc h => (false, fun k => (S k).reverse[h]?)

/-- The tape `T` holds the stacks `S`, and the head stands `h` cells to the left of the mark. -/
def At (S : K → List A) (h : ℕ) (T : Tape (Cell K A)) : Prop :=
  ∀ i : ℤ, T.nth i = column S (i - h)

/-- The phases of the machine: it looks for the end of the input, carries out a statement at the
mark, walks to the top of a stack, takes a letter, walks back, takes the mark away, walks to the
first letter of the output, and stops. -/
inductive Phase
  | scan | exec | seek | take | back | erase | last | stop
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.scan, .exec, .seek, .take, .back, .erase, .last, .stop}, fun l => by cases l <;> simp⟩

/-- The states of the machine: a phase, the statement to be carried out and the state of the stack
machine. -/
abbrev SimState (K A Λ σ : Type) : Type :=
  Phase × TM2.Stmt (fun _ : K => A) Λ σ × σ

open Classical in
/-- The machine with one tape that carries out the program `m`. -/
noncomputable def sim (m : Λ → TM2.Stmt (fun _ : K => A) Λ σ) (main : Λ) (v₀ : σ) :
    SimState K A Λ σ → Cell K A → Option (SimState K A Λ σ × TM0.Stmt (Cell K A))
  | (.scan, q, v), a => if a = default then some ((.exec, m main, v₀), .write (true, fun _ => none))
      else some ((.scan, q, v), .move .right)
  | (.exec, .load f q, v), a => some ((.exec, q, f v), .write a)
  | (.exec, .branch p q₁ q₂, v), a => some ((.exec, cond (p v) q₁ q₂, v), .write a)
  | (.exec, .goto f, v), a => some ((.exec, m (f v), v), .write a)
  | (.exec, .halt, v), _ => some ((.erase, .halt, v), .write default)
  | (.exec, q, v), _ => some ((.seek, q, v), .move .left)
  | (.seek, .push k g q, v), a => if (a.2 k).isSome then some ((.seek, .push k g q, v), .move .left)
      else some ((.back, q, v), .write (a.1, Function.update a.2 k (some (g v))))
  | (.seek, .peek k g q, v), a => if (a.2 k).isSome then some ((.seek, .peek k g q, v), .move .left)
      else some ((.take, .peek k g q, v), .move .right)
  | (.seek, .pop k g q, v), a => if (a.2 k).isSome then some ((.seek, .pop k g q, v), .move .left)
      else some ((.take, .pop k g q, v), .move .right)
  | (.take, .peek k g q, v), a => some ((.back, q, g v (a.2 k)), .write a)
  | (.take, .pop k g q, v), a =>
      some ((.back, q, g v (a.2 k)), .write (a.1, Function.update a.2 k none))
  | (.back, q, v), a => if a.1 then some ((.exec, q, v), .write a)
      else some ((.back, q, v), .move .right)
  | (.erase, q, v), _ => some ((.last, q, v), .move .left)
  | (.last, q, v), a => if a = default then some ((.stop, q, v), .move .right)
      else some ((.last, q, v), .move .left)
  | _, _ => none

section At

variable {S : K → List A} {h : ℕ} {T : Tape (Cell K A)}

omit [DecidableEq K] in
/-- The cells to the left of the mark. -/
theorem column_neg (S : K → List A) (h : ℕ) :
    column S (-(h + 1 : ℕ)) = (false, fun k => (S k).reverse[h]?) :=
  rfl

omit [DecidableEq K] in
/-- The head reads the cell at its place. -/
theorem At.head (hT : At S h T) : T.head = column S (-h) := by
  rw [← Tape.nth_zero, hT, zero_sub]

omit [DecidableEq K] in
/-- A step to the left. -/
theorem At.left (hT : At S h T) : At S (h + 1) (T.move .left) := fun i => by
  rw [Tape.move_left_nth, hT, Nat.cast_add_one, sub_sub, add_comm (1 : ℤ)]

omit [DecidableEq K] in
/-- A step to the right. -/
theorem At.right (hT : At S (h + 1) T) : At S h (T.move .right) := fun i => by
  rw [Tape.move_right_nth, hT, Nat.cast_add_one, add_sub_add_right_eq_sub]

omit [DecidableEq K] in
/-- Writing a letter changes the stacks at the place of the head. -/
theorem At.write {S' : K → List A} (hT : At S h T) {b : Cell K A} (hb : column S' (-h) = b)
    (hS : ∀ i : ℤ, i ≠ -h → column S' i = column S i) : At S' h (T.write b) := fun i => by
  rw [Tape.write_nth]
  split_ifs with hi
  · rw [hi, zero_sub, hb]
  · rw [hT, hS]
    omega

/-- A letter is written on the top of a stack. -/
theorem At.push {k : K} (hT : At S ((S k).length + 1) T) (x : A) :
    At (Function.update S k (x :: S k)) ((S k).length + 1)
      (T.write (T.head.1, Function.update T.head.2 k (some x))) := by
  refine hT.write ?_ fun i hi => ?_
  · rw [hT.head, column_neg, column_neg]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · obtain (_ | n) | n := i
    · rfl
    · rfl
    · refine Prod.ext rfl (funext fun j => ?_)
      show (Function.update S k (x :: S k) j).reverse[n]? = (S j).reverse[n]?
      by_cases hj : j = k
      · subst hj
        have hn : n ≠ (S j).length := fun h => hi (by rw [h]; rfl)
        rw [Function.update_self, List.reverse_cons]
        rcases lt_or_gt_of_ne hn with hn | hn
        · rw [List.getElem?_append_left (by simpa using hn)]
        · rw [List.getElem?_eq_none (by simpa using hn),
            List.getElem?_eq_none (by simpa using hn.le)]
      · rw [Function.update_of_ne hj]

/-- The top of a stack is read, and can be taken away. -/
theorem At.pop {k : K} (hT : At S (S k).length T) : T.head.2 k = (S k).head? ∧
    At (Function.update S k (S k).tail) (S k).length
      (T.write (T.head.1, Function.update T.head.2 k none)) := by
  generalize hl : S k = l at hT ⊢
  cases l with
  | nil =>
    have h1 : T.head = (true, fun _ => none) := hT.head
    have h2 : (T.head.1, Function.update T.head.2 k none) = T.head := by
      rw [h1, Function.update_eq_self_iff.2 rfl]
    refine ⟨by rw [h1]; rfl, ?_⟩
    rw [h2, Tape.write_self, List.tail_nil, Function.update_eq_self_iff.2 hl.symm]
    exact hT
  | cons x l =>
    have h1 : T.head = (false, fun j => (S j).reverse[l.length]?) := hT.head
    refine ⟨by simp [h1, hl], hT.write ?_ fun i hi => ?_⟩
    · rw [h1, List.length_cons, column_neg]
      refine Prod.ext rfl (funext fun j => ?_)
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    · obtain (_ | n) | n := i
      · rfl
      · rfl
      · refine Prod.ext rfl (funext fun j => ?_)
        show (Function.update S k (x :: l).tail j).reverse[n]? = (S j).reverse[n]?
        by_cases hj : j = k
        · subst hj
          have hn : n ≠ l.length := fun h => hi (by rw [h]; rfl)
          rw [Function.update_self, hl, List.reverse_cons, List.tail_cons]
          rcases lt_or_gt_of_ne hn with hn | hn
          · rw [List.getElem?_append_left (by simpa using hn)]
          · rw [List.getElem?_eq_none (by simpa using hn.le),
              List.getElem?_eq_none (by simpa using hn)]
        · rw [Function.update_of_ne hj]

end At

section Steps

variable {Γ Λ' : Type} [Inhabited Γ] [Inhabited Λ'] {M : TM0.Machine Γ Λ'} {q q' : Λ'} {T : Tape Γ}

/-- A step that moves the head. -/
theorem step_move {d : Dir} (h : M q T.head = some (q', .move d)) :
    TM0.step M ⟨q, T⟩ = some ⟨q', T.move d⟩ := by
  simp [TM0.step, h]

/-- A step that writes a letter. -/
theorem step_write {a : Γ} (h : M q T.head = some (q', .write a)) :
    TM0.step M ⟨q, T⟩ = some ⟨q', T.write a⟩ := by
  simp [TM0.step, h]

/-- A step that writes the letter that stands there already. -/
theorem step_stay (h : M q T.head = some (q', .write T.head)) :
    TM0.step M ⟨q, T⟩ = some ⟨q', T⟩ := by
  rw [step_write h, Tape.write_self]

end Steps

instance : Inhabited Phase :=
  ⟨.scan⟩

omit [DecidableEq K] in
/-- The number of instructions on the longest branch of a statement. -/
def depth : TM2.Stmt (fun _ : K => A) Λ σ → ℕ
  | .push _ _ q => depth q + 1
  | .peek _ _ q => depth q + 1
  | .pop _ _ q => depth q + 1
  | .load _ q => depth q + 1
  | .branch _ q₁ q₂ => max (depth q₁) (depth q₂) + 1
  | .goto _ => 1
  | .halt => 0

/-- A statement lengthens no stack by more letters than it has instructions. -/
theorem length_stepAux_le (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) (S : K → List A) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + depth q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h1 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 := by
      by_cases h : k = k'
      · subst h; simp
      · simp [h]
    have := ih v (Function.update S k' (f v :: S k'))
    simp only [TM2.stepAux, depth]
    omega
  | peek k' f q ih =>
    have := ih (f v (S k').head?) S
    simp only [TM2.stepAux, depth]
    omega
  | pop k' f q ih =>
    have h1 : (Function.update S k' (S k').tail k).length ≤ (S k).length := by
      by_cases h : k = k'
      · subst h; simp
      · simp [h]
    have := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    simp only [TM2.stepAux, depth]
    omega
  | load a q ih =>
    have := ih (a v) S
    simp only [TM2.stepAux, depth]
    omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ v S
    have h₂ := ih₂ v S
    simp only [TM2.stepAux, depth]
    cases f v <;> simp only [cond_true, cond_false] <;> omega
  | goto f => simp [TM2.stepAux]
  | halt => simp [TM2.stepAux]

section Sim

variable [Inhabited σ] (m : Λ → TM2.Stmt (fun _ : K => A) Λ σ) (main : Λ) (v₀ : σ)

/-- The step function of the machine with one tape. -/
noncomputable abbrev simStep :
    TM0.Cfg (Cell K A) (SimState K A Λ σ) → Option (TM0.Cfg (Cell K A) (SimState K A Λ σ)) :=
  TM0.step (sim m main v₀ : TM0.Machine (Cell K A) (SimState K A Λ σ))

variable {m main v₀} {S : K → List A} {h : ℕ} {T : Tape (Cell K A)}

/-- From every place the machine walks back to the mark and goes on. -/
theorem exists_stepsTo_back (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) :
    ∀ {h : ℕ} {T : Tape (Cell K A)}, At S h T → ∃ T', At S 0 T' ∧
      StepsTo (simStep m main v₀) (h + 1) ⟨(.back, q, v), T⟩ ⟨(.exec, q, v), T'⟩
  | 0, T, hT => ⟨T, hT, .single (step_stay (by
      have h1 : T.head.1 = true := congrArg Prod.fst hT.head
      simp [sim, h1]))⟩
  | h + 1, T, hT => by
    obtain ⟨T', hT', hs⟩ := exists_stepsTo_back q v hT.right
    refine ⟨T', hT', .head (step_move ?_) hs⟩
    have h1 : T.head.1 = false := congrArg Prod.fst hT.head
    simp [sim, h1]

/-- The machine walks to the first free cell of a stack. -/
theorem exists_stepsTo_seek {q : TM2.Stmt (fun _ : K => A) Λ σ} {v : σ} {k : K}
    (hq : ∀ a, (a.2 k).isSome → sim m main v₀ (.seek, q, v) a =
      some ((.seek, q, v), .move .left)) :
    ∀ {d h : ℕ} {T : Tape (Cell K A)}, At S (h + 1) T → h + d = (S k).length →
      ∃ T', At S ((S k).length + 1) T' ∧
        StepsTo (simStep m main v₀) d ⟨(.seek, q, v), T⟩ ⟨(.seek, q, v), T'⟩
  | 0, h, T, hT, hd => ⟨T, hd ▸ hT, .refl _ _⟩
  | d + 1, h, T, hT, hd => by
    obtain ⟨T', hT', hs⟩ := exists_stepsTo_seek hq (d := d) hT.left (by omega)
    refine ⟨T', hT', .head (step_move (hq _ ?_)) hs⟩
    rw [hT.head, column_neg]
    show ((S k).reverse[h]?).isSome
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.isSome_some]

/-- From the mark the machine walks to the first free cell of a stack. -/
theorem exists_stepsTo_top {q : TM2.Stmt (fun _ : K => A) Λ σ} {v : σ} {k : K}
    (hq : ∀ a, (a.2 k).isSome → sim m main v₀ (.seek, q, v) a =
      some ((.seek, q, v), .move .left))
    (hq' : ∀ a, sim m main v₀ (.exec, q, v) a = some ((.seek, q, v), .move .left))
    (hT : At S 0 T) : ∃ T', At S ((S k).length + 1) T' ∧ T'.head.2 k = none ∧
      StepsTo (simStep m main v₀) ((S k).length + 1) ⟨(.exec, q, v), T⟩ ⟨(.seek, q, v), T'⟩ := by
  obtain ⟨T', hT', hs⟩ := exists_stepsTo_seek (k := k) hq (h := 0) hT.left (zero_add _)
  refine ⟨T', hT', ?_, .head (step_move (hq' _)) hs⟩
  rw [hT'.head, column_neg]
  simp

/-- A letter is put on a stack. -/
theorem exists_stepsTo_push (k : K) (g : σ → A) (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ)
    (hT : At S 0 T) : ∃ T', At (Function.update S k (g v :: S k)) 0 T' ∧
      StepsTo (simStep m main v₀) (2 * (S k).length + 4) ⟨(.exec, .push k g q, v), T⟩
        ⟨(.exec, q, v), T'⟩ := by
  obtain ⟨T₁, hT₁, h₁, hs₁⟩ := exists_stepsTo_top (m := m) (main := main) (v₀ := v₀)
    (q := .push k g q) (v := v) (k := k) (fun a ha => by simp [sim, ha]) (fun a => rfl) hT
  obtain ⟨T₂, hT₂, hs₂⟩ := exists_stepsTo_back (m := m) (main := main) (v₀ := v₀) q v
    (hT₁.push (g v))
  refine ⟨T₂, hT₂, ?_⟩
  have := hs₁.trans (.head (step_write (by simp [sim, h₁])) hs₂)
  convert this using 1
  omega

/-- The machine walks from the mark to the top of a stack, in order to read it. -/
theorem exists_stepsTo_take {q : TM2.Stmt (fun _ : K => A) Λ σ} {v : σ} {k : K}
    (hq : ∀ a, sim m main v₀ (.seek, q, v) a = if (a.2 k).isSome then
      some ((.seek, q, v), .move .left) else some ((.take, q, v), .move .right))
    (hq' : ∀ a, sim m main v₀ (.exec, q, v) a = some ((.seek, q, v), .move .left))
    (hT : At S 0 T) : ∃ T', At S (S k).length T' ∧
      StepsTo (simStep m main v₀) ((S k).length + 2) ⟨(.exec, q, v), T⟩ ⟨(.take, q, v), T'⟩ := by
  obtain ⟨T₁, hT₁, h₁, hs₁⟩ := exists_stepsTo_top (m := m) (main := main) (v₀ := v₀)
    (fun a ha => by rw [hq, if_pos ha]) hq' hT
  exact ⟨_, hT₁.right, hs₁.trans (.single (step_move (by rw [hq, h₁]; rfl)))⟩

/-- The top of a stack is read. -/
theorem exists_stepsTo_peek (k : K) (g : σ → Option A → σ)
    (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) (hT : At S 0 T) : ∃ T', At S 0 T' ∧
      StepsTo (simStep m main v₀) (2 * (S k).length + 4) ⟨(.exec, .peek k g q, v), T⟩
        ⟨(.exec, q, g v (S k).head?), T'⟩ := by
  obtain ⟨T₁, hT₁, hs₁⟩ := exists_stepsTo_take (m := m) (main := main) (v₀ := v₀)
    (q := .peek k g q) (v := v) (k := k) (fun a => rfl) (fun a => rfl) hT
  obtain ⟨T₂, hT₂, hs₂⟩ := exists_stepsTo_back (m := m) (main := main) (v₀ := v₀) q
    (g v (S k).head?) hT₁
  refine ⟨T₂, hT₂, ?_⟩
  have := hs₁.trans (.head (step_stay (by rw [← hT₁.pop.1]; rfl)) hs₂)
  convert this using 1
  omega

/-- The top of a stack is taken away. -/
theorem exists_stepsTo_pop (k : K) (g : σ → Option A → σ)
    (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) (hT : At S 0 T) :
    ∃ T', At (Function.update S k (S k).tail) 0 T' ∧
      StepsTo (simStep m main v₀) (2 * (S k).length + 4) ⟨(.exec, .pop k g q, v), T⟩
        ⟨(.exec, q, g v (S k).head?), T'⟩ := by
  obtain ⟨T₁, hT₁, hs₁⟩ := exists_stepsTo_take (m := m) (main := main) (v₀ := v₀)
    (q := .pop k g q) (v := v) (k := k) (fun a => rfl) (fun a => rfl) hT
  obtain ⟨T₂, hT₂, hs₂⟩ := exists_stepsTo_back (m := m) (main := main) (v₀ := v₀) q
    (g v (S k).head?) hT₁.pop.2
  refine ⟨T₂, hT₂, ?_⟩
  have := hs₁.trans (.head (step_write (by rw [← hT₁.pop.1]; rfl)) hs₂)
  convert this using 1
  omega

/-- **The machine carries out a statement**, in a time that is at most the product of the number
of its instructions with the height of the stacks, up to a constant. -/
theorem exists_stepsTo_exec {H : ℕ} (q : TM2.Stmt (fun _ : K => A) Λ σ) (v : σ) {S : K → List A}
    {T : Tape (Cell K A)} (hT : At S 0 T) (hS : ∀ k, (S k).length + depth q ≤ H) :
    ∃ n ≤ depth q * (2 * H + 4), ∃ T', At (TM2.stepAux q v S).stk 0 T' ∧
      StepsTo (simStep m main v₀) n ⟨(.exec, q, v), T⟩
        ⟨(.exec, (TM2.stepAux q v S).l.elim .halt m, (TM2.stepAux q v S).var), T'⟩ := by
  induction q generalizing v S T with
  | push k g q ih =>
    obtain ⟨T₁, hT₁, h₁⟩ := exists_stepsTo_push (m := m) (main := main) (v₀ := v₀) k g q v hT
    obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih v hT₁ fun j => by
      have := hS j
      rw [depth] at this
      by_cases h : j = k
      · subst h
        rw [Function.update_self, List.length_cons]
        omega
      · rw [Function.update_of_ne h]
        omega
    refine ⟨_, ?_, T₂, hT₂, h₁.trans h₂⟩
    have := hS k
    rw [depth, add_mul, one_mul]
    omega
  | peek k g q ih =>
    obtain ⟨T₁, hT₁, h₁⟩ := exists_stepsTo_peek (m := m) (main := main) (v₀ := v₀) k g q v hT
    obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih (g v (S k).head?) hT₁ fun j => by
      have := hS j
      rw [depth] at this
      omega
    refine ⟨_, ?_, T₂, hT₂, h₁.trans h₂⟩
    have := hS k
    rw [depth, add_mul, one_mul]
    omega
  | pop k g q ih =>
    obtain ⟨T₁, hT₁, h₁⟩ := exists_stepsTo_pop (m := m) (main := main) (v₀ := v₀) k g q v hT
    obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih (g v (S k).head?) hT₁ fun j => by
      have := hS j
      rw [depth] at this
      by_cases h : j = k
      · subst h
        rw [Function.update_self, List.length_tail]
        omega
      · rw [Function.update_of_ne h]
        omega
    refine ⟨_, ?_, T₂, hT₂, h₁.trans h₂⟩
    have := hS k
    rw [depth, add_mul, one_mul]
    omega
  | load a q ih =>
    obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih (a v) hT fun j => by
      have := hS j
      rw [depth] at this
      omega
    refine ⟨_, ?_, T₂, hT₂, .head (step_stay rfl) h₂⟩
    rw [depth, add_mul, one_mul]
    omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    have hm₁ : depth q₁ * (2 * H + 4) ≤ max (depth q₁) (depth q₂) * (2 * H + 4) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have hm₂ : depth q₂ * (2 * H + 4) ≤ max (depth q₁) (depth q₂) * (2 * H + 4) :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    cases hp : p v with
    | true =>
      obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih₁ v hT fun j => by
        have := hS j
        rw [depth] at this
        omega
      simp only [TM2.stepAux, hp, cond_true]
      refine ⟨_, ?_, T₂, hT₂, .head (step_stay (by simp [sim, hp])) h₂⟩
      rw [depth, add_mul, one_mul]
      omega
    | false =>
      obtain ⟨n, hn, T₂, hT₂, h₂⟩ := ih₂ v hT fun j => by
        have := hS j
        rw [depth] at this
        omega
      simp only [TM2.stepAux, hp, cond_false]
      refine ⟨_, ?_, T₂, hT₂, .head (step_stay (by simp [sim, hp])) h₂⟩
      rw [depth, add_mul, one_mul]
      omega
  | goto f => exact ⟨1, by rw [depth]; omega, T, hT, .single (step_stay rfl)⟩
  | halt => exact ⟨0, Nat.zero_le _, T, hT, .refl _ _⟩

/-- **The machine carries out a run** of the stack machine. -/
theorem exists_stepsTo_run {D H : ℕ} (hD : ∀ l, depth (m l) ≤ D) :
    ∀ {n : ℕ} {c d : TM2.Cfg (fun _ : K => A) Λ σ} {T : Tape (Cell K A)}, At c.stk 0 T →
      (∀ k, (c.stk k).length + D * n ≤ H) → StepsTo (TM2.step m) n c d →
      ∃ N ≤ n * (D * (2 * H + 4)), ∃ T', At d.stk 0 T' ∧
        StepsTo (simStep m main v₀) N ⟨(.exec, c.l.elim .halt m, c.var), T⟩
          ⟨(.exec, d.l.elim .halt m, d.var), T'⟩
  | 0, c, d, T, hT, _, h => by
    obtain rfl := stepsTo_zero.1 h
    exact ⟨0, by omega, T, hT, .refl _ _⟩
  | n + 1, ⟨l, v, S⟩, d, T, hT, hS, h => by
    obtain ⟨c', hc', h'⟩ := stepsTo_succ.1 h
    cases l with
    | none => cases hc'
    | some l =>
      obtain rfl : TM2.stepAux (m l) v S = c' := Option.some.inj hc'
      have hl := hD l
      obtain ⟨N₁, hN₁, T₁, hT₁, h₁⟩ := exists_stepsTo_exec (m := m) (main := main) (v₀ := v₀)
        (H := H) (m l) v hT fun k => by
          have h₁ : (S k).length + D * (n + 1) ≤ H := hS k
          rw [mul_add, mul_one] at h₁
          exact (Nat.add_le_add_left (hl.trans (Nat.le_add_left _ _)) _).trans h₁
      obtain ⟨N₂, hN₂, T₂, hT₂, h₂⟩ := exists_stepsTo_run hD (H := H) hT₁ (fun k => by
        have h₁ : (S k).length + D * (n + 1) ≤ H := hS k
        have h₂ := length_stepAux_le (m l) v S k
        rw [mul_add, mul_one] at h₁
        change ((TM2.stepAux (m l) v S).stk k).length + D * n ≤ H
        omega) h'
      refine ⟨N₁ + N₂, ?_, T₂, hT₂, h₁.trans h₂⟩
      have := Nat.mul_le_mul_right (2 * H + 4) hl
      rw [add_mul, one_mul]
      omega

end Sim

end Checks.OneTape
