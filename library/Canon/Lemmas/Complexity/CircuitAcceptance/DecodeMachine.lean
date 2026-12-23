import Canon.Lemmas.Complexity.CircuitAcceptance.Defs
import Canon.Lemmas.TM2.Run

/-!
# A stack machine that writes the circuit of a word of instructions

`Complexity.CircuitAcceptance.decodeComputer iS iF` reads a word of instructions for a pointer on
a register (`Complexity.CircuitAcceptance.Instr`) and writes the description
`Complexity.InBQP.circuitCode` of the circuit `decodeFrom iS iF 0 w` that the word stands for.

The machine keeps the position of the pointer in unary on a stack. For each instruction that
places a gate it writes the index of the gate in unary and a separator, copies the pointer stack
(through an auxiliary stack) and writes a second separator. All this goes to a work stack, on
which the description appears in reverse; at the end of the input the pointer stack is emptied
and the work stack is poured onto the output stack.

## Main declarations

* `decodeComputer`, `decodeAux`: the machine, bare and with its alphabets.
* `decodeComputer_stepsTo_copy`, `decodeComputer_stepsTo_emit`, `decodeComputer_stepsTo_rev`: the
  runs of its loops, with the numbers of steps.
* `exists_decodeMachine`: a machine computes `w ↦ circuitCode (decodeFrom iS iF 0 w)` in
  polynomial time.
-/

namespace Complexity.CircuitAcceptance

open Turing StateTransition TM2

variable {N : ℕ}

/-! ### Lengths of descriptions -/

/-- The description of a circuit whose first step is `(i, p)`. -/
theorem circuitCode_cons (i : Fin N) (p : ℕ) (c : List (Fin N × ℕ)) :
    InBQP.circuitCode ((i, p) :: c) =
      List.replicate i true ++ false :: (List.replicate p true ++ [false]) ++
        InBQP.circuitCode c := by
  simp [InBQP.circuitCode]

/-- The description of the empty circuit is the empty word. -/
theorem circuitCode_nil : InBQP.circuitCode ([] : List (Fin N × ℕ)) = [] := rfl

/-- The description of the circuit of a word of `m` instructions, the pointer starting at the
qubit `p`, has at most `m * (N + p + m + 1)` letters. -/
theorem length_circuitCode_decodeFrom_le (iS iF : Fin N) (w : List (Instr N)) :
    ∀ p : ℕ, (InBQP.circuitCode (decodeFrom iS iF p w)).length ≤
      w.length * (N + p + w.length + 1) := by
  have key : ∀ (j : Fin N) (p m : ℕ) (c : List (Fin N × ℕ)),
      (InBQP.circuitCode c).length ≤ m * (N + p + m + 1) →
      (InBQP.circuitCode ((j, p) :: c)).length ≤ (m + 1) * (N + p + (m + 1) + 1) := by
    intro j p m c h
    rw [circuitCode_cons]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have hj := j.isLt
    nlinarith
  induction w with
  | nil => intro p; simp [decodeFrom, circuitCode_nil]
  | cons x w ih =>
    intro p
    cases x with
    | inc =>
      have h := ih (p + 1)
      simp only [decodeFrom, List.length_cons]
      nlinarith
    | dec =>
      have h := ih (p - 1)
      have hp : p - 1 ≤ p := Nat.sub_le p 1
      simp only [decodeFrom, List.length_cons]
      nlinarith
    | sw => exact key iS p w.length _ (ih p)
    | fr => exact key iF p w.length _ (ih p)
    | gate i => exact key i p w.length _ (ih p)

/-! ### The machine -/

/-- The stacks of the decoding machine: the input, the output, the work stack that receives the
description in reverse, the pointer stack and the auxiliary stack used to copy it. -/
inductive DecodeStack : Type
  | inp : DecodeStack
  | out : DecodeStack
  | tmp : DecodeStack
  | ptr : DecodeStack
  | aux : DecodeStack
  deriving DecidableEq

/-- There are five stacks. -/
instance : Fintype DecodeStack :=
  ⟨{.inp, .out, .tmp, .ptr, .aux}, fun x => by cases x <;> simp⟩

/-- The labels of the decoding machine: read an instruction, copy the pointer stack, restore the
pointer stack, empty the pointer stack, pour the work stack onto the output stack. -/
inductive DecodeLabel : Type
  | main : DecodeLabel
  | copy : DecodeLabel
  | restore : DecodeLabel
  | finish : DecodeLabel
  | rev : DecodeLabel
  deriving DecidableEq

/-- There are five labels. -/
instance : Fintype DecodeLabel :=
  ⟨{.main, .copy, .restore, .finish, .rev}, fun x => by cases x <;> simp⟩

/-- The alphabets of the stacks of the decoding machine: instructions on the input stack, bits
on the other stacks. -/
abbrev decodeΓ (N : ℕ) : DecodeStack → Type
  | .inp => Instr N
  | .out => Bool
  | .tmp => Bool
  | .ptr => Bool
  | .aux => Bool

/-- The stacks of the decoding machine: `i` on the input stack, `o` on the output stack, `t` on
the work stack, `p` on the pointer stack and `a` on the auxiliary stack. -/
def decodeStk (i : List (Instr N)) (o t p a : List Bool) : ∀ k, List (decodeΓ N k)
  | .inp => i
  | .out => o
  | .tmp => t
  | .ptr => p
  | .aux => a

/-- The input stack of `decodeStk`. -/
@[simp] theorem decodeStk_inp (i : List (Instr N)) (o t p a : List Bool) :
    decodeStk i o t p a .inp = i := rfl

/-- The output stack of `decodeStk`. -/
@[simp] theorem decodeStk_out (i : List (Instr N)) (o t p a : List Bool) :
    decodeStk i o t p a .out = o := rfl

/-- The work stack of `decodeStk`. -/
@[simp] theorem decodeStk_tmp (i : List (Instr N)) (o t p a : List Bool) :
    decodeStk i o t p a .tmp = t := rfl

/-- The pointer stack of `decodeStk`. -/
@[simp] theorem decodeStk_ptr (i : List (Instr N)) (o t p a : List Bool) :
    decodeStk i o t p a .ptr = p := rfl

/-- The auxiliary stack of `decodeStk`. -/
@[simp] theorem decodeStk_aux (i : List (Instr N)) (o t p a : List Bool) :
    decodeStk i o t p a .aux = a := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_decodeStk_inp (i i' : List (Instr N)) (o t p a : List Bool) :
    Function.update (decodeStk i o t p a) .inp i' = decodeStk i' o t p a := by
  funext k; cases k <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_decodeStk_out (i : List (Instr N)) (o o' t p a : List Bool) :
    Function.update (decodeStk i o t p a) .out o' = decodeStk i o' t p a := by
  funext k; cases k <;> rfl

/-- Replacing the work stack. -/
@[simp] theorem update_decodeStk_tmp (i : List (Instr N)) (o t t' p a : List Bool) :
    Function.update (decodeStk i o t p a) .tmp t' = decodeStk i o t' p a := by
  funext k; cases k <;> rfl

/-- Replacing the pointer stack. -/
@[simp] theorem update_decodeStk_ptr (i : List (Instr N)) (o t p p' a : List Bool) :
    Function.update (decodeStk i o t p a) .ptr p' = decodeStk i o t p' a := by
  funext k; cases k <;> rfl

/-- Replacing the auxiliary stack. -/
@[simp] theorem update_decodeStk_aux (i : List (Instr N)) (o t p a a' : List Bool) :
    Function.update (decodeStk i o t p a) .aux a' = decodeStk i o t p a' := by
  funext k; cases k <;> rfl

/-- The state of the decoding machine: the instruction just read, and the bit just popped. -/
abbrev DecodeState (N : ℕ) : Type := Option (Instr N) × Option Bool

/-- Whether the letter read is the move to the right. -/
def instrIsInc : Option (Instr N) → Bool
  | some .inc => true
  | _ => false

/-- Whether the letter read is the move to the left. -/
def instrIsDec : Option (Instr N) → Bool
  | some .dec => true
  | _ => false

/-- The index of the gate that the letter read places, `0` for the moves and the end of the
word: `iS` for a SWAP and `iF` for a FREDKIN. -/
def instrIndex (iS iF : Fin N) : Option (Instr N) → ℕ
  | some .sw => iS
  | some .fr => iF
  | some (.gate i) => i
  | _ => 0

/-- The statement that writes `min m (f s)` letters `true` on the work stack, `s` being the
state, and goes on with `q`. -/
def pushTrues (f : DecodeState N → ℕ) :
    ℕ → Stmt (decodeΓ N) DecodeLabel (DecodeState N) →
      Stmt (decodeΓ N) DecodeLabel (DecodeState N)
  | 0, q => q
  | m + 1, q =>
    Stmt.branch (fun s => decide (m < f s))
      (Stmt.push DecodeStack.tmp (fun _ => true) (pushTrues f m q)) (pushTrues f m q)

/-- The effect of `pushTrues f m q`: the letters are written, then `q` is run. -/
theorem stepAux_pushTrues (f : DecodeState N → ℕ) (m : ℕ)
    (q : Stmt (decodeΓ N) DecodeLabel (DecodeState N)) (v : DecodeState N)
    (S : ∀ k, List (decodeΓ N k)) :
    stepAux (pushTrues f m q) v S =
      stepAux q v (Function.update S DecodeStack.tmp
        (List.replicate (min m (f v)) true ++ S DecodeStack.tmp)) := by
  induction m generalizing S with
  | zero => simp [pushTrues]
  | succ m ih =>
    by_cases h : m < f v
    · have e : min (m + 1) (f v) = m + 1 := Nat.min_eq_left h
      have e' : min m (f v) = m := Nat.min_eq_left h.le
      simp only [pushTrues, stepAux, h, decide_true, cond_true, ih, e, e',
        Function.update_self, Function.update_idem]
      congr 2
      rw [List.replicate_succ', List.append_assoc]
      rfl
    · have e : min (m + 1) (f v) = f v := Nat.min_eq_right (by omega)
      have e' : min m (f v) = f v := Nat.min_eq_right (by omega)
      simp only [pushTrues, stepAux, h, decide_false, cond_false, ih, e, e']

/-- The machine that writes the description of the circuit of a word of instructions. Label
`main` reads an instruction: a move changes the pointer stack; for a gate the index and a
separator go to the work stack and label `copy` follows. Label `copy` moves the pointer stack to
the auxiliary stack, with a copy on the work stack; label `restore` moves it back and adds the
second separator. At the end of the input, label `finish` empties the pointer stack and label
`rev` pours the work stack onto the output stack. -/
abbrev decodeComputer (iS iF : Fin N) : FinTM2 where
  K := DecodeStack
  k₀ := .inp
  k₁ := .out
  Γ := decodeΓ N
  Λ := DecodeLabel
  main := .main
  σ := DecodeState N
  initialState := (none, none)
  Γk₀Fin := (inferInstance : Fintype (Instr N))
  m := fun l => match l with
    | .main => Stmt.pop DecodeStack.inp (fun _ o => (o, none))
        (Stmt.branch (fun s => s.1.isSome)
          (Stmt.branch (fun s => instrIsInc s.1)
            (Stmt.push DecodeStack.ptr (fun _ => true) (Stmt.goto fun _ => .main))
            (Stmt.branch (fun s => instrIsDec s.1)
              (Stmt.pop DecodeStack.ptr (fun s _ => s) (Stmt.goto fun _ => .main))
              (pushTrues (fun s => instrIndex iS iF s.1) N
                (Stmt.push DecodeStack.tmp (fun _ => false) (Stmt.goto fun _ => .copy)))))
          (Stmt.goto fun _ => .finish))
    | .copy => Stmt.pop DecodeStack.ptr (fun _ o => (none, o))
        (Stmt.branch (fun s => s.2.isSome)
          (Stmt.push DecodeStack.tmp (fun _ => true)
            (Stmt.push DecodeStack.aux (fun _ => true) (Stmt.goto fun _ => .copy)))
          (Stmt.goto fun _ => .restore))
    | .restore => Stmt.pop DecodeStack.aux (fun _ o => (none, o))
        (Stmt.branch (fun s => s.2.isSome)
          (Stmt.push DecodeStack.ptr (fun _ => true) (Stmt.goto fun _ => .restore))
          (Stmt.push DecodeStack.tmp (fun _ => false) (Stmt.goto fun _ => .main)))
    | .finish => Stmt.pop DecodeStack.ptr (fun _ o => (none, o))
        (Stmt.branch (fun s => s.2.isSome) (Stmt.goto fun _ => .finish)
          (Stmt.goto fun _ => .rev))
    | .rev => Stmt.pop DecodeStack.tmp (fun _ o => (none, o))
        (Stmt.branch (fun s => s.2.isSome)
          (Stmt.push DecodeStack.out (fun s => s.2.getD false) (Stmt.goto fun _ => .rev))
          Stmt.halt)

variable (iS iF : Fin N)

/-- The initial configuration of `decodeComputer`. -/
theorem decodeComputer_initList (w : List (Instr N)) :
    initList (decodeComputer iS iF) w =
      ⟨some DecodeLabel.main, (none, none), decodeStk w [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configurations of `decodeComputer`. -/
theorem decodeComputer_haltList (v : List Bool) :
    haltList (decodeComputer iS iF) v = ⟨none, (none, none), decodeStk [] v [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-! ### Single steps -/

/-- Reading a move to the right lengthens the pointer stack. -/
theorem decodeComputer_step_inc (s : DecodeState N) (i : List (Instr N)) (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.main, s, decodeStk (Instr.inc :: i) o t p a⟩ =
      some ⟨some DecodeLabel.main, (some Instr.inc, none), decodeStk i o t (true :: p) a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, instrIsInc]
  rfl

/-- Reading a move to the left shortens the pointer stack, if it is not empty. -/
theorem decodeComputer_step_dec (s : DecodeState N) (i : List (Instr N)) (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.main, s, decodeStk (Instr.dec :: i) o t p a⟩ =
      some ⟨some DecodeLabel.main, (some Instr.dec, none), decodeStk i o t p.tail a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, instrIsInc, instrIsDec]
  rfl

/-- Reading an instruction `x` that places the gate `j`: the index `j` in unary and a separator
go to the work stack. -/
theorem decodeComputer_step_emit (s : DecodeState N) (x : Instr N) (j : Fin N)
    (hinc : instrIsInc (some x) = false) (hdec : instrIsDec (some x) = false)
    (hj : instrIndex iS iF (some x) = j) (i : List (Instr N)) (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.main, s, decodeStk (x :: i) o t p a⟩ =
      some ⟨some DecodeLabel.copy, (some x, none),
        decodeStk i o (false :: (List.replicate j true ++ t)) p a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux, hinc, hdec, hj, stepAux_pushTrues]
  rfl

/-- At the end of the input the pointer stack is emptied. -/
theorem decodeComputer_step_nil (s : DecodeState N) (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.main, s, decodeStk [] o t p a⟩ =
      some ⟨some DecodeLabel.finish, (none, none), decodeStk [] o t p a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Copying, a letter on the pointer stack: it goes to the auxiliary stack, and a letter `true`
to the work stack. -/
theorem decodeComputer_step_copy (s : DecodeState N) (b : Bool) (i : List (Instr N))
    (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.copy, s, decodeStk i o t (b :: p) a⟩ =
      some ⟨some DecodeLabel.copy, (none, some b),
        decodeStk i o (true :: t) p (true :: a)⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Copying, the pointer stack is empty: it is restored next. -/
theorem decodeComputer_step_copy_nil (s : DecodeState N) (i : List (Instr N))
    (o t a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.copy, s, decodeStk i o t [] a⟩ =
      some ⟨some DecodeLabel.restore, (none, none), decodeStk i o t [] a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Restoring, a letter on the auxiliary stack: it goes back to the pointer stack. -/
theorem decodeComputer_step_restore (s : DecodeState N) (b : Bool) (i : List (Instr N))
    (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.restore, s, decodeStk i o t p (b :: a)⟩ =
      some ⟨some DecodeLabel.restore, (none, some b), decodeStk i o t (true :: p) a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Restoring, the auxiliary stack is empty: the second separator is written and the next
instruction is read. -/
theorem decodeComputer_step_restore_nil (s : DecodeState N) (i : List (Instr N))
    (o t p : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.restore, s, decodeStk i o t p []⟩ =
      some ⟨some DecodeLabel.main, (none, none), decodeStk i o (false :: t) p []⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Emptying the pointer stack, a letter on it. -/
theorem decodeComputer_step_finish (s : DecodeState N) (b : Bool) (i : List (Instr N))
    (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.finish, s, decodeStk i o t (b :: p) a⟩ =
      some ⟨some DecodeLabel.finish, (none, some b), decodeStk i o t p a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- The pointer stack is empty: the work stack is poured out next. -/
theorem decodeComputer_step_finish_nil (s : DecodeState N) (i : List (Instr N))
    (o t a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.finish, s, decodeStk i o t [] a⟩ =
      some ⟨some DecodeLabel.rev, (none, none), decodeStk i o t [] a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Pouring, a letter on the work stack: it goes to the output stack. -/
theorem decodeComputer_step_rev (s : DecodeState N) (b : Bool) (i : List (Instr N))
    (o t p a : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.rev, s, decodeStk i o (b :: t) p a⟩ =
      some ⟨some DecodeLabel.rev, (none, some b), decodeStk i (b :: o) t p a⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Pouring, the work stack is empty: the machine halts. -/
theorem decodeComputer_step_rev_nil (s : DecodeState N) (o : List Bool) :
    (decodeComputer iS iF).step ⟨some DecodeLabel.rev, s, decodeStk [] o [] [] []⟩ =
      some (haltList (decodeComputer iS iF) o) := by
  rw [decodeComputer_haltList]
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-! ### Loops -/

/-- The loop that copies a pointer stack of `n` letters: `n + 1` steps. -/
theorem decodeComputer_stepsTo_copy (n : ℕ) (s : DecodeState N) (i : List (Instr N))
    (o t a : List Bool) :
    StepsTo (decodeComputer iS iF).step (n + 1)
      ⟨some DecodeLabel.copy, s, decodeStk i o t (List.replicate n true) a⟩
      ⟨some DecodeLabel.restore, (none, none),
        decodeStk i o (List.replicate n true ++ t) [] (List.replicate n true ++ a)⟩ := by
  induction n generalizing s t a with
  | zero => exact StepsTo.single (decodeComputer_step_copy_nil iS iF s i o t a)
  | succ n ih =>
    have h := ih (none, some true) (true :: t) (true :: a)
    have e : ∀ l : List Bool, List.replicate n true ++ true :: l =
        List.replicate (n + 1) true ++ l := fun l => by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e, e] at h
    exact StepsTo.head (decodeComputer_step_copy iS iF s true i o t _ a) h

/-- The loop that restores a pointer stack of `n` letters and writes the separator: `n + 1`
steps. -/
theorem decodeComputer_stepsTo_restore (n : ℕ) (s : DecodeState N) (i : List (Instr N))
    (o t p : List Bool) :
    StepsTo (decodeComputer iS iF).step (n + 1)
      ⟨some DecodeLabel.restore, s, decodeStk i o t p (List.replicate n true)⟩
      ⟨some DecodeLabel.main, (none, none),
        decodeStk i o (false :: t) (List.replicate n true ++ p) []⟩ := by
  induction n generalizing s p with
  | zero => exact StepsTo.single (decodeComputer_step_restore_nil iS iF s i o t p)
  | succ n ih =>
    have h := ih (none, some true) (true :: p)
    have e : List.replicate n true ++ true :: p = List.replicate (n + 1) true ++ p := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h
    exact StepsTo.head (decodeComputer_step_restore iS iF s true i o t p _) h

/-- The loop that empties a pointer stack of `n` letters: `n + 1` steps. -/
theorem decodeComputer_stepsTo_finish (n : ℕ) (s : DecodeState N) (i : List (Instr N))
    (o t a : List Bool) :
    StepsTo (decodeComputer iS iF).step (n + 1)
      ⟨some DecodeLabel.finish, s, decodeStk i o t (List.replicate n true) a⟩
      ⟨some DecodeLabel.rev, (none, none), decodeStk i o t [] a⟩ := by
  induction n generalizing s with
  | zero => exact StepsTo.single (decodeComputer_step_finish_nil iS iF s i o t a)
  | succ n ih =>
    exact StepsTo.head (decodeComputer_step_finish iS iF s true i o t _ a) (ih (none, some true))

/-- The loop that pours the work stack onto the output stack and halts: one step more than the
work stack has letters. -/
theorem decodeComputer_stepsTo_rev (t : List Bool) (s : DecodeState N) (o : List Bool) :
    StepsTo (decodeComputer iS iF).step (t.length + 1)
      ⟨some DecodeLabel.rev, s, decodeStk [] o t [] []⟩
      (haltList (decodeComputer iS iF) (t.reverse ++ o)) := by
  induction t generalizing s o with
  | nil => exact StepsTo.single (decodeComputer_step_rev_nil iS iF s o)
  | cons b t ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact StepsTo.head (decodeComputer_step_rev iS iF s b [] o t [] []) (ih (none, some b) (b :: o))

/-! ### The run -/

/-- The work of an instruction `x` that places the gate `j`, the pointer being at the qubit `p`:
after `2 * p + 3` steps the description of the step `(j, p)` is on the work stack, in reverse. -/
theorem decodeComputer_stepsTo_emit (s : DecodeState N) (x : Instr N) (j : Fin N)
    (hinc : instrIsInc (some x) = false) (hdec : instrIsDec (some x) = false)
    (hj : instrIndex iS iF (some x) = j) (i : List (Instr N)) (t : List Bool) (p : ℕ)
    (c : List (Fin N × ℕ)) :
    StepsTo (decodeComputer iS iF).step (2 * p + 3)
      ⟨some DecodeLabel.main, s, decodeStk (x :: i) [] ((InBQP.circuitCode c).reverse ++ t)
        (List.replicate p true) []⟩
      ⟨some DecodeLabel.main, (none, none),
        decodeStk i [] ((InBQP.circuitCode (c ++ [(j, p)])).reverse ++ t)
          (List.replicate p true) []⟩ := by
  have h₁ := StepsTo.single (decodeComputer_step_emit iS iF s x j hinc hdec hj i []
    ((InBQP.circuitCode c).reverse ++ t) (List.replicate p true) [])
  have h₂ := decodeComputer_stepsTo_copy iS iF p (some x, none) i []
    (false :: (List.replicate j true ++ ((InBQP.circuitCode c).reverse ++ t))) []
  have h₃ := decodeComputer_stepsTo_restore iS iF p (none, none) i []
    (List.replicate p true ++
      (false :: (List.replicate j true ++ ((InBQP.circuitCode c).reverse ++ t)))) []
  rw [List.append_nil] at h₂ h₃
  have e : (InBQP.circuitCode (c ++ [(j, p)])).reverse ++ t =
      false :: (List.replicate p true ++
        (false :: (List.replicate j true ++ ((InBQP.circuitCode c).reverse ++ t)))) := by
    simp [InBQP.circuitCode, List.reverse_replicate]
  rw [e]
  have hn : 2 * p + 3 = 1 + (p + 1) + (p + 1) := by ring
  rw [hn]
  exact (h₁.trans h₂).trans h₃

/-- From label `main` with the word `w` to read, the pointer at the qubit `p` and the
description of a circuit `c` on the work stack: at the end of the input the work stack holds the
description of `c` followed by the circuit of `w`, after at most `|w| * (2 * (p + |w|) + 3) + 1`
steps, and the pointer stack has at most `p + |w|` letters. -/
theorem decodeComputer_exists_stepsTo_main (w : List (Instr N)) :
    ∀ (s : DecodeState N) (p : ℕ) (c : List (Fin N × ℕ)),
      ∃ n p', n ≤ w.length * (2 * (p + w.length) + 3) + 1 ∧ p' ≤ p + w.length ∧
        StepsTo (decodeComputer iS iF).step n
          ⟨some DecodeLabel.main, s,
            decodeStk w [] (InBQP.circuitCode c).reverse (List.replicate p true) []⟩
          ⟨some DecodeLabel.finish, (none, none),
            decodeStk [] [] (InBQP.circuitCode (c ++ decodeFrom iS iF p w)).reverse
              (List.replicate p' true) []⟩ := by
  induction w with
  | nil =>
    intro s p c
    refine ⟨1, p, by simp, by simp, ?_⟩
    simp only [decodeFrom, List.append_nil]
    exact StepsTo.single (decodeComputer_step_nil iS iF s [] _ _ [])
  | cons x w ih =>
    intro s p c
    have emit : ∀ j : Fin N, instrIsInc (some x) = false → instrIsDec (some x) = false →
        instrIndex iS iF (some x) = j →
        decodeFrom iS iF p (x :: w) = (j, p) :: decodeFrom iS iF p w →
        ∃ n p', n ≤ (x :: w).length * (2 * (p + (x :: w).length) + 3) + 1 ∧
          p' ≤ p + (x :: w).length ∧
          StepsTo (decodeComputer iS iF).step n
            ⟨some DecodeLabel.main, s,
              decodeStk (x :: w) [] (InBQP.circuitCode c).reverse (List.replicate p true) []⟩
            ⟨some DecodeLabel.finish, (none, none),
              decodeStk [] [] (InBQP.circuitCode (c ++ decodeFrom iS iF p (x :: w))).reverse
                (List.replicate p' true) []⟩ := by
      intro j hinc hdec hj hd
      obtain ⟨n, p', hn, hp', h⟩ := ih (none, none) p (c ++ [(j, p)])
      have h₁ := decodeComputer_stepsTo_emit iS iF s x j hinc hdec hj w [] p c
      rw [List.append_nil, List.append_nil] at h₁
      refine ⟨2 * p + 3 + n, p', ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simp only [List.length_cons]
        omega
      · rw [hd]
        have e : c ++ (j, p) :: decodeFrom iS iF p w = c ++ [(j, p)] ++ decodeFrom iS iF p w := by
          simp
        rw [e]
        exact h₁.trans h
    cases x with
    | inc =>
      obtain ⟨n, p', hn, hp', h⟩ := ih (some Instr.inc, none) (p + 1) c
      refine ⟨1 + n, p', ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simp only [List.length_cons]
        omega
      · have h₁ := StepsTo.single (decodeComputer_step_inc iS iF s w []
          (InBQP.circuitCode c).reverse (List.replicate p true) [])
        simp only [decodeFrom]
        exact h₁.trans h
    | dec =>
      obtain ⟨n, p', hn, hp', h⟩ := ih (some Instr.dec, none) (p - 1) c
      have hp : p - 1 ≤ p := Nat.sub_le p 1
      refine ⟨1 + n, p', ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simp only [List.length_cons]
        omega
      · have h₁ := StepsTo.single (decodeComputer_step_dec iS iF s w []
          (InBQP.circuitCode c).reverse (List.replicate p true) [])
        rw [List.tail_replicate] at h₁
        simp only [decodeFrom]
        exact h₁.trans h
    | sw => exact emit iS rfl rfl rfl rfl
    | fr => exact emit iF rfl rfl rfl rfl
    | gate i => exact emit i rfl rfl rfl rfl

/-- On the word `w`, `decodeComputer` halts with the description of the circuit of `w` after at
most `3 * |w| ^ 2 + (N + 5) * |w| + 3` steps. -/
theorem decodeComputer_exists_stepsTo (w : List (Instr N)) :
    ∃ n, n ≤ 3 * w.length ^ 2 + (N + 5) * w.length + 3 ∧
      StepsTo (decodeComputer iS iF).step n (initList (decodeComputer iS iF) w)
        (haltList (decodeComputer iS iF) (InBQP.circuitCode (decodeFrom iS iF 0 w))) := by
  rw [decodeComputer_initList]
  obtain ⟨n, p', hn, hp', h⟩ := decodeComputer_exists_stepsTo_main iS iF w (none, none) 0 []
  have h₂ := decodeComputer_stepsTo_finish iS iF p' (none, none) []
    [] (InBQP.circuitCode ([] ++ decodeFrom iS iF 0 w)).reverse []
  have h₃ := decodeComputer_stepsTo_rev iS iF
    (InBQP.circuitCode ([] ++ decodeFrom iS iF 0 w)).reverse (none, none) []
  rw [List.reverse_reverse, List.append_nil, List.nil_append, List.length_reverse] at h₃
  rw [List.nil_append] at h h₂
  have hlen := length_circuitCode_decodeFrom_le iS iF w 0
  refine ⟨n + (p' + 1) + ((InBQP.circuitCode (decodeFrom iS iF 0 w)).length + 1), ?_,
    (h.trans h₂).trans h₃⟩
  nlinarith

/-- `decodeComputer` with its input alphabet, the instructions, and its output alphabet, the
bits. -/
def decodeAux : TM2ComputableAux (Instr N) Bool where
  tm := decodeComputer iS iF
  inputAlphabet := Equiv.refl (Instr N)
  outputAlphabet := Equiv.refl Bool

/-- A stack machine writes the description of the circuit of a word of instructions in time
polynomial in the length of the word. -/
theorem exists_decodeMachine :
    ∃ (M : Turing.TM2ComputableAux (Instr N) Bool) (p : Polynomial ℕ), ∀ w : List (Instr N),
      OutputsWithin M w (InBQP.circuitCode (decodeFrom iS iF 0 w)) (p.eval w.length) := by
  refine ⟨decodeAux iS iF,
    3 * Polynomial.X ^ 2 + Polynomial.C (N + 5) * Polynomial.X + Polynomial.C 3, fun w => ?_⟩
  obtain ⟨n, hn, h⟩ := decodeComputer_exists_stepsTo iS iF w
  have e₁ : w.map (decodeAux iS iF).inputAlphabet.invFun = w := List.map_id w
  have e₂ : (InBQP.circuitCode (decodeFrom iS iF 0 w)).map
      (decodeAux iS iF).outputAlphabet.invFun = InBQP.circuitCode (decodeFrom iS iF 0 w) :=
    List.map_id _
  unfold OutputsWithin
  rw [e₁, e₂]
  refine FinTM2.nonempty_outputsInTime_iff.2 ⟨n, ?_, h⟩
  simpa using hn

end Complexity.CircuitAcceptance
