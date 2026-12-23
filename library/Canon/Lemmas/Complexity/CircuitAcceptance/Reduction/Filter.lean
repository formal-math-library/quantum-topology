import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Records
import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Lemmas.TM2.Table

/-!
# A stack machine that drops the steps of a circuit that do not fit

The machine of `Complexity.CircuitAcceptance.exists_filterMachine` reads the description
`InBQP.circuitCode c` of a circuit, a separator and a width `W` in unary, and writes the records
`recCode` of the steps `(i, p)` of `c` with `p + ar i ≤ W`, in linear time.

It is the machine of a table (`Complexity.TM2.Table`) over an alphabet with the letters of both
words, between two machines that rename letters. The table machine first moves the width to a
stack of its own. For each step `1^i 0 1^p 0` of the description it then counts `i` in its
label, moves `p` to a stack, puts `ar i` further letters on top, and takes one letter off the
width for each of these `p + ar i` letters; if the width suffices, the record of the step is
written. The width is restored after each step.
-/

namespace Complexity.CircuitAcceptance

/-- The letters of the table machine: the bits `t` (one) and `f` (zero) of a description, the
separator `s`, and the letters `o x` of the records. -/
inductive FL (N : ℕ) : Type
  | t : FL N
  | f : FL N
  | s : FL N
  | o (x : Option (Fin N)) : FL N
  deriving DecidableEq, Fintype

/-- The labels of the table machine. -/
inductive FLabel (N : ℕ) : Type
  | toT : FLabel N
  | loadW : FLabel N
  | back : FLabel N
  | idx (k : Fin (N + 1)) : FLabel N
  | pos (k : Fin N) : FLabel N
  | cmpP (k : Fin N) : FLabel N
  | cmpW (k : Fin N) : FLabel N
  | emit : FLabel N
  | dropP : FLabel N
  | dropQ : FLabel N
  | restW : FLabel N
  | flushW : FLabel N
  | rev : FLabel N
  deriving Fintype

open Turing StateTransition Complexity.TM2 Polynomial

variable {N : ℕ}

/-- The letter of a bit. -/
def FL.ofBool : Bool → FL N
  | true => .t
  | false => .f

/-- The description of a step, in the letters of the table machine. -/
def filterCode (s : Fin N × ℕ) : List (FL N) :=
  List.replicate s.1 .t ++ .f :: (List.replicate s.2 .t ++ [.f])

/-- The record of a step, in the letters of the table machine. -/
def filterRec (s : Fin N × ℕ) : List (FL N) :=
  .o (some s.1) :: List.replicate s.2 (.o none)

/-- The description `filterCode s` of a step `s` has `s.1 + s.2 + 2` letters. -/
theorem length_filterCode (s : Fin N × ℕ) : (filterCode s).length = s.1 + s.2 + 2 := by
  simp [filterCode]
  omega

/-- The record `filterRec s` of a step `s` has `s.2 + 1` letters. -/
theorem length_filterRec (s : Fin N × ℕ) : (filterRec s).length = s.2 + 1 := by
  simp [filterRec]

/-- The description of a circuit in the letters of the table machine, step by step. -/
theorem map_ofBool_circuitCode (c : List (Fin N × ℕ)) :
    (InBQP.circuitCode c).map FL.ofBool = c.flatMap filterCode := by
  unfold InBQP.circuitCode
  rw [List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  simp [filterCode, FL.ofBool]

/-- The records of a circuit in the letters of the table machine, step by step. -/
theorem map_o_recCode (c : List (Fin N × ℕ)) : (recCode c).map FL.o = c.flatMap filterRec := by
  unfold recCode
  rw [List.map_flatMap]
  refine List.flatMap_congr fun s _ => ?_
  simp [filterRec]

/-- A letter in front of a word may be counted with the equal letters before it. -/
theorem replicate_append_cons_self {α : Type} (a : α) (n : ℕ) (l : List α) :
    List.replicate n a ++ a :: l = List.replicate (n + 1) a ++ l := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

/-- Eight stacks, as a record: input, output, the mirror image of the description, the width,
the part of the width in use, the letters to be paid for, the letters of `p` paid for, and the
mirror image of the output. -/
def stk8 (i o m w v p q r : List (FL N)) : Fin 8 → List (FL N)
  | 0 => i
  | 1 => o
  | 2 => m
  | 3 => w
  | 4 => v
  | 5 => p
  | 6 => q
  | 7 => r

/-- One more letter `t` counted in the label, up to `N`. -/
def idxSucc (k : Fin (N + 1)) : Fin (N + 1) :=
  if h : k.val < N then ⟨k.val + 1, by omega⟩ else k

/-- The label after the index of a gate: its position is read next, if it is a gate. -/
def idxSel (k : Fin (N + 1)) : FLabel N :=
  if h : k.val < N then .pos ⟨k.val, h⟩ else .flushW

/-- The table of the machine, for the numbers `ar i` of qubits of the gates. At `toT` the
description is moved to the stack `2`, up to the separator; at `loadW` the width is moved to the
stack `3`; at `back` the description is moved back. At `idx k` the index of a gate is read, `k`
letters being read so far, and at `pos k` its position, which is moved to the stack `5` and
covered by `ar k` letters `f`. At `cmpP k` and `cmpW k` a letter of the stack `5` and a letter
of the width are taken in turn, the letters `t` being kept on the stack `6` and the letters of
the width on the stack `4`. If the stack `5` is used up first, the record of the step is written
on the stack `7` (`emit`); otherwise the step is dropped (`dropP`, `dropQ`). At `restW` the width
is restored. At the end the width is removed (`flushW`) and the output is turned round
(`rev`). -/
def filterTable (ar : Fin N → ℕ) : Table (Fin 8) (FL N) (FLabel N) where
  stack
    | .toT => 0
    | .loadW => 0
    | .back => 2
    | .idx _ => 0
    | .pos _ => 0
    | .cmpP _ => 5
    | .cmpW _ => 3
    | .emit => 6
    | .dropP => 5
    | .dropQ => 6
    | .restW => 4
    | .flushW => 3
    | .rev => 7
  act
    | .toT, some .s => ([], some .loadW)
    | .toT, some x => ([(2, [x])], some .toT)
    | .toT, none => ([], some .loadW)
    | .loadW, some _ => ([(3, [.t])], some .loadW)
    | .loadW, none => ([], some .back)
    | .back, some x => ([(0, [x])], some .back)
    | .back, none => ([], some (.idx 0))
    | .idx k, some .t => ([], some (.idx (idxSucc k)))
    | .idx k, some .f => ([], some (idxSel k))
    | .idx _, _ => ([], some .flushW)
    | .pos k, some .t => ([(5, [.t])], some (.pos k))
    | .pos k, some .f => ([(5, List.replicate (ar k) .f)], some (.cmpP k))
    | .pos _, _ => ([], some .flushW)
    | .cmpP k, some .t => ([(6, [.t])], some (.cmpW k))
    | .cmpP k, some .f => ([], some (.cmpW k))
    | .cmpP k, none => ([(7, [.o (some k)])], some .emit)
    | .cmpP _, _ => ([], some .flushW)
    | .cmpW k, some _ => ([(4, [.t])], some (.cmpP k))
    | .cmpW _, none => ([], some .dropP)
    | .emit, some _ => ([(7, [.o none])], some .emit)
    | .emit, none => ([], some .restW)
    | .dropP, some _ => ([], some .dropP)
    | .dropP, none => ([], some .dropQ)
    | .dropQ, some _ => ([], some .dropQ)
    | .dropQ, none => ([], some .restW)
    | .restW, some _ => ([(3, [.t])], some .restW)
    | .restW, none => ([], some (.idx 0))
    | .flushW, some _ => ([], some .flushW)
    | .flushW, none => ([], some .rev)
    | .rev, some x => ([(1, [x])], some .rev)
    | .rev, none => ([], none)

section Steps

variable (ar : Fin N → ℕ) (i o m w v p q r : List (FL N))

/-- A step of `filterTable ar` at the label `.toT` when the stack `i` of `stk8` has `.t` on top: it
pops it from `i` and pushes `.t` on the stack `m`, and stays at that label. -/
theorem filterTable_next_toT_t :
    (filterTable ar).next .toT (stk8 (.t :: i) o m w v p q r) =
      (some .toT, stk8 i o (.t :: m) w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.toT` when the stack `i` of `stk8` has `.f` on top: it
pops it from `i` and pushes `.f` on the stack `m`, and stays at that label. -/
theorem filterTable_next_toT_f :
    (filterTable ar).next .toT (stk8 (.f :: i) o m w v p q r) =
      (some .toT, stk8 i o (.f :: m) w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.toT` when the stack `i` of `stk8` has `.s` on top: it
pops it from `i`, and goes to the label `.loadW`. -/
theorem filterTable_next_toT_s :
    (filterTable ar).next .toT (stk8 (.s :: i) o m w v p q r) =
      (some .loadW, stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.loadW` when the stack `i` of `stk8` has `x` on top: it
pops it from `i` and pushes `.t` on the stack `w`, and stays at that label. -/
theorem filterTable_next_loadW_cons (x : FL N) :
    (filterTable ar).next .loadW (stk8 (x :: i) o m w v p q r) =
      (some .loadW, stk8 i o m (.t :: w) v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.loadW` when the stack `i` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.back`. -/
theorem filterTable_next_loadW_nil :
    (filterTable ar).next .loadW (stk8 [] o m w v p q r) = (some .back, stk8 [] o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.back` when the stack `m` of `stk8` has `x` on top: it
pops it from `m` and pushes `x` on the stack `i`, and stays at that label. -/
theorem filterTable_next_back_cons (x : FL N) :
    (filterTable ar).next .back (stk8 i o (x :: m) w v p q r) =
      (some .back, stk8 (x :: i) o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.back` when the stack `m` of `stk8` is empty: it leaves
the stacks as they are and goes to the label `.idx 0`. -/
theorem filterTable_next_back_nil :
    (filterTable ar).next .back (stk8 i o [] w v p q r) =
      (some (.idx 0), stk8 i o [] w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.idx k` when the stack `i` of `stk8` has `.t` on top:
it pops it from `i`, and goes to the label `.idx (idxSucc k)`. -/
theorem filterTable_next_idx_t (k : Fin (N + 1)) :
    (filterTable ar).next (.idx k) (stk8 (.t :: i) o m w v p q r) =
      (some (.idx (idxSucc k)), stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.idx k` when the stack `i` of `stk8` has `.f` on top:
it pops it from `i`, and goes to the label `idxSel k`. -/
theorem filterTable_next_idx_f (k : Fin (N + 1)) :
    (filterTable ar).next (.idx k) (stk8 (.f :: i) o m w v p q r) =
      (some (idxSel k), stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.idx k` when the stack `i` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.flushW`. -/
theorem filterTable_next_idx_nil (k : Fin (N + 1)) :
    (filterTable ar).next (.idx k) (stk8 [] o m w v p q r) =
      (some .flushW, stk8 [] o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.pos k` when the stack `i` of `stk8` has `.t` on top:
it pops it from `i` and pushes `.t` on the stack `p`, and stays at that label. -/
theorem filterTable_next_pos_t (k : Fin N) :
    (filterTable ar).next (.pos k) (stk8 (.t :: i) o m w v p q r) =
      (some (.pos k), stk8 i o m w v (.t :: p) q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.pos k` when the stack `i` of `stk8` has `.f` on top:
it pops it from `i` and puts the list `List.replicate (ar k) .f` on top of the stack `p`, and goes
to the label `.cmpP k`. -/
theorem filterTable_next_pos_f (k : Fin N) :
    (filterTable ar).next (.pos k) (stk8 (.f :: i) o m w v p q r) =
      (some (.cmpP k), stk8 i o m w v (List.replicate (ar k) .f ++ p) q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.cmpP k` when the stack `p` of `stk8` has `.t` on top:
it pops it from `p` and pushes `.t` on the stack `q`, and goes to the label `.cmpW k`. -/
theorem filterTable_next_cmpP_t (k : Fin N) :
    (filterTable ar).next (.cmpP k) (stk8 i o m w v (.t :: p) q r) =
      (some (.cmpW k), stk8 i o m w v p (.t :: q) r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.cmpP k` when the stack `p` of `stk8` has `.f` on top:
it pops it from `p`, and goes to the label `.cmpW k`. -/
theorem filterTable_next_cmpP_f (k : Fin N) :
    (filterTable ar).next (.cmpP k) (stk8 i o m w v (.f :: p) q r) =
      (some (.cmpW k), stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.cmpP k` when the stack `p` of `stk8` is empty: it
pushes `.o (some k)` on the stack `r`, and goes to the label `.emit`. -/
theorem filterTable_next_cmpP_nil (k : Fin N) :
    (filterTable ar).next (.cmpP k) (stk8 i o m w v [] q r) =
      (some .emit, stk8 i o m w v [] q (.o (some k) :: r)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.cmpW k` when the stack `w` of `stk8` has `x` on top:
it pops it from `w` and pushes `.t` on the stack `v`, and goes to the label `.cmpP k`. -/
theorem filterTable_next_cmpW_cons (k : Fin N) (x : FL N) :
    (filterTable ar).next (.cmpW k) (stk8 i o m (x :: w) v p q r) =
      (some (.cmpP k), stk8 i o m w (.t :: v) p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.cmpW k` when the stack `w` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.dropP`. -/
theorem filterTable_next_cmpW_nil (k : Fin N) :
    (filterTable ar).next (.cmpW k) (stk8 i o m [] v p q r) =
      (some .dropP, stk8 i o m [] v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.emit` when the stack `q` of `stk8` has `x` on top: it
pops it from `q` and pushes `.o none` on the stack `r`, and stays at that label. -/
theorem filterTable_next_emit_cons (x : FL N) :
    (filterTable ar).next .emit (stk8 i o m w v p (x :: q) r) =
      (some .emit, stk8 i o m w v p q (.o none :: r)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.emit` when the stack `q` of `stk8` is empty: it leaves
the stacks as they are and goes to the label `.restW`. -/
theorem filterTable_next_emit_nil :
    (filterTable ar).next .emit (stk8 i o m w v p [] r) = (some .restW, stk8 i o m w v p [] r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.dropP` when the stack `p` of `stk8` has `x` on top: it
pops it from `p`, and stays at that label. -/
theorem filterTable_next_dropP_cons (x : FL N) :
    (filterTable ar).next .dropP (stk8 i o m w v (x :: p) q r) =
      (some .dropP, stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.dropP` when the stack `p` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.dropQ`. -/
theorem filterTable_next_dropP_nil :
    (filterTable ar).next .dropP (stk8 i o m w v [] q r) = (some .dropQ, stk8 i o m w v [] q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.dropQ` when the stack `q` of `stk8` has `x` on top: it
pops it from `q`, and stays at that label. -/
theorem filterTable_next_dropQ_cons (x : FL N) :
    (filterTable ar).next .dropQ (stk8 i o m w v p (x :: q) r) =
      (some .dropQ, stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.dropQ` when the stack `q` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.restW`. -/
theorem filterTable_next_dropQ_nil :
    (filterTable ar).next .dropQ (stk8 i o m w v p [] r) = (some .restW, stk8 i o m w v p [] r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.restW` when the stack `v` of `stk8` has `x` on top: it
pops it from `v` and pushes `.t` on the stack `w`, and stays at that label. -/
theorem filterTable_next_restW_cons (x : FL N) :
    (filterTable ar).next .restW (stk8 i o m w (x :: v) p q r) =
      (some .restW, stk8 i o m (.t :: w) v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.restW` when the stack `v` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.idx 0`. -/
theorem filterTable_next_restW_nil :
    (filterTable ar).next .restW (stk8 i o m w [] p q r) =
      (some (.idx 0), stk8 i o m w [] p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.flushW` when the stack `w` of `stk8` has `x` on top:
it pops it from `w`, and stays at that label. -/
theorem filterTable_next_flushW_cons (x : FL N) :
    (filterTable ar).next .flushW (stk8 i o m (x :: w) v p q r) =
      (some .flushW, stk8 i o m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.flushW` when the stack `w` of `stk8` is empty: it
leaves the stacks as they are and goes to the label `.rev`. -/
theorem filterTable_next_flushW_nil :
    (filterTable ar).next .flushW (stk8 i o m [] v p q r) = (some .rev, stk8 i o m [] v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.rev` when the stack `r` of `stk8` has `x` on top: it
pops it from `r` and pushes `x` on the stack `o`, and stays at that label. -/
theorem filterTable_next_rev_cons (x : FL N) :
    (filterTable ar).next .rev (stk8 i o m w v p q (x :: r)) =
      (some .rev, stk8 i (x :: o) m w v p q r) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `filterTable ar` at the label `.rev` when the stack `r` of `stk8` is empty: it leaves
the stacks as they are and halts. -/
theorem filterTable_next_rev_nil :
    (filterTable ar).next .rev (stk8 i o m w v p q []) = (none, stk8 i o m w v p q []) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

end Steps

section Loops

variable (ar : Fin N → ℕ)

/-- The description is moved to the mirror stack, up to the separator. -/
theorem filterTable_runs_toT (l : List Bool) (i o m w v p q r : List (FL N)) :
    (filterTable ar).Runs (l.length + 1) (some .toT)
      (stk8 (l.map FL.ofBool ++ .s :: i) o m w v p q r) (some .loadW)
      (stk8 i o ((l.map FL.ofBool).reverse ++ m) w v p q r) := by
  induction l generalizing m with
  | nil => exact Table.Runs.single (filterTable_next_toT_s ar i o m w v p q r)
  | cons b l ih =>
    have h := ih (FL.ofBool b :: m)
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    cases b
    · exact Table.Runs.head (filterTable_next_toT_f ar _ o m w v p q r) h
    · exact Table.Runs.head (filterTable_next_toT_t ar _ o m w v p q r) h

/-- The width is moved to its stack. -/
theorem filterTable_runs_loadW (n : ℕ) (o m w v p q r : List (FL N)) :
    (filterTable ar).Runs (n + 1) (some .loadW) (stk8 (List.replicate n .t) o m w v p q r)
      (some .back) (stk8 [] o m (List.replicate n .t ++ w) v p q r) := by
  induction n generalizing w with
  | zero => exact Table.Runs.single (filterTable_next_loadW_nil ar o m w v p q r)
  | succ n ih =>
    have h := ih (.t :: w)
    rw [replicate_append_cons_self] at h
    exact Table.Runs.head (filterTable_next_loadW_cons ar _ o m w v p q r .t) h

/-- The description is moved back. -/
theorem filterTable_runs_back (u : List (FL N)) (i o w v p q r : List (FL N)) :
    (filterTable ar).Runs (u.length + 1) (some .back) (stk8 i o u w v p q r) (some (.idx 0))
      (stk8 (u.reverse ++ i) o [] w v p q r) := by
  induction u generalizing i with
  | nil => exact Table.Runs.single (filterTable_next_back_nil ar i o w v p q r)
  | cons x u ih =>
    have h := ih (x :: i)
    rw [List.reverse_cons, List.append_assoc]
    exact Table.Runs.head (filterTable_next_back_cons ar i o u w v p q r x) h

/-- The index of a gate is counted in the label. -/
theorem filterTable_runs_idx (j k n : ℕ) (hn : k + j = n) (h : n ≤ N)
    (i o m w v p q r : List (FL N)) :
    (filterTable ar).Runs j (some (.idx ⟨k, by omega⟩))
      (stk8 (List.replicate j .t ++ i) o m w v p q r) (some (.idx ⟨n, by omega⟩))
      (stk8 i o m w v p q r) := by
  induction j generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    exact Table.Runs.refl _ _
  | succ j ih =>
    have h' := ih (k + 1) (by omega)
    have e : idxSucc (⟨k, by omega⟩ : Fin (N + 1)) = ⟨k + 1, by omega⟩ := by
      unfold idxSucc
      exact dif_pos (by change k < N; omega)
    have hstep := filterTable_next_idx_t ar (List.replicate j .t ++ i) o m w v p q r
      ⟨k, by omega⟩
    rw [e] at hstep
    exact Table.Runs.head hstep h'

/-- The position of a gate is moved to its stack and covered by the letters for the qubits of
the gate. -/
theorem filterTable_runs_pos (k : Fin N) (n : ℕ) (i o m w v p q r : List (FL N)) :
    (filterTable ar).Runs (n + 1) (some (.pos k))
      (stk8 (List.replicate n .t ++ .f :: i) o m w v p q r) (some (.cmpP k))
      (stk8 i o m w v (List.replicate (ar k) .f ++ (List.replicate n .t ++ p)) q r) := by
  induction n generalizing p with
  | zero => exact Table.Runs.single (filterTable_next_pos_f ar i o m w v p q r k)
  | succ n ih =>
    have h := ih (.t :: p)
    rw [replicate_append_cons_self] at h
    exact Table.Runs.head (filterTable_next_pos_t ar _ o m w v p q r k) h

/-- A letter of the width is taken for each letter of a word of bits; the letters `t` of the
word are kept. -/
theorem filterTable_runs_lock (k : Fin N) (l : List Bool) (i o m w v p q r : List (FL N)) :
    (filterTable ar).Runs (2 * l.length) (some (.cmpP k))
      (stk8 i o m (List.replicate l.length .t ++ w) v (l.map FL.ofBool ++ p) q r)
      (some (.cmpP k))
      (stk8 i o m w (List.replicate l.length .t ++ v) p
        (List.replicate (l.count true) .t ++ q) r) := by
  induction l generalizing v q with
  | nil => exact Table.Runs.refl _ _
  | cons b l ih =>
    have e : 2 * (b :: l).length = 2 * l.length + 1 + 1 := by
      rw [List.length_cons]
      omega
    rw [e]
    cases b
    · have h := ih (.t :: v) q
      rw [replicate_append_cons_self] at h
      have e' : (false :: l).count true = l.count true := by simp
      rw [e']
      exact Table.Runs.head
        (filterTable_next_cmpP_f ar i o m _ v (l.map FL.ofBool ++ p) q r k)
        (Table.Runs.head
          (filterTable_next_cmpW_cons ar i o m _ v (l.map FL.ofBool ++ p) q r k .t) h)
    · have h := ih (.t :: v) (.t :: q)
      rw [replicate_append_cons_self, replicate_append_cons_self] at h
      have e' : (true :: l).count true = l.count true + 1 := by simp
      rw [e']
      exact Table.Runs.head
        (filterTable_next_cmpP_t ar i o m _ v (l.map FL.ofBool ++ p) q r k)
        (Table.Runs.head
          (filterTable_next_cmpW_cons ar i o m _ v (l.map FL.ofBool ++ p) (.t :: q) r k .t) h)

/-- A letter `o none` is written for each letter kept. -/
theorem filterTable_runs_emit (n : ℕ) (i o m w v p r : List (FL N)) :
    (filterTable ar).Runs (n + 1) (some .emit) (stk8 i o m w v p (List.replicate n .t) r)
      (some .restW) (stk8 i o m w v p [] (List.replicate n (.o none) ++ r)) := by
  induction n generalizing r with
  | zero => exact Table.Runs.single (filterTable_next_emit_nil ar i o m w v p r)
  | succ n ih =>
    have h := ih (.o none :: r)
    rw [replicate_append_cons_self] at h
    exact Table.Runs.head (filterTable_next_emit_cons ar i o m w v p _ r .t) h

/-- The width is restored. -/
theorem filterTable_runs_restW (n : ℕ) (i o m w p q r : List (FL N)) :
    (filterTable ar).Runs (n + 1) (some .restW) (stk8 i o m w (List.replicate n .t) p q r)
      (some (.idx 0)) (stk8 i o m (List.replicate n .t ++ w) [] p q r) := by
  induction n generalizing w with
  | zero => exact Table.Runs.single (filterTable_next_restW_nil ar i o m w p q r)
  | succ n ih =>
    have h := ih (.t :: w)
    rw [replicate_append_cons_self] at h
    exact Table.Runs.head (filterTable_next_restW_cons ar i o m w _ p q r .t) h

/-- The letters not paid for are removed. -/
theorem filterTable_runs_dropP (u : List (FL N)) (i o m w v q r : List (FL N)) :
    (filterTable ar).Runs (u.length + 1) (some .dropP) (stk8 i o m w v u q r) (some .dropQ)
      (stk8 i o m w v [] q r) := by
  induction u with
  | nil => exact Table.Runs.single (filterTable_next_dropP_nil ar i o m w v q r)
  | cons x u ih => exact Table.Runs.head (filterTable_next_dropP_cons ar i o m w v u q r x) ih

/-- The letters kept are removed. -/
theorem filterTable_runs_dropQ (u : List (FL N)) (i o m w v p r : List (FL N)) :
    (filterTable ar).Runs (u.length + 1) (some .dropQ) (stk8 i o m w v p u r) (some .restW)
      (stk8 i o m w v p [] r) := by
  induction u with
  | nil => exact Table.Runs.single (filterTable_next_dropQ_nil ar i o m w v p r)
  | cons x u ih => exact Table.Runs.head (filterTable_next_dropQ_cons ar i o m w v p u r x) ih

/-- The width is removed. -/
theorem filterTable_runs_flushW (u : List (FL N)) (i o m v p q r : List (FL N)) :
    (filterTable ar).Runs (u.length + 1) (some .flushW) (stk8 i o m u v p q r) (some .rev)
      (stk8 i o m [] v p q r) := by
  induction u with
  | nil => exact Table.Runs.single (filterTable_next_flushW_nil ar i o m v p q r)
  | cons x u ih => exact Table.Runs.head (filterTable_next_flushW_cons ar i o m u v p q r x) ih

/-- The output is turned round. -/
theorem filterTable_runs_rev (u : List (FL N)) (i o m w v p q : List (FL N)) :
    (filterTable ar).Runs (u.length + 1) (some .rev) (stk8 i o m w v p q u) none
      (stk8 i (u.reverse ++ o) m w v p q []) := by
  induction u generalizing o with
  | nil => exact Table.Runs.single (filterTable_next_rev_nil ar i o m w v p q)
  | cons x u ih =>
    have h := ih (x :: o)
    rw [List.reverse_cons, List.append_assoc]
    exact Table.Runs.head (filterTable_next_rev_cons ar i o m w v p q u x) h

end Loops

/-! ### One step of the circuit -/

section Records

variable (ar : Fin N → ℕ)

/-- The description of a step in front of a word. -/
theorem filterCode_append (s : Fin N × ℕ) (i : List (FL N)) :
    filterCode s ++ i =
      List.replicate s.1 .t ++ .f :: (List.replicate s.2 .t ++ .f :: i) := by
  simp [filterCode]

/-- The mirror image of the record of a step in front of a word. -/
theorem reverse_filterRec_append (s : Fin N × ℕ) (r : List (FL N)) :
    (filterRec s).reverse ++ r = List.replicate s.2 (.o none) ++ .o (some s.1) :: r := by
  simp [filterRec]

/-- The bits for which a step pays with the width: a bit `false` for each qubit of its gate, and
a bit `true` for each qubit before its position. -/
def demand (s : Fin N × ℕ) : List Bool :=
  List.replicate (ar s.1) false ++ List.replicate s.2 true

/-- In the letters of the table machine, the list `demand ar s` is `ar s.1` letters `.f` followed by
`s.2` letters `.t`. -/
theorem map_ofBool_demand (s : Fin N × ℕ) :
    (demand ar s).map (FL.ofBool : Bool → FL N) =
      List.replicate (ar s.1) .f ++ List.replicate s.2 .t := by
  simp [demand, FL.ofBool]

/-- The list `demand ar s` has `s.2 + ar s.1` bits. -/
theorem length_demand (s : Fin N × ℕ) : (demand ar s).length = s.2 + ar s.1 := by
  simp [demand]
  omega

/-- The list `demand ar s` has exactly `s.2` bits `true`. -/
theorem count_true_demand (s : Fin N × ℕ) : (demand ar s).count true = s.2 := by
  simp [demand, List.count_replicate]

/-- The description of a step is read: its index is in the label, and the letters for which it
pays are on their stack. -/
theorem filterTable_runs_read (s : Fin N × ℕ) (i o w r : List (FL N)) :
    (filterTable ar).Runs (s.1 + s.2 + 2) (some (.idx 0))
      (stk8 (filterCode s ++ i) o [] w [] [] [] r) (some (.cmpP s.1))
      (stk8 i o [] w [] ((demand ar s).map FL.ofBool) [] r) := by
  rw [filterCode_append, map_ofBool_demand]
  have h₁ := filterTable_runs_idx ar s.1 0 s.1 (by omega) (by omega)
    (.f :: (List.replicate s.2 .t ++ .f :: i)) o [] w [] [] [] r
  have e : idxSel (⟨s.1, by omega⟩ : Fin (N + 1)) = .pos s.1 := by
    unfold idxSel
    exact dif_pos s.1.isLt
  have h₂ := filterTable_next_idx_f ar (List.replicate s.2 .t ++ .f :: i) o [] w [] [] [] r
    ⟨s.1, by omega⟩
  rw [e] at h₂
  have h₃ := filterTable_runs_pos ar s.1 s.2 i o [] w [] [] [] r
  rw [List.append_nil] at h₃
  have h := (h₁.trans (Table.Runs.single h₂)).trans h₃
  have e' : (s.1 : ℕ) + 1 + (s.2 + 1) = s.1 + s.2 + 2 := by omega
  rw [e'] at h
  exact h

/-- The width suffices for a word of bits: the record is written, with a letter `o none` for
each bit `true` of the word. -/
theorem filterTable_runs_fit (k : Fin N) (l : List Bool) (W : ℕ) (h : l.length ≤ W)
    (i o r : List (FL N)) :
    (filterTable ar).Runs (3 * l.length + l.count true + 3) (some (.cmpP k))
      (stk8 i o [] (List.replicate W .t) [] (l.map FL.ofBool) [] r) (some (.idx 0))
      (stk8 i o [] (List.replicate W .t) [] [] []
        (List.replicate (l.count true) (.o none) ++ .o (some k) :: r)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.replicate_add]
  have h₁ := filterTable_runs_lock ar k l i o [] (List.replicate e .t) [] [] [] r
  simp only [List.append_nil] at h₁
  have h₂ := filterTable_next_cmpP_nil ar i o [] (List.replicate e .t)
    (List.replicate l.length .t) (List.replicate (l.count true) .t) r k
  have h₃ := filterTable_runs_emit ar (l.count true) i o [] (List.replicate e .t)
    (List.replicate l.length .t) [] (.o (some k) :: r)
  have h₄ := filterTable_runs_restW ar l.length i o [] (List.replicate e .t) [] []
    (List.replicate (l.count true) (.o none) ++ .o (some k) :: r)
  have h' := ((h₁.trans (Table.Runs.single h₂)).trans h₃).trans h₄
  have e' : 2 * l.length + 1 + (l.count true + 1) + (l.length + 1) =
      3 * l.length + l.count true + 3 := by omega
  rw [e'] at h'
  exact h'

/-- A letter is taken for a bit, whether it is kept or not. -/
theorem filterTable_runs_bit (k : Fin N) (b : Bool) (i o m w v p q r : List (FL N)) :
    ∃ q' : List (FL N), q'.length ≤ q.length + 1 ∧
      (filterTable ar).Runs 1 (some (.cmpP k)) (stk8 i o m w v (FL.ofBool b :: p) q r)
        (some (.cmpW k)) (stk8 i o m w v p q' r) := by
  cases b
  · exact ⟨q, Nat.le_succ _, Table.Runs.single (filterTable_next_cmpP_f ar i o m w v p q r k)⟩
  · exact ⟨.t :: q, le_rfl, Table.Runs.single (filterTable_next_cmpP_t ar i o m w v p q r k)⟩

/-- The width does not suffice for a word of bits: nothing is written. -/
theorem filterTable_runs_unfit (k : Fin N) (l : List Bool) (W : ℕ) (h : W < l.length)
    (i o r : List (FL N)) :
    ∃ n ≤ 3 * W + l.length + 5,
      (filterTable ar).Runs n (some (.cmpP k))
        (stk8 i o [] (List.replicate W .t) [] (l.map FL.ofBool) [] r) (some (.idx 0))
        (stk8 i o [] (List.replicate W .t) [] [] [] r) := by
  obtain ⟨l₁, b, l₂, rfl, rfl⟩ : ∃ l₁ b l₂, l = l₁ ++ b :: l₂ ∧ l₁.length = W :=
    ⟨l.take W, l[W], l.drop (W + 1), by rw [← List.drop_eq_getElem_cons h, List.take_append_drop],
      List.length_take_of_le h.le⟩
  rw [List.map_append, List.map_cons]
  have h₁ := filterTable_runs_lock ar k l₁ i o [] [] [] (FL.ofBool b :: l₂.map FL.ofBool) [] r
  simp only [List.append_nil] at h₁
  obtain ⟨q', hq', h₂⟩ := filterTable_runs_bit ar k b i o [] [] (List.replicate l₁.length .t)
    (l₂.map FL.ofBool) (List.replicate (l₁.count true) .t) r
  have h₃ := filterTable_next_cmpW_nil ar i o [] (List.replicate l₁.length .t)
    (l₂.map FL.ofBool) q' r k
  have h₄ := filterTable_runs_dropP ar (l₂.map FL.ofBool) i o [] []
    (List.replicate l₁.length .t) q' r
  have h₅ := filterTable_runs_dropQ ar q' i o [] [] (List.replicate l₁.length .t) [] r
  have h₆ := filterTable_runs_restW ar l₁.length i o [] [] [] [] r
  rw [List.append_nil] at h₆
  refine ⟨_, ?_, ((((h₁.trans h₂).trans (Table.Runs.single h₃)).trans h₄).trans h₅).trans h₆⟩
  have h₇ : l₁.count true ≤ l₁.length := List.count_le_length
  rw [List.length_replicate] at hq'
  rw [List.length_map, List.length_append, List.length_cons]
  omega

/-- A step of the circuit: its record is written if it fits in the width. -/
theorem filterTable_runs_record (s : Fin N × ℕ) (W : ℕ) (i o r : List (FL N)) :
    ∃ n ≤ s.1 + 5 * s.2 + 4 * ar s.1 + 6,
      (filterTable ar).Runs n (some (.idx 0))
        (stk8 (filterCode s ++ i) o [] (List.replicate W .t) [] [] [] r) (some (.idx 0))
        (stk8 i o [] (List.replicate W .t) [] [] []
          ((if s.2 + ar s.1 ≤ W then (filterRec s).reverse else []) ++ r)) := by
  have h₁ := filterTable_runs_read ar s i o (List.replicate W .t) r
  by_cases h : s.2 + ar s.1 ≤ W
  · have h₂ := filterTable_runs_fit ar s.1 (demand ar s) W (by rw [length_demand]; exact h) i o r
    rw [if_pos h, reverse_filterRec_append]
    rw [count_true_demand, length_demand] at h₂
    exact ⟨_, by omega, h₁.trans h₂⟩
  · obtain ⟨n, hn, h₂⟩ := filterTable_runs_unfit ar s.1 (demand ar s) W
      (by rw [length_demand]; omega) i o r
    rw [if_neg h, List.nil_append]
    rw [length_demand] at hn
    exact ⟨_, by omega, h₁.trans h₂⟩

/-- The records of the steps that fit have no more letters than the description of the
circuit. -/
theorem length_flatMap_filterRec_le (F : Fin N × ℕ → Bool) (c : List (Fin N × ℕ)) :
    ((c.filter F).flatMap filterRec).length ≤ (c.flatMap filterCode).length := by
  induction c with
  | nil => exact le_rfl
  | cons s c ih =>
    rw [List.flatMap_cons, List.length_append, length_filterCode]
    by_cases h : F s
    · rw [List.filter_cons_of_pos h, List.flatMap_cons, List.length_append, length_filterRec]
      omega
    · rw [List.filter_cons_of_neg h]
      omega

/-- All the steps of the circuit: the records of those that fit are written, the last one on
top. -/
theorem filterTable_runs_records (B : ℕ) (hB : ∀ k, ar k ≤ B) (W : ℕ) (c : List (Fin N × ℕ))
    (i o r : List (FL N)) :
    ∃ n ≤ (5 + 4 * B) * (c.flatMap filterCode).length,
      (filterTable ar).Runs n (some (.idx 0))
        (stk8 (c.flatMap filterCode ++ i) o [] (List.replicate W .t) [] [] [] r) (some (.idx 0))
        (stk8 i o [] (List.replicate W .t) [] [] []
          (((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse ++ r)) := by
  induction c generalizing r with
  | nil => exact ⟨0, Nat.zero_le _, Table.Runs.refl _ _⟩
  | cons s c ih =>
    obtain ⟨n₁, hn₁, h₁⟩ := filterTable_runs_record ar s W (c.flatMap filterCode ++ i) o r
    obtain ⟨n₂, hn₂, h₂⟩ := ih ((if s.2 + ar s.1 ≤ W then (filterRec s).reverse else []) ++ r)
    refine ⟨n₁ + n₂, ?_, ?_⟩
    · rw [List.flatMap_cons, List.length_append, length_filterCode, Nat.mul_add]
      have h₃ := hB s.1
      have h₄ : (5 + 4 * B) * (s.1 + s.2 + 2) =
          5 * (s.1 + s.2 + 2) + 4 * B * (s.1 + s.2 + 2) := by ring
      have h₅ : 4 * B ≤ 4 * B * (s.1 + s.2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have e : (((s :: c).filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse ++ r =
          ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse ++
            ((if s.2 + ar s.1 ≤ W then (filterRec s).reverse else []) ++ r) := by
        by_cases h : s.2 + ar s.1 ≤ W
        · rw [List.filter_cons_of_pos (by simpa using h), if_pos h, List.flatMap_cons,
            List.reverse_append, List.append_assoc]
        · rw [List.filter_cons_of_neg (by simpa using h), if_neg h, List.nil_append]
      rw [List.flatMap_cons, List.append_assoc, e]
      exact h₁.trans h₂

/-- The run of the table machine on the description of a circuit, a separator and a width. -/
theorem filterTable_runs (B : ℕ) (hB : ∀ k, ar k ≤ B) (c : List (Fin N × ℕ)) (W : ℕ) :
    ∃ n ≤ (8 + 4 * B) * ((InBQP.circuitCode c).length + W + 1) + 6,
      (filterTable ar).Runs n (some .toT)
        (stk8 ((InBQP.circuitCode c).map FL.ofBool ++ .s :: List.replicate W .t)
          [] [] [] [] [] [] [])
        none
        (stk8 [] ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec) [] [] [] [] [] []) := by
  have h₁ := filterTable_runs_toT ar (InBQP.circuitCode c) (List.replicate W .t)
    [] [] [] [] [] [] []
  have h₂ := filterTable_runs_loadW ar W [] ((InBQP.circuitCode c).map FL.ofBool).reverse
    [] [] [] [] []
  have h₃ := filterTable_runs_back ar ((InBQP.circuitCode c).map FL.ofBool).reverse [] []
    (List.replicate W .t) [] [] [] []
  obtain ⟨n, hn, h₄⟩ := filterTable_runs_records ar B hB W c [] [] []
  have h₅ := filterTable_next_idx_nil ar [] [] (List.replicate W .t) [] [] []
    ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse 0
  have h₆ := filterTable_runs_flushW ar (List.replicate W .t) [] [] [] [] [] []
    ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse
  have h₇ := filterTable_runs_rev ar
    ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).reverse [] [] [] [] [] [] []
  simp only [List.append_nil, List.reverse_reverse] at h₁ h₂ h₃ h₄ h₇
  rw [← map_ofBool_circuitCode] at h₄ hn
  refine ⟨_, ?_, (((((h₁.trans h₂).trans h₃).trans h₄).trans (Table.Runs.single h₅)).trans
    h₆).trans h₇⟩
  have h₈ := length_flatMap_filterRec_le (fun s => decide (s.2 + ar s.1 ≤ W)) c
  rw [← map_ofBool_circuitCode] at h₈
  rw [List.length_map] at hn h₈
  rw [List.length_reverse, List.length_map, List.length_replicate, List.length_reverse]
  have h₉ : (8 + 4 * B) * ((InBQP.circuitCode c).length + W + 1) =
      (5 + 4 * B) * (InBQP.circuitCode c).length + (5 + 4 * B) * (W + 1) +
        3 * ((InBQP.circuitCode c).length + W + 1) := by ring
  omega

end Records

/-! ### The machine -/

/-- The letter of the table machine for a letter of the input: a bit of the description, or the
separator. -/
def FL.ofInput : Option Bool → FL N
  | some b => FL.ofBool b
  | none => .s

/-- The letter of the records in a letter of the table machine. -/
def FL.toOutput : FL N → Option (Fin N)
  | .o x => x
  | _ => none

/-- The stacks of the table machine at its start. -/
theorem stk8_input (w : List (FL N)) :
    (fun k : Fin 8 => if k = 0 then w else []) = stk8 w [] [] [] [] [] [] [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The stacks of the table machine at its end. -/
theorem stk8_output (w : List (FL N)) :
    (fun k : Fin 8 => if k = 1 then w else []) = stk8 [] w [] [] [] [] [] [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The input of the machine in the letters of the table machine. -/
theorem map_ofInput (l : List Bool) (W : ℕ) :
    (l.map some ++ none :: List.replicate W (some true)).map (FL.ofInput : Option Bool → FL N) =
      l.map FL.ofBool ++ .s :: List.replicate W .t := by
  rw [List.map_append, List.map_map, List.map_cons, List.map_replicate]
  rfl

/-- The records, read off the letters of the table machine. -/
theorem map_toOutput_flatMap_filterRec (c : List (Fin N × ℕ)) :
    (c.flatMap filterRec).map FL.toOutput = recCode c := by
  rw [← map_o_recCode, List.map_map]
  exact List.map_id _

/-- **The filter.** For gates with `ar i` qubits there is a machine that, on the description of
a circuit, a separator and `W` letters, writes the records of the steps `(i, p)` of the circuit
with `p + ar i ≤ W`, in time polynomial in the length of its input. -/
theorem exists_filterMachine {N : ℕ} (ar : Fin N → ℕ) :
    ∃ (M : Turing.TM2ComputableAux (Option Bool) (Option (Fin N))) (p : Polynomial ℕ),
      ∀ (c : List (Fin N × ℕ)) (W : ℕ),
        OutputsWithin M ((InBQP.circuitCode c).map some ++ none :: List.replicate W (some true))
          (recCode (c.filter fun s => s.2 + ar s.1 ≤ W))
          (p.eval ((InBQP.circuitCode c).length + W + 1)) := by
  obtain ⟨M₁, p₁, h₁⟩ := polyFun_iff.1 (polyFun_map (FL.ofInput : Option Bool → FL N))
  obtain ⟨M₃, p₃, h₃⟩ := polyFun_iff.1 (polyFun_map (FL.toOutput : FL N → Option (Fin N)))
  refine ⟨(M₁.seq ((filterTable ar).aux 0 1 .toT)).seq M₃,
    p₁ + 2 * X + 2 + (C (8 + 4 * ∑ k, ar k) * X + 6) + 2 * X + 2 + p₃, fun c W => ?_⟩
  obtain ⟨n, hn, hrun⟩ := filterTable_runs ar (∑ k, ar k)
    (fun k => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) c W
  have h₂ : OutputsWithin ((filterTable ar).aux 0 1 .toT)
      (((InBQP.circuitCode c).map some ++ none :: List.replicate W (some true)).map FL.ofInput)
      ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec)
      ((8 + 4 * ∑ k, ar k) * ((InBQP.circuitCode c).length + W + 1) + 6) := by
    rw [map_ofInput]
    refine Table.aux_outputsInTime (filterTable ar) 0 1 .toT hn ?_
    rw [stk8_input, stk8_output]
    exact hrun
  have h := TM2ComputableAux.seq_outputsInTime _ _
    (TM2ComputableAux.seq_outputsInTime _ _ (h₁ _) h₂) (h₃ _)
  rw [map_toOutput_flatMap_filterRec] at h
  refine OutputsWithin.of_le h ?_
  have h₄ := length_flatMap_filterRec_le (fun s => decide (s.2 + ar s.1 ≤ W)) c
  rw [← map_ofBool_circuitCode, List.length_map] at h₄
  have h₅ : p₃.eval ((c.filter fun s => s.2 + ar s.1 ≤ W).flatMap filterRec).length ≤
      p₃.eval ((InBQP.circuitCode c).length + W + 1) := p₃.eval_mono_nat (by omega)
  have h₆ : ((InBQP.circuitCode c).map some ++ none :: List.replicate W (some true)).length =
      (InBQP.circuitCode c).length + W + 1 := by
    rw [List.length_append, List.length_map, List.length_cons, List.length_replicate]
    omega
  rw [List.length_map, h₆]
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_ofNat]
  omega

end Complexity.CircuitAcceptance
