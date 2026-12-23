import Canon.Lemmas.ComplementaryLemmas.Computability.PathSum
import Mathlib.Order.FixedPoints

/-!
# The meaning of structured code

Structured code for the machine with random bits acts on functions of the memory: it takes the value
that a memory has at the end of the code to the value that it has at the beginning. A loop is a
least fixed point. The translation into instructions is faithful: the expected value of a function
of the memory in which the translated program halts is the value that the code gives.

## Main definitions

* `ComplementaryLemmas.RandRAM.den g c`: the action of the code `c`, where `g` is the value at a halt.

## Main results

* `ComplementaryLemmas.RandRAM.pathSum_compile`: the translation is faithful.
-/

open scoped ENNReal
open Computability Computability.RandRAM

namespace ComplementaryLemmas.RandRAM

/-! ### The action of the code -/

/-- The truth value of a comparison of two operands, if both have a value. -/
def compare (r : RAM.Cmp) (α β : RAM.Operand) (m : ℕ → ℤ) : Option Bool :=
  (α.eval m).bind fun x => (β.eval m).map fun y => match r with
    | .eq => decide (x = y) | .ne => decide (x ≠ y) | .lt => decide (x < y)
    | .gt => decide (y < x) | .le => decide (x ≤ y) | .ge => decide (y ≤ x)

/-- The memory after an arithmetic instruction, if it has a result. -/
def assign (op : RAM.ArithOp) (γ : RAM.Dest) (α β : RAM.Operand) (m : ℕ → ℤ) : Option (ℕ → ℤ) :=
  (α.eval m).bind fun x => (β.eval m).bind fun y => (γ.addr m).bind fun k =>
    (op.apply x y).map fun v => Function.update m k v

/-- A value that depends on an option grows with its values at the elements. -/
theorem elim_le_elim {ι : Type} (o : Option ι) {x : ℝ≥0∞} {f f' : ι → ℝ≥0∞}
    (h : ∀ i, f i ≤ f' i) : o.elim x f ≤ o.elim x f' := by
  cases o with
  | none => exact le_rfl
  | some i => exact h i

/-- A choice between two values grows with them. -/
theorem cond_le_cond (b : Bool) {x x' y y' : ℝ≥0∞} (hx : x ≤ x') (hy : y ≤ y') :
    cond b x y ≤ cond b x' y' := by
  cases b
  · exact hy
  · exact hx

/-- One round of a loop: if the comparison holds, the value is that of the code `T` with the value
`W` at its end, and if not, it is that of `K`. -/
noncomputable def round (g : (ℕ → ℤ) → ℝ≥0∞) (r : RAM.Cmp) (α β : RAM.Operand)
    (T : ((ℕ → ℤ) → ℝ≥0∞) →o ((ℕ → ℤ) → ℝ≥0∞)) (K : (ℕ → ℤ) → ℝ≥0∞) :
    ((ℕ → ℤ) → ℝ≥0∞) →o ((ℕ → ℤ) → ℝ≥0∞) :=
  ⟨fun W m => (compare r α β m).elim (g m) fun b => cond b (T W m) (K m),
    fun _ _ h _ => elim_le_elim _ fun _ => cond_le_cond _ (T.monotone h _) le_rfl⟩

/-- The value that the code gives to a memory, where a memory `m` has the value `K m` at the end of
the code and the value `g m` at a halt. -/
noncomputable def den (g : (ℕ → ℤ) → ℝ≥0∞) : Code → ((ℕ → ℤ) → ℝ≥0∞) →o ((ℕ → ℤ) → ℝ≥0∞)
  | .arith op γ α β => ⟨fun K m => (assign op γ α β m).elim (g m) K,
      fun _ _ h _ => elim_le_elim _ h⟩
  | .rand γ => ⟨fun K m => (γ.addr m).elim (g m) fun k =>
        ∑ b : Bool, 2⁻¹ * K (Function.update m k (b.toNat : ℤ)),
      fun _ _ h _ => elim_le_elim _ fun _ => by gcongr; exact h _⟩
  | .skip => OrderHom.id
  | .seq c d => (den g c).comp (den g d)
  | .ite r α β c d => ⟨fun K m => (compare r α β m).elim (g m) fun b =>
        cond b (den g c K m) (den g d K m),
      fun _ _ h _ => elim_le_elim _ fun _ =>
        cond_le_cond _ ((den g c).monotone h _) ((den g d).monotone h _)⟩
  | .loop r α β c => ⟨fun K => (round g r α β (den g c) K).lfp,
      fun _ _ h => OrderHom.lfp.monotone fun _ _ =>
        elim_le_elim _ fun _ => cond_le_cond _ le_rfl (h _)⟩

section den

variable (g K : (ℕ → ℤ) → ℝ≥0∞) (m : ℕ → ℤ)

theorem den_arith (op : RAM.ArithOp) (γ : RAM.Dest) (α β : RAM.Operand) :
    den g (.arith op γ α β) K m = (assign op γ α β m).elim (g m) K := rfl

theorem den_rand (γ : RAM.Dest) : den g (.rand γ) K m = (γ.addr m).elim (g m) fun k =>
    ∑ b : Bool, 2⁻¹ * K (Function.update m k (b.toNat : ℤ)) := rfl

theorem den_skip : den g .skip K m = K m := rfl

theorem den_ite (r : RAM.Cmp) (α β : RAM.Operand) (c d : Code) : den g (.ite r α β c d) K m =
    (compare r α β m).elim (g m) fun b => cond b (den g c K m) (den g d K m) := rfl

/-- The first round of a loop. -/
theorem den_loop (r : RAM.Cmp) (α β : RAM.Operand) (c : Code) : den g (.loop r α β c) K m =
    (compare r α β m).elim (g m) fun b => cond b (den g c (den g (.loop r α β c) K) m) (K m) :=
  (congrFun (OrderHom.map_lfp (round g r α β (den g c) K)) m).symm

/-- The value that a loop gives lies below every value that does not grow in a round. -/
theorem den_loop_le (r : RAM.Cmp) (α β : RAM.Operand) (c : Code) (W : (ℕ → ℤ) → ℝ≥0∞)
    (h : ∀ m, ((compare r α β m).elim (g m) fun b => cond b (den g c W m) (K m)) ≤ W m) :
    den g (.loop r α β c) K m ≤ W m :=
  OrderHom.lfp_le (round g r α β (den g c) K) h m

end den

/-! ### Programs that contain a piece of code -/

/-- The program `P` contains the instructions `l` from the number `n` on. -/
def Holds (P : List Instr) (n : ℕ) (l : List Instr) : Prop := l <+: P.drop n

theorem Holds.left {P : List Instr} {n : ℕ} {l l' : List Instr} (h : Holds P n (l ++ l')) :
    Holds P n l := (List.prefix_append l l').trans h

theorem Holds.right {P : List Instr} {n : ℕ} {l l' : List Instr} (h : Holds P n (l ++ l')) :
    Holds P (n + l.length) l' := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

theorem Holds.tail {P : List Instr} {n : ℕ} {I : Instr} {l : List Instr} (h : Holds P n (I :: l)) :
    Holds P (n + 1) l := Holds.right (l := [I]) h

theorem Holds.getElem? {P : List Instr} {n : ℕ} {I : Instr} {l : List Instr}
    (h : Holds P n (I :: l)) : P[n]? = some I := by
  obtain ⟨t, ht⟩ := h
  have := congrArg (·[0]?) ht
  simpa using this.symm

theorem step_base {P : List Instr} {s : RAM.State} {i : RAM.Instr} (b : Bool)
    (h : P[s.pc]? = some (.base i)) : step P b s = RAM.step (P.map Instr.toRAM) s := by
  unfold step
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- The step at an arithmetic instruction. -/
theorem step_arith {P : List Instr} {n : ℕ} {op : RAM.ArithOp} {γ : RAM.Dest} {α β : RAM.Operand}
    (b : Bool) (m : ℕ → ℤ) (h : P[n]? = some (.base (.arith op γ α β))) :
    step P b ⟨n, m⟩ = (assign op γ α β m).map fun m' => ⟨n + 1, m'⟩ := by
  have h' : (P.map Instr.toRAM)[n]? = some (.arith op γ α β) := by rw [List.getElem?_map, h]; rfl
  rw [step_base b h, RAM.step, RAM.State.instr?, h', assign]
  dsimp only [Option.bind_some]
  rcases α.eval m with _ | x
  · rfl
  rcases β.eval m with _ | y
  · rfl
  rcases γ.addr m with _ | k
  · rfl
  rcases hv : op.apply x y with _ | v <;> simp [hv]

/-- The step at a branch instruction. -/
theorem step_branch {P : List Instr} {n : ℕ} {r : RAM.Cmp} {α β : RAM.Operand} {i : ℕ} (b : Bool)
    (m : ℕ → ℤ) (h : P[n]? = some (.base (.branch r α β i))) :
    step P b ⟨n, m⟩ = (compare r α β m).map fun t => ⟨cond t i (n + 1), m⟩ := by
  have h' : (P.map Instr.toRAM)[n]? = some (.branch r α β i) := by rw [List.getElem?_map, h]; rfl
  rw [step_base b h, RAM.step, RAM.State.instr?, h', compare]
  dsimp only [Option.bind_some]
  rcases α.eval m with _ | x
  · rfl
  rcases β.eval m with _ | y
  · rfl
  cases r <;> simp [Bool.cond_eq_ite]

/-- The step at a jump. -/
theorem step_goto {P : List Instr} {n i : ℕ} (b : Bool) (m : ℕ → ℤ)
    (h : P[n]? = some (goto i)) : step P b ⟨n, m⟩ = some ⟨i, m⟩ := by
  rw [step_branch b m h]; rfl

/-- The step at a random-bit instruction. -/
theorem step_rand {P : List Instr} {n : ℕ} {γ : RAM.Dest} (b : Bool) (m : ℕ → ℤ)
    (h : P[n]? = some (.rand γ)) : step P b ⟨n, m⟩ =
      (γ.addr m).map fun k => ⟨n + 1, Function.update m k (b.toNat : ℤ)⟩ := by
  unfold step
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- No step is taken from beyond the end of the program. -/
theorem step_of_length_le {P : List Instr} {s : RAM.State} (h : P.length ≤ s.pc) (b : Bool) :
    step P b s = none := by
  have h' : P[s.pc]? = none := List.getElem?_eq_none h
  unfold step RAM.step
  simp [List.getD_eq_getElem?_getD, h']

/-! ### The translation is faithful -/

theorem sum_half (x : ℝ≥0∞) : ∑ _b : Bool, 2⁻¹ * x = x := by
  rw [Fintype.sum_bool, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

section

variable {P : List Instr} {g : (ℕ → ℤ) → ℝ≥0∞}

theorem pathSumUpTo_le_succ (k : ℕ) (s : RAM.State) :
    pathSumUpTo P g k s ≤ pathSumUpTo P g (k + 1) s := pathSumUpTo_mono P g s k.le_succ

theorem pathSumUpTo_of_step {s : RAM.State} {o : Option RAM.State} (h : ∀ b, step P b s = o)
    (k : ℕ) : pathSumUpTo P g (k + 1) s = o.elim (g s.mem) (pathSumUpTo P g k) := by
  simp only [pathSumUpTo, h, sum_half]

theorem pathSum_of_step_eq {s : RAM.State} {o : Option RAM.State} (h : ∀ b, step P b s = o) :
    pathSum P g s = o.elim (g s.mem) (pathSum P g) := by
  rw [pathSum_eq]; simp only [h, sum_half]

/-- In a program that contains the translation of the code `c`, the part of the paths with at most
`k` steps is bounded by the value that `c` gives. -/
theorem pathSumUpTo_le_den (c : Code) {n : ℕ} (h : Holds P n (c.compile n)) (k : ℕ) (m : ℕ → ℤ) :
    pathSumUpTo P g k ⟨n, m⟩ ≤
      den g c (fun m' => pathSumUpTo P g k ⟨n + (c.compile n).length, m'⟩) m := by
  induction c generalizing n k m with
  | arith op γ α β =>
    refine (pathSumUpTo_le_succ k _).trans ?_
    rw [pathSumUpTo_of_step fun b => step_arith b m h.getElem?, den_arith]
    cases assign op γ α β m <;> exact le_rfl
  | rand γ =>
    refine (pathSumUpTo_le_succ k _).trans ?_
    rw [pathSumUpTo, den_rand]
    simp only [step_rand _ m h.getElem?]
    cases γ.addr m
    · exact (sum_half (g m)).le
    · exact le_rfl
  | skip => exact le_rfl
  | seq c d ihc ihd =>
    refine (ihc h.left k m).trans ((den g c).monotone (fun m' => ?_) m)
    refine (ihd h.right k m').trans_eq ?_
    simp only [Code.compile, List.length_append, add_assoc]
  | ite r α β c d ihc ihd =>
    have hno := h.tail.left
    have hgo := h.tail.right.getElem?
    have hyes := h.tail.right.tail
    refine (pathSumUpTo_le_succ k _).trans ?_
    rw [pathSumUpTo_of_step fun b => step_branch b m h.getElem?, den_ite]
    rcases compare r α β m with _ | _ | _
    · exact le_rfl
    · refine (ihd hno k m).trans ((den g d).monotone (fun m' => ?_) m)
      refine (pathSumUpTo_le_succ k _).trans_eq ?_
      rw [pathSumUpTo_of_step fun b => step_goto b m' hgo]
      simp only [Code.compile, List.length_append, List.length_cons, Option.elim]
      congr 2; omega
    · have e : n + 1 + (d.compile (n + 1)).length + 1 = n + (d.compile (n + 1)).length + 2 := by
        omega
      rw [e] at hyes
      refine (ihc hyes k m).trans_eq ?_
      have e' : n + (d.compile (n + 1)).length + 2 +
          (c.compile (n + (d.compile (n + 1)).length + 2)).length =
          n + ((Code.ite r α β c d).compile n).length := by
        simp only [Code.compile, List.length_append, List.length_cons]; omega
      rw [e']; rfl
  | loop r α β c ih =>
    have hend := h.tail.getElem?
    have hbody := h.tail.tail.left
    have hgo := h.tail.tail.right.getElem?
    have e : n + (c.compile (n + 2)).length + 3 = n + ((Code.loop r α β c).compile n).length := by
      simp only [Code.compile, List.length_append, List.length_cons, List.length_nil]; omega
    rw [e] at hend
    induction k generalizing m with
    | zero => exact zero_le
    | succ k ihk =>
      rw [pathSumUpTo_of_step fun b => step_branch b m h.getElem?, den_loop]
      rcases compare r α β m with _ | _ | _
      · exact le_rfl
      · refine (pathSumUpTo_le_succ k _).trans ?_
        refine (pathSumUpTo_of_step (s := ⟨n + 1, m⟩) (fun b => step_goto b m hend) k).trans_le ?_
        exact pathSumUpTo_le_succ k _
      · refine (ih hbody k m).trans ((den g c).monotone (fun m' => ?_) m)
        refine (pathSumUpTo_le_succ k _).trans ?_
        rw [pathSumUpTo_of_step fun b => step_goto b m' hgo]
        exact (ihk m').trans ((den g _).monotone (fun m'' => pathSumUpTo_le_succ k _) m')

/-- In a program that contains the translation of the code `c`, the sum over all paths is at least
the value that `c` gives. -/
theorem den_le_pathSum (c : Code) {n : ℕ} (h : Holds P n (c.compile n)) (m : ℕ → ℤ) :
    den g c (fun m' => pathSum P g ⟨n + (c.compile n).length, m'⟩) m ≤ pathSum P g ⟨n, m⟩ := by
  induction c generalizing n m with
  | arith op γ α β =>
    rw [pathSum_of_step_eq fun b => step_arith b m h.getElem?, den_arith]
    cases assign op γ α β m <;> exact le_rfl
  | rand γ =>
    rw [pathSum_eq, den_rand]
    simp only [step_rand _ m h.getElem?]
    cases γ.addr m
    · exact (sum_half (g m)).ge
    · exact le_rfl
  | skip => exact le_rfl
  | seq c d ihc ihd =>
    refine ((den g c).monotone (fun m' => ?_) m).trans (ihc h.left m)
    refine Eq.trans_le ?_ (ihd h.right m')
    simp only [Code.compile, List.length_append, add_assoc]
  | ite r α β c d ihc ihd =>
    have hno := h.tail.left
    have hgo := h.tail.right.getElem?
    have hyes := h.tail.right.tail
    have e : n + 1 + (d.compile (n + 1)).length + 1 = n + (d.compile (n + 1)).length + 2 := by omega
    have e' : n + (d.compile (n + 1)).length +
        (c.compile (n + (d.compile (n + 1)).length + 2)).length + 2 =
        n + ((Code.ite r α β c d).compile n).length := by
      simp only [Code.compile, List.length_append, List.length_cons]; omega
    have e'' : n + (d.compile (n + 1)).length + 2 +
        (c.compile (n + (d.compile (n + 1)).length + 2)).length =
        n + ((Code.ite r α β c d).compile n).length := by omega
    rw [e] at hyes
    rw [e'] at hgo
    rw [pathSum_of_step_eq fun b => step_branch b m h.getElem?, den_ite]
    rcases compare r α β m with _ | _ | _
    · exact le_rfl
    · refine ((den g d).monotone (fun m' => ?_) m).trans (ihd hno m)
      rw [pathSum_of_step_eq fun b => step_goto b m' hgo]; exact le_rfl
    · refine Eq.trans_le ?_ (ihc hyes m)
      rw [e'']; rfl
  | loop r α β c ih =>
    have hend := h.tail.getElem?
    have hbody := h.tail.tail.left
    have hgo := h.tail.tail.right.getElem?
    have e : n + (c.compile (n + 2)).length + 3 = n + ((Code.loop r α β c).compile n).length := by
      simp only [Code.compile, List.length_append, List.length_cons, List.length_nil]; omega
    rw [e] at hend
    refine den_loop_le g _ m r α β c (fun m => pathSum P g ⟨n, m⟩) fun m => ?_
    rw [pathSum_of_step_eq fun b => step_branch b m h.getElem?]
    rcases compare r α β m with _ | _ | _
    · exact le_rfl
    · simp only [cond_false, Option.map_some, Option.elim]
      rw [pathSum_of_step_eq (s := ⟨n + 1, m⟩) fun b => step_goto b m hend]
      exact le_rfl
    · refine ((den g c).monotone (fun m' => ?_) m).trans (ih hbody m)
      rw [pathSum_of_step_eq fun b => step_goto b m' hgo]; exact le_rfl

end

/-- **The translation is faithful.** -/
theorem pathSum_compile (g : (ℕ → ℤ) → ℝ≥0∞) (c : Code) (m : ℕ → ℤ) :
    pathSum (c.compile 0) g ⟨0, m⟩ = den g c g m := by
  have h : Holds (c.compile 0) 0 (c.compile 0) := List.prefix_refl _
  have hend (m' : ℕ → ℤ) (b : Bool) :
      step (c.compile 0) b ⟨0 + (c.compile 0).length, m'⟩ = none :=
    step_of_length_le (zero_add _).ge b
  have hK (k : ℕ) (m' : ℕ → ℤ) :
      pathSumUpTo (c.compile 0) g k ⟨0 + (c.compile 0).length, m'⟩ ≤ g m' := by
    refine (pathSumUpTo_le_succ k _).trans ?_
    rw [pathSumUpTo_of_step (hend m')]; exact le_rfl
  refine le_antisymm (pathSum_le_of_forall fun k => (pathSumUpTo_le_den c h k m).trans
    ((den g c).monotone (hK k) m)) (Eq.trans_le ?_ (den_le_pathSum c h m))
  have hK' : (fun m' => pathSum (c.compile 0) g ⟨0 + (c.compile 0).length, m'⟩) = g :=
    funext fun m' => pathSum_of_step_eq (hend m')
  rw [hK']

end ComplementaryLemmas.RandRAM
