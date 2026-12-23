import Canon.Lemmas.Complexity.UniversalBQP.RowProgram
import Canon.Lemmas.Complexity.Window.OfTM2
import Canon.Lemmas.Complexity.Window.VerifierPolyTime

/-!
# Reversible programs for the functions in FP

A function on words of bits that is computed in polynomial time and whose values on words of length
`n` have length `m n` is computed by reversible programs of controlled negations, one for each
`n`, written in polynomial time: started with the word on the first `n` wires and `false` on all
others, the program leaves the value of the function on the first `m n` wires.

The program moves the word away from the first wires, runs a window machine that simulates the
machine of the function (`Complexity.exists_windowMachine`), and copies the letters of the output
stack to the first wires.

## Main results

* `Complexity.WindowMachine.runOps_functionOps`: the program of a function.
* `Complexity.exists_functionOps`: its existence for every function in FP.
-/

namespace Complexity

open Quantum.Wire

namespace WindowMachine

variable (W : WindowMachine)

/-- The program of a function: the word on the first `n` wires is moved to the wires from `n + m`
on, the machine runs for `T` steps from the control state `q₀` with the word on the stack `i₀`,
and for each `j < m` the wire `j` is negated when the letter `j` of the stack `i₁` is `b`. -/
def functionOps (q₀ i₀ i₁ a₀ a₁ b n m T : ℕ) : List (List ℕ) :=
  moveOps (n + m) n ++
    (W.inputOps (n + m + n) (W.verifierHeight m n T) q₀ i₀ [] a₀ a₁ (n + m) n ++
      (W.tableauOps (n + m + n) (W.verifierHeight m n T) T ++
        rowOps (fun j => j)
          (fun j => [[W.cellWire (n + m + n) (W.verifierHeight m n T) T i₁ j b]]) m))

/-- The number of wires of the program of a function. -/
def functionWires (n m T : ℕ) : ℕ :=
  n + m + n + W.tableauSize (W.verifierHeight m n T) T

/-- The word that the input row reads from wires on which a word is written: the letter `a₁` for
each `true` and the letter `a₀` for each `false`. -/
theorem inputWord_nil_loadWord (d a₀ a₁ : ℕ) (x : List Bool) :
    inputWord [] a₀ a₁ d x.length (loadWord d x) = x.map fun c => if c then a₁ else a₀ := by
  refine List.ext_getElem (by simp [inputWord]) fun i h₁ h₂ => ?_
  have hi : i < x.length := by simpa using h₂
  simp [inputWord, loadWord_add, hi]

variable {W}

/-- **The program of a function.** For a valid machine, a control state `q₀`, stacks `i₀` and `i₁`
and letters of the machine, the program, started with a word on the first wires, leaves on each wire
`j < m` whether, after `T` steps from the control state `q₀` with the word on the stack `i₀`, the
letter `j` of the stack `i₁` is `b`. -/
theorem runOps_functionOps (hW : W.IsValid) {q₀ i₀ i₁ a₀ a₁ b : ℕ} (hq₀ : q₀ < W.numStates)
    (hi₀ : i₀ < W.numStacks) (hi₁ : i₁ < W.numStacks) (ha₀ : a₀ < W.numSymbols)
    (ha₁ : a₁ < W.numSymbols) (hne : a₀ ≠ a₁) (hb : b < W.numSymbols) (T : ℕ) (x : List Bool)
    {m j : ℕ} (hj : j < m) :
    runOps (W.functionOps q₀ i₀ i₁ a₀ a₁ b x.length m T) (loadWord 0 x) j =
      decide (((W.step^[T] (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
        (x.map fun c => if c then a₁ else a₀))).2.getD i₁ [])[j]? = some b) := by
  unfold functionOps
  generalize hn : x.length = n
  generalize hH : W.verifierHeight m n T = H
  have hHm : m + n + (T + 1) * W.window < H := by
    rw [← hH, verifierHeight]
    omega
  have hle : W.layerSize H ≤ W.tableauSize H T := Nat.le_add_left _ _
  have hzero (i : ℕ) : loadWord (n + m) x (n + m + n + i) = false := by
    rw [Nat.add_assoc (n + m), loadWord_add, List.getD_eq_default _ _ (by omega)]
  obtain ⟨hq, hcell, hrest⟩ := W.runOps_inputOps (n + m + n) H (q₀ := q₀) hi₀ [] hne
    (cert := n + m) (e := n) le_rfl (loadWord (n + m) x) fun i _ => hzero i
  have hword := inputWord_nil_loadWord (n + m) a₀ a₁ x
  rw [hn] at hword
  rw [hword] at hcell
  -- the start configuration
  have hc : W.IsCfg (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
      (x.map fun c => if c then a₁ else a₀)) := by
    refine ⟨hq₀, by simp, fun S hS γ hγ => ?_⟩
    rcases List.mem_or_eq_of_mem_set hS with hS | rfl
    · rw [List.eq_of_mem_replicate hS] at hγ
      exact absurd hγ List.not_mem_nil
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hγ
      split_ifs
      · exact ha₁
      · exact ha₀
  have hheight : ∀ S ∈ (q₀, (List.replicate W.numStacks ([] : List ℕ)).set i₀
      (x.map fun c => if c then a₁ else a₀)).2, S.length + (T + 1) * W.window < H := by
    intro S hS
    rcases List.mem_or_eq_of_mem_set hS with hS | rfl
    · rw [List.eq_of_mem_replicate hS, List.length_nil]
      omega
    · rw [List.length_map, hn]
      omega
  obtain ⟨-, h₂, h₃⟩ := runOps_tableauOps hW (n + m + n) H T hc hheight
    (runOps (W.inputOps (n + m + n) H q₀ i₀ [] a₀ a₁ (n + m) n) (loadWord (n + m) x)) hq hcell
    fun i hi _ => by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hi)
      rw [hrest _ (Or.inr hi), hzero]
  have hmove : runOps (moveOps (n + m) n) (loadWord 0 x) = loadWord (n + m) x := by
    rw [← hn]
    exact runOps_moveOps x (Nat.le_add_right _ _)
  rw [runOps_append, runOps_append, runOps_append, hmove,
    (runOps_rowOps (dst := fun j => j) (fun i _ j _ h => h) (by simp [cellWire]; omega) _).1 j hj,
    h₃ j (Or.inl (by omega)), hrest j (Or.inl (by omega)), loadWord_of_lt x (by omega),
    Bool.false_xor, termsVal_cons, termsVal_nil, Bool.xor_false, List.all_cons, List.all_nil,
    Bool.and_true, h₂ i₁ hi₁ j (by omega) b hb]

variable (W)

/-- The controlled negations of the program of a function: each has at least one and at most three
wires, all distinct wires of the program. -/
theorem forall_mem_functionOps (q₀ i₀ : ℕ) {i₁ : ℕ} (hi₁ : i₁ < W.numStacks) (a₀ a₁ : ℕ) {b : ℕ}
    (hb : b < W.numSymbols) (n m T : ℕ) :
    ∀ op ∈ W.functionOps q₀ i₀ i₁ a₀ a₁ b n m T,
      op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < W.functionWires n m T := by
  intro op hop
  unfold functionOps at hop
  unfold functionWires
  have hH : m + W.window ≤ W.verifierHeight m n T := by
    rw [verifierHeight, Nat.succ_mul]
    omega
  generalize W.verifierHeight m n T = H at hop hH ⊢
  have hle : W.layerSize H ≤ W.tableauSize H T := Nat.le_add_left _ _
  rcases List.mem_append.1 hop with hop | hop
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := forall_mem_moveOps (Nat.le_add_right n m) op hop
    exact ⟨h₁, h₂, h₃, fun a ha => (h₄ a ha).trans_le (Nat.le_add_right _ _)⟩
  rcases List.mem_append.1 hop with hop | hop
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := W.forall_mem_inputOps (n + m + n) H q₀ i₀ [] a₀ a₁
      (cert := n + m) (e := n) le_rfl op hop
    exact ⟨h₁, h₂, h₃, fun a ha => (h₄ a ha).2.trans_le (Nat.add_le_add_left hle _)⟩
  rcases List.mem_append.1 hop with hop | hop
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := W.forall_mem_tableauOps (n + m + n) H T (by omega) op hop
    exact ⟨h₁, h₂, h₃, fun a ha => (h₄ a ha).2⟩
  · refine forall_mem_rowOps (fun j hj => by omega) (fun j hj ctl hc => ?_) op hop
    have h₁ := W.cell_lt_layerSize hi₁ (show j < H by omega) hb
    rw [List.mem_singleton] at hc
    subst hc
    refine ⟨by simp, List.nodup_singleton _, fun a ha => ?_⟩
    rw [List.mem_singleton] at ha
    subst ha
    unfold cellWire tableauSize
    omega

end WindowMachine

/-- **Reversible programs for a function in FP.** Let a function on words of bits be computed in
polynomial time, and let its values on words of length `n` have length `m n`, for a polynomial `m`.
There are programs `ops n` of controlled negations on the first `w n` wires, both written in
polynomial time from `n` in unary, such that every controlled negation has at least one and at most
three wires, all distinct, and such that the program for the length of a word, started with the word
on the first wires and `false` on all others, leaves the value of the function on the first
wires. -/
theorem exists_functionOps {f : List Bool → List Bool}
    (hf : InFP (fun x : List Bool => x) (fun y : List Bool => y) f) (m : Polynomial ℕ)
    (hm : ∀ x, (f x).length = m.eval x.length) :
    ∃ (ops : ℕ → List (List ℕ)) (w : ℕ → ℕ),
      PolyTime (fun l : List Unit => ops l.length) ∧
      PolyTime (fun l : List Unit => List.replicate (w l.length) ()) ∧
      (∀ n, n ≤ w n ∧ ∀ op ∈ ops n,
        op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < w n) ∧
      ∀ x, ∀ j < m.eval x.length,
        runOps (ops x.length) (loadWord 0 x) j = (f x).getD j false := by
  obtain ⟨-, -, M, p, hM⟩ := hf
  obtain ⟨W, i₀, i₁, q₀, ι, o, hW, hi₀, hi₁, hq₀, hι, hιinj, ho, hoinj, hrun⟩ :=
    exists_windowMachine M
  have hn : PolyTime fun l : List Unit => List.replicate l.length () := polyTime_length
  have hmn : PolyTime fun l : List Unit => List.replicate (m.eval l.length) () :=
    polyTime_unary_eval m
  have hT : PolyTime fun l : List Unit => List.replicate (p.eval l.length) () :=
    polyTime_unary_eval p
  have hH : PolyTime fun l : List Unit =>
      List.replicate (W.verifierHeight (m.eval l.length) l.length (p.eval l.length)) () :=
    W.polyTime_verifierHeight hmn hn hT
  have hd : PolyTime fun l : List Unit => List.replicate (l.length + m.eval l.length) () :=
    (hn.append hmn).congr fun l => List.replicate_append_replicate
  have hb : PolyTime fun l : List Unit =>
      List.replicate (l.length + m.eval l.length + l.length) () :=
    (hd.append hn).congr fun l => List.replicate_append_replicate
  have hmove : PolyTime fun l : List Unit => moveOps (l.length + m.eval l.length) l.length := by
    have hi : PolyTime fun q : List Unit × ℕ => q.2 := PolyTime.snd'
    have hdi : PolyTime fun q : List Unit × ℕ => q.1.length + m.eval q.1.length + q.2 :=
      ((PolyTime.of_unary hd).comp PolyTime.fst').add hi
    have h₁ : PolyTime fun l : List Unit =>
        rowOps (fun i => l.length + m.eval l.length + i) (fun i => [[i]]) l.length :=
      polyTime_rowOps (dst := fun (l : List Unit) i => l.length + m.eval l.length + i)
        (terms := fun _ i => [[i]]) hdi ((hi.cons (polyTime_const [])).cons (polyTime_const [])) hn
    have h₂ : PolyTime fun l : List Unit =>
        rowOps (fun i => i) (fun i => [[l.length + m.eval l.length + i]]) l.length :=
      polyTime_rowOps (dst := fun (_ : List Unit) i => i)
        (terms := fun l i => [[l.length + m.eval l.length + i]]) hi
        ((hdi.cons (polyTime_const [])).cons (polyTime_const [])) hn
    exact h₁.append h₂
  have hstride : PolyTime fun l : List Unit => List.replicate
      (W.stride (W.verifierHeight (m.eval l.length) l.length (p.eval l.length))) () :=
    (W.polyTime_stride.comp hH).congr fun l => by rw [List.length_replicate]
  have hcopy : PolyTime fun l : List Unit => rowOps (fun j => j)
      (fun j => [[W.cellWire (l.length + m.eval l.length + l.length)
        (W.verifierHeight (m.eval l.length) l.length (p.eval l.length)) (p.eval l.length) i₁ j
          (o true)]]) (m.eval l.length) := by
    have hj : PolyTime fun q : List Unit × ℕ => q.2 := PolyTime.snd'
    have hcell : PolyTime fun q : List Unit × ℕ =>
        W.cellWire (q.1.length + m.eval q.1.length + q.1.length)
          (W.verifierHeight (m.eval q.1.length) q.1.length (p.eval q.1.length)) (p.eval q.1.length)
          i₁ q.2 (o true) :=
      ((((((PolyTime.of_unary hb).comp PolyTime.fst').add
        (((PolyTime.of_unary hT).comp PolyTime.fst').mul
          ((PolyTime.of_unary hstride).comp PolyTime.fst'))).add (polyTime_const W.numStates)).add
            ((((polyTime_const i₁).mul ((PolyTime.of_unary hH).comp PolyTime.fst')).add hj).mul
              (polyTime_const W.numSymbols))).add (polyTime_const (o true)))
    exact polyTime_rowOps (dst := fun (_ : List Unit) j => j) (terms := fun l j =>
      [[W.cellWire (l.length + m.eval l.length + l.length)
        (W.verifierHeight (m.eval l.length) l.length (p.eval l.length)) (p.eval l.length) i₁ j
          (o true)]]) hj ((hcell.cons (polyTime_const [])).cons (polyTime_const [])) hmn
  refine ⟨fun n => W.functionOps q₀ i₀ i₁ (ι false) (ι true) (o true) n (m.eval n) (p.eval n),
    fun n => W.functionWires n (m.eval n) (p.eval n), ?_, ?_, fun n => ⟨?_, ?_⟩, fun x j hj => ?_⟩
  · exact hmove.append ((W.polyTime_inputOps _ _ _ _ (PolyTime.of_unary hb) hH (polyTime_const [])
      (PolyTime.of_unary hd) hn).append ((W.polyTime_tableauOps (PolyTime.of_unary hb) hH hT).append
        hcopy))
  · refine ((hb.append (hT.unaryMul hstride)).append (W.polyTime_unary_layerSize hH)).congr
      fun l => ?_
    rw [List.replicate_append_replicate, List.replicate_append_replicate, Nat.add_assoc]
    rfl
  · exact (Nat.le_add_left n (n + m.eval n)).trans (Nat.le_add_right _ _)
  · exact W.forall_mem_functionOps q₀ i₀ hi₁ _ _ (ho true) n _ _
  · have hne : ι false ≠ ι true := fun h => by simpa using hιinj h
    rw [WindowMachine.runOps_functionOps hW hq₀ hi₀ hi₁ (hι false) (hι true) hne (ho true) _ x hj]
    have hx : (x.map fun c => if c then ι true else ι false) = x.map ι :=
      List.map_congr_left fun c _ => by cases c <;> rfl
    have hjf : j < (f x).length := by rwa [hm]
    rw [hx, hrun x (f x) _ (hM x), List.getElem?_map, List.getElem?_eq_getElem hjf,
      List.getD_eq_getElem _ _ hjf]
    cases (f x)[j]
    · simpa using fun h : o false = o true => by simpa using hoinj h
    · simp

end Complexity
