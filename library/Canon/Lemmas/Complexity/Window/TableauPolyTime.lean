import Canon.Lemmas.Complexity.Window.Tableau
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Complexity.PolyTime.NatDiv

/-!
# The tableau of a window machine is written in polynomial time

The program `Complexity.WindowMachine.tableauOps` of the steps of a window machine is a list of
controlled negations whose wires are numbers. This file shows, in the typed layer
`Complexity.PolyTime`, that it is computed in polynomial time from the first wire, a number in
binary, and from the number of cells of a stack and the number of steps, both in unary. The
machine is fixed: the numbers of states, stacks and letters, the depth of the windows and the
two tables of the transition are constants, so that the lists indexed by them are finite
concatenations; only the moments of time and the cells of a stack run through lists that grow.

* `Complexity.PolyTime.flatMap_list`, `Complexity.PolyTime.map_list`: concatenations and lists
  over a fixed list of indices, which need no code.
* `Complexity.Tableau.Layout.polyTime_assigns`: the assignments of a tableau.
* `Complexity.WindowMachine.polyTime_tableauAssigns`,
  `Complexity.WindowMachine.polyTime_tableauOps`: the assignments and the program of the steps
  of a window machine.
* `Complexity.WindowMachine.polyTime_stride`: the distance between two layers, in unary.
-/

namespace Complexity

variable {γ : Type} [PCode γ] {β : Type} [PCode β]

/-- The concatenation of the values of the functions of a fixed list, each computed in
polynomial time. -/
theorem PolyTime.flatMap_list {ι : Type*} (l : List ι) {g : ι → γ → List β}
    (hg : ∀ i ∈ l, PolyTime (g i)) : PolyTime fun c => l.flatMap fun i => g i c := by
  induction l with
  | nil => exact polyTime_const []
  | cons i l ih =>
    exact (hg i List.mem_cons_self).append (ih fun j hj => hg j (List.mem_cons_of_mem _ hj))

/-- The list of the values of the functions of a fixed list, each computed in polynomial
time. -/
theorem PolyTime.map_list {ι : Type*} (l : List ι) {g : ι → γ → β}
    (hg : ∀ i ∈ l, PolyTime (g i)) : PolyTime fun c => l.map fun i => g i c := by
  induction l with
  | nil => exact polyTime_const []
  | cons i l ih =>
    exact (hg i List.mem_cons_self).cons (ih fun j hj => hg j (List.mem_cons_of_mem _ hj))

/-- Whether a fixed list of natural numbers has the member `a` at a place computed in polynomial
time. -/
theorem PolyTime.decide_getElem?_eq (l : List ℕ) (a : ℕ) {i : γ → ℕ} (hi : PolyTime i) :
    PolyTime fun c => decide (l[i c]? = some a) := by
  induction l generalizing i with
  | nil => exact (polyTime_const false).congr fun c => by simp
  | cons b l ih =>
    refine (PolyTime.ite (p := fun c => i c = 0) (hi.natEq (polyTime_const 0))
      (polyTime_const (decide (b = a))) (ih (hi.natSub (polyTime_const 1)))).congr fun c => ?_
    rcases Nat.eq_zero_or_pos (i c) with h | h
    · simp [h]
    · obtain ⟨j, hj⟩ : ∃ j, i c = j + 1 := ⟨i c - 1, by omega⟩
      simp [hj]

namespace Tableau

namespace Layout

variable (L₀ : Layout)

/-- The place of a level of the chain depends only on the numbers of states and letters. -/
theorem levelStart_mk (H base q : ℕ) :
    ({ L₀ with H := H, base := base } : Layout).levelStart q = L₀.levelStart q := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (· + L₀.levelSize q) ih

variable {base H t : γ → ℕ}

/-- The first wire of a row is computed in polynomial time. -/
theorem polyTime_rowStart (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).rowStart (t c) := by
  have h : PolyTime fun c => base c + t c * (L₀.nS + L₀.κ * H c * L₀.A + L₀.κ * L₀.B +
      L₀.levelStart (L₀.κ * L₀.B + 1)) := by fun_prop
  refine h.congr fun c => ?_
  rw [← levelStart_mk L₀ (H c) (base c)]
  rfl

/-- The number of wires of a row that hold the state and the cells is computed in polynomial
time. -/
theorem polyTime_mainSize (hH : PolyTime H) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).mainSize :=
  (polyTime_const L₀.nS).add (((polyTime_const L₀.κ).mul hH).mul (polyTime_const L₀.A))

variable {σ k i a p q u d w : γ → ℕ}

/-- The wire of a state is computed in polynomial time. -/
theorem polyTime_stateWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t)
    (hσ : PolyTime σ) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).stateWire (t c) (σ c) :=
  (polyTime_rowStart L₀ hbase hH ht).add hσ

/-- The wire of a letter in a cell is computed in polynomial time. -/
theorem polyTime_cellWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t)
    (hk : PolyTime k) (hi : PolyTime i) (ha : PolyTime a) :
    PolyTime fun c =>
      ({ L₀ with H := H c, base := base c } : Layout).cellWire (t c) (k c) (i c) (a c) :=
  (((polyTime_rowStart L₀ hbase hH ht).add (polyTime_const L₀.nS)).add
    (((hk.mul hH).add hi).mul (polyTime_const L₀.A))).add ha

/-- The wire of a flag is computed in polynomial time. -/
theorem polyTime_flagWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t)
    (hp : PolyTime p) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).flagWire (t c) (p c) :=
  ((polyTime_rowStart L₀ hbase hH ht).add (polyTime_mainSize L₀ hH)).add hp

/-- A wire of a fixed level of the chain is computed in polynomial time. -/
theorem polyTime_chainWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t) (q : ℕ)
    (hu : PolyTime u) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).chainWire (t c) q (u c) :=
  (((((polyTime_rowStart L₀ hbase hH ht).add (polyTime_mainSize L₀ hH)).add
    (polyTime_const (L₀.κ * L₀.B))).add (polyTime_const (L₀.levelStart q))).add hu).congr
      fun c => by rw [← levelStart_mk L₀ (H c) (base c)]; rfl

/-- The wire of a content of one of the top cells is computed in polynomial time. -/
theorem polyTime_digitWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t)
    (hp : PolyTime p) (hd : PolyTime d) :
    PolyTime fun c =>
      ({ L₀ with H := H c, base := base c } : Layout).digitWire (t c) (p c) (d c) :=
  PolyTime.ite (p := fun c => d c = 0) (hd.natEq (polyTime_const 0))
    (polyTime_flagWire L₀ hbase hH ht hp)
    (polyTime_cellWire L₀ hbase hH ht (hp.natDiv (polyTime_const L₀.B))
      (hp.natMod (polyTime_const L₀.B)) (hd.natSub (polyTime_const 1)))

/-- The wire of a window is computed in polynomial time. -/
theorem polyTime_winWire (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t)
    (hw : PolyTime w) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).winWire (t c) (w c) :=
  polyTime_chainWire L₀ hbase hH ht (L₀.κ * L₀.B) hw

/-- The assignments of the flags are computed in polynomial time. -/
theorem polyTime_flagAssign (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).flagAssign (t c) :=
  PolyTime.map_list (List.range (L₀.κ * L₀.B)) fun p _ =>
    (polyTime_flagWire L₀ hbase hH ht (polyTime_const p)).prodMk
      ((polyTime_const []).cons (PolyTime.map_list (List.range L₀.A) fun a _ =>
        (polyTime_cellWire L₀ hbase hH ht (polyTime_const (p / L₀.B))
          (polyTime_const (p % L₀.B)) (polyTime_const a)).cons (polyTime_const [])))

/-- The assignments of the chain are computed in polynomial time. -/
theorem polyTime_chainAssign (hbase : PolyTime base) (hH : PolyTime H) (ht : PolyTime t) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).chainAssign (t c) :=
  (PolyTime.map_list (List.range L₀.nS) fun u _ =>
    (polyTime_chainWire L₀ hbase hH ht 0 (polyTime_const u)).prodMk
      (((polyTime_stateWire L₀ hbase hH ht (polyTime_const u)).cons (polyTime_const [])).cons
        (polyTime_const []))).append
    (PolyTime.flatMap_list (List.range (L₀.κ * L₀.B)) fun q _ =>
      PolyTime.map_list (List.range (L₀.levelSize (q + 1))) fun u _ =>
        (polyTime_chainWire L₀ hbase hH ht (q + 1) (polyTime_const u)).prodMk
          (((polyTime_chainWire L₀ hbase hH ht q (polyTime_const (u % L₀.levelSize q))).cons
            ((polyTime_digitWire L₀ hbase hH ht (polyTime_const q)
              (polyTime_const (u / L₀.levelSize q))).cons (polyTime_const []))).cons
            (polyTime_const [])))

/-- The assignments of the next state are computed in polynomial time. -/
theorem polyTime_stateAssign (ns : ℕ → ℕ) (hbase : PolyTime base) (hH : PolyTime H)
    (ht : PolyTime t) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).stateAssign ns (t c) :=
  PolyTime.map_list (List.range L₀.nS) fun σ _ =>
    (polyTime_stateWire L₀ hbase hH (ht.add (polyTime_const 1)) (polyTime_const σ)).prodMk
      (PolyTime.flatMap_list (List.range L₀.nW) fun w _ =>
        PolyTime.ite (p := fun _ => ns w = σ) (polyTime_const _)
          (((polyTime_winWire L₀ hbase hH ht (polyTime_const w)).cons (polyTime_const [])).cons
            (polyTime_const []))
          (polyTime_const []))

/-- Whether a window has a term in the assignment of a wire of a cell is computed in polynomial
time from the number of the cell. -/
theorem polyTime_cellCond (rep : ℕ → ℕ → List ℕ) (k a w : ℕ) (hH : PolyTime H)
    (hi : PolyTime i) :
    PolyTime fun c =>
      decide (({ L₀ with H := H c, base := base c } : Layout).cellCond rep k (i c) a w) := by
  refine (PolyTime.ite (p := fun c => i c < (rep w k).length)
    (hi.natLT (polyTime_const _)) (PolyTime.decide_getElem?_eq (rep w k) a hi)
    (((hi.add (polyTime_const L₀.B)).natSub (polyTime_const (rep w k).length)).natLT hH)).congr
    fun c => ?_
  unfold cellCond
  split_ifs <;> rfl

/-- The term of a window in the assignment of a wire of a cell is computed in polynomial
time. -/
theorem polyTime_cellCtl (rep : ℕ → ℕ → List ℕ) (k a w : ℕ) (hbase : PolyTime base)
    (hH : PolyTime H) (ht : PolyTime t) (hi : PolyTime i) :
    PolyTime fun c =>
      ({ L₀ with H := H c, base := base c } : Layout).cellCtl rep (t c) k (i c) a w :=
  PolyTime.ite (p := fun c => i c < (rep w k).length) (hi.natLT (polyTime_const _))
    ((polyTime_winWire L₀ hbase hH ht (polyTime_const w)).cons (polyTime_const []))
    ((polyTime_winWire L₀ hbase hH ht (polyTime_const w)).cons
      ((polyTime_cellWire L₀ hbase hH ht (polyTime_const k)
        ((hi.add (polyTime_const L₀.B)).natSub (polyTime_const (rep w k).length))
        (polyTime_const a)).cons (polyTime_const [])))

/-- The assignments of the cells of the next moment are computed in polynomial time, the number
of cells of a stack being given in unary. -/
theorem polyTime_cellAssign (rep : ℕ → ℕ → List ℕ) (hbase : PolyTime base)
    (hH : PolyTime fun c => List.replicate (H c) ()) (ht : PolyTime t) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).cellAssign rep (t c) := by
  have hb : PolyTime fun x : γ × ℕ => base x.1 := hbase.comp PolyTime.fst'
  have hH' : PolyTime fun x : γ × ℕ => H x.1 := (PolyTime.of_unary hH).comp PolyTime.fst'
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hi : PolyTime fun x : γ × ℕ => x.2 := PolyTime.snd'
  exact PolyTime.flatMap_list (List.range L₀.κ) fun k _ =>
    PolyTime.flatMap
      (g := fun c i => (List.range L₀.A).map fun a =>
        (({ L₀ with H := H c, base := base c } : Layout).cellWire (t c + 1) k i a,
          (List.range L₀.nW).flatMap fun w =>
            if ({ L₀ with H := H c, base := base c } : Layout).cellCond rep k i a w then
              [({ L₀ with H := H c, base := base c } : Layout).cellCtl rep (t c) k i a w]
            else []))
      (PolyTime.map_list (List.range L₀.A) fun a _ =>
        (polyTime_cellWire L₀ hb hH' (ht'.add (polyTime_const 1)) (polyTime_const k) hi
          (polyTime_const a)).prodMk
          (PolyTime.flatMap_list (List.range L₀.nW) fun w _ =>
            PolyTime.ite (polyTime_cellCond L₀ rep k a w hH' hi)
              ((polyTime_cellCtl L₀ rep k a w hb hH' ht' hi).cons (polyTime_const []))
              (polyTime_const [])))
      (PolyTime.listRange hH)

/-- The assignments of a step are computed in polynomial time, the number of cells of a stack
being given in unary. -/
theorem polyTime_stepAssign (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ) (hbase : PolyTime base)
    (hH : PolyTime fun c => List.replicate (H c) ()) (ht : PolyTime t) :
    PolyTime fun c =>
      ({ L₀ with H := H c, base := base c } : Layout).stepAssign ns rep (t c) :=
  (((polyTime_flagAssign L₀ hbase (PolyTime.of_unary hH) ht).append
    (polyTime_chainAssign L₀ hbase (PolyTime.of_unary hH) ht)).append
    (polyTime_stateAssign L₀ ns hbase (PolyTime.of_unary hH) ht)).append
    (polyTime_cellAssign L₀ rep hbase hH ht)

/-- **The assignments of a tableau are computed in polynomial time** from its first wire, the
number of cells of a stack and the number of steps being given in unary; the numbers of states,
stacks and letters, the depth of the windows and the tables are fixed. -/
theorem polyTime_assigns (ns : ℕ → ℕ) (rep : ℕ → ℕ → List ℕ) {T : γ → ℕ}
    (hbase : PolyTime base) (hH : PolyTime fun c => List.replicate (H c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => ({ L₀ with H := H c, base := base c } : Layout).assigns ns rep (T c) :=
  PolyTime.flatMap
    (g := fun c t => ({ L₀ with H := H c, base := base c } : Layout).stepAssign ns rep t)
    (polyTime_stepAssign L₀ ns rep (hbase.comp PolyTime.fst') (hH.comp PolyTime.fst')
      PolyTime.snd')
    (PolyTime.listRange hT)

end Layout

end Tableau

namespace WindowMachine

variable (W : WindowMachine)

/-- The assignments of the tableau of a window machine are computed in polynomial time from its
first wire, the number of cells of a stack and the number of steps being given in unary. -/
theorem polyTime_tableauAssigns {base : γ → ℕ} {H T : γ → ℕ} (hbase : PolyTime base)
    (hH : PolyTime fun c => List.replicate (H c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => (W.layout (base c) (H c)).assigns W.tabNs W.tabRep (T c) :=
  Tableau.Layout.polyTime_assigns (W.layout 0 0) W.tabNs W.tabRep hbase hH hT

/-- **The program of the steps of a window machine is computed in polynomial time** from its
first wire, the number of cells of a stack and the number of steps being given in unary. -/
theorem polyTime_tableauOps {base : γ → ℕ} {H T : γ → ℕ} (hbase : PolyTime base)
    (hH : PolyTime fun c => List.replicate (H c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => W.tableauOps (base c) (H c) (T c) := by
  have hops : PolyTime fun x : γ × ℕ × List (List ℕ) => Quantum.Wire.assignOps x.2 := by
    unfold Quantum.Wire.assignOps
    fun_prop
  exact PolyTime.flatMap (g := fun _ a => Quantum.Wire.assignOps a) hops
    (W.polyTime_tableauAssigns hbase hH hT)

/-- The distance between two layers of the tableau of a window machine is computed in polynomial
time, in unary, from the number of cells of a stack in unary. -/
theorem polyTime_stride :
    PolyTime fun l : List Unit => List.replicate (W.stride l.length) () := by
  refine (polyTime_unary_eval (Polynomial.C (W.numStates + W.numStacks * W.window +
    (W.layout 0 0).levelStart (W.numStacks * W.window + 1)) +
    Polynomial.C (W.numStacks * W.numSymbols) * Polynomial.X)).congr fun l => ?_
  have h : (W.layout 0 0).levelStart (W.numStacks * W.window + 1) =
      (W.layout 0 l.length).levelStart (W.numStacks * W.window + 1) :=
    (Tableau.Layout.levelStart_mk (W.layout 0 0) l.length 0 _).symm
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, h]
  congr 1
  change _ = W.numStates + W.numStacks * l.length * W.numSymbols + W.numStacks * W.window +
    (W.layout 0 l.length).levelStart (W.numStacks * W.window + 1)
  ring

end WindowMachine

end Complexity
