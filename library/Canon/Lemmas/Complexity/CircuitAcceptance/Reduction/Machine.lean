import Canon.Lemmas.Complexity.PolyFun.Append
import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.LengthPoly
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Emit
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.HardwireRec
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Filter

/-!
# The machine of the reduction to the circuit acceptance problem

For a uniform family `δ` of circuits, a polynomial `a` and arities `ar`, one machine turns a
word `x` of bits, in polynomial time, into the program of the circuit that first writes `x` by
NOT gates and then runs the steps of `δ |x|` that fit into `|x| + a(|x|)` qubits
(`Complexity.CircuitAcceptance.exists_reductionMachine`).

The machine is put together from machines for the parts of the computation: the code of
`δ |x|` (the uniformity of `δ`), the number `|x| + a(|x|)` in unary, the records of the steps
that fit, the records of the NOT gates, and the program of a circuit given by its records.
-/

namespace Complexity.CircuitAcceptance

open Turing

variable {N : ℕ}

/-- The reduction is computed in polynomial time: one machine turns every word `x` of bits,
within a polynomial number of steps, into the program of the circuit
`reduct ar iX (|x| + a(|x|)) x (δ |x|)`, for a family of circuits `δ` whose codes are computed
in polynomial time from the numbers `n` in unary. -/
theorem exists_reductionMachine (ar : Fin N → ℕ) (iX : Fin N) (a : Polynomial ℕ)
    (δ : ℕ → List (Fin N × ℕ))
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ x : List Bool,
      OutputsWithin M x (progCode (reduct ar iX (x.length + a.eval x.length) x (δ x.length)))
        (p.eval x.length) := by
  -- the code of the circuit `δ |x|`
  obtain ⟨fδ, hfδ, hδP⟩ := exists_polyFunOn_range (enc := fun n : ℕ => List.replicate n true)
    (val := fun n => InBQP.circuitCode (δ n)) hδ.2.2
  have hunary : ∀ x : List Bool, x.map (fun _ => true) = List.replicate x.length true :=
    fun x => List.map_const'
  have h₁ : PolyFun fun x : List Bool => InBQP.circuitCode (δ x.length) :=
    (PolyFunOn.comp hδP (polyFun_map fun _ : Bool => true)
      fun x _ => ⟨x.length, (hunary x).symm⟩).congr fun x _ => by
        rw [hunary]
        exact hfδ x.length
  -- the number of qubits, in unary
  have h₂ : PolyFun fun x : List Bool => List.replicate (x.length + a.eval x.length) true :=
    polyFun_iff.2 (exists_lengthPolyMachine a)
  -- the code and the number of qubits, separated by the letter `none`
  have h₃ : PolyFun fun x : List Bool => (InBQP.circuitCode (δ x.length)).map some ++
      none :: List.replicate (x.length + a.eval x.length) (some true) :=
    (PolyFunOn.append ((polyFun_map_append some [none]).comp h₁)
      ((polyFun_map some).comp h₂)).congr fun x _ => by simp
  -- the records of the steps that fit
  obtain ⟨fF, hfF, hFP⟩ := exists_polyFunOn_range (α := List (Fin N × ℕ) × ℕ)
    (enc := fun cw => (InBQP.circuitCode cw.1).map some ++ none :: List.replicate cw.2 (some true))
    (val := fun cw => recCode (cw.1.filter fun s => s.2 + ar s.1 ≤ cw.2)) (by
      obtain ⟨M, p, h⟩ := exists_filterMachine ar
      refine ⟨M, p, fun cw => ?_⟩
      have e : ((InBQP.circuitCode cw.1).map some ++
          none :: List.replicate cw.2 (some true)).length =
            (InBQP.circuitCode cw.1).length + cw.2 + 1 := by
        simp [Nat.add_assoc]
      rw [e]
      exact h cw.1 cw.2)
  have h₄ : PolyFun fun x : List Bool =>
      recCode ((δ x.length).filter fun s => s.2 + ar s.1 ≤ x.length + a.eval x.length) :=
    (PolyFunOn.comp hFP h₃
      fun x _ => ⟨(δ x.length, x.length + a.eval x.length), rfl⟩).congr fun x _ =>
        hfF (δ x.length, x.length + a.eval x.length)
  -- the records of the NOT gates that write `x`
  have h₅ : PolyFun fun x : List Bool => recCode (hardwire iX 0 x) :=
    polyFun_iff.2 (exists_hardwireMachine iX)
  -- the records of the whole circuit
  have h₆ : PolyFun fun x : List Bool =>
      recCode (reduct ar iX (x.length + a.eval x.length) x (δ x.length)) :=
    (PolyFunOn.append h₅ h₄).congr fun x _ => (recCode_append _ _).symm
  -- its program
  obtain ⟨fE, hfE, hEP⟩ := exists_polyFunOn_range (enc := recCode) (val := progCode)
    (exists_emitMachine N)
  exact polyFun_iff.1 ((PolyFunOn.comp hEP h₆ fun x _ => ⟨_, rfl⟩).congr fun x _ => hfE _)

end Complexity.CircuitAcceptance
