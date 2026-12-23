import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Real.Basic


noncomputable section

namespace Computability

inductive BoolCircuit.Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

namespace BoolCircuit.Gate

def inputs : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

def eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

end BoolCircuit.Gate

structure BoolCircuit (n : ℕ) where
  gates : List BoolCircuit.Gate
  outputs : List ℕ
  gate_lt : ∀ (k : ℕ) (hk : k < gates.length), ∀ i ∈ gates[k].inputs, i < n + k
  output_lt : ∀ o ∈ outputs, o < n + gates.length

namespace BoolCircuit

variable {n : ℕ}

def wires (C : BoolCircuit n) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (List.ofFn fun i : Fin n => x.getD i false)

def eval (C : BoolCircuit n) (x : List Bool) : List Bool :=
  C.outputs.map fun o => (C.wires x).getD o false

def size (C : BoolCircuit n) : ℕ := C.gates.length + (C.gates.map fun g => g.inputs.length).sum

end BoolCircuit

def circuitComplexity (f : List Bool → List Bool) (n : ℕ) : ℕ∞ :=
  ⨅ (C : BoolCircuit n) (_ : ∀ x : List Bool, x.length = n → C.eval x = f x), (C.size : ℕ∞)

def IsWellBehavedComplexity (M : ℕ → ℝ) : Prop :=
  (∀ ℓ : ℕ, 0 < ℓ → 0 < M ℓ) ∧ ∃ γ : ℝ, 1 ≤ γ ∧ ∀ a b : ℕ, 0 < a → 0 < b →
    1 ≤ M (a + b) / (M a + M b) ∧ M (a + b) / (M a + M b) ≤ γ

inductive RecursionTree (α : Type*)
  | node (a : α) (children : List (RecursionTree α))

def RecursionTree.depth {α : Type*} : RecursionTree α → ℕ
  | .node _ cs => (cs.map fun c => c.depth + 1).foldr max 0

def recursionTree {α : Type*} (calls : α → List α) (hwf : WellFounded fun b a => b ∈ calls a) :
    α → RecursionTree α :=
  hwf.fix fun a ih => .node a ((calls a).attach.map fun b => ih b.1 b.2)

end Computability

namespace Nat

def decimalDigitExtraction (s t : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => 10 * s / t :: decimalDigitExtraction (10 * s % t) t k

end Nat
