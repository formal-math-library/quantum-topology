import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Complexity.Window.InputRow

/-!
# The input row of a tableau is written in polynomial time

The program `Complexity.WindowMachine.inputOps` of the input row of the tableau of a window
machine is computed in polynomial time, in the typed layer `Complexity.PolyTime`, from the
first wire of the tableau, the number of cells of a stack in unary, the constant letters, the
first certificate wire and the number of certificate wires in unary.
-/

namespace Complexity

namespace WindowMachine

open Quantum.Wire

variable {γ : Type} [PCode γ]

/-- The terms of a cell of the input row are computed in polynomial time. -/
theorem polyTime_cellTerms (a₀ a₁ : ℕ) {u : γ → List ℕ} {cert e i g : γ → ℕ} (hu : PolyTime u)
    (hcert : PolyTime cert) (he : PolyTime e) (hi : PolyTime i) (hg : PolyTime g) :
    PolyTime fun c => cellTerms (u c) a₀ a₁ (cert c) (e c) (i c) (g c) := by
  have hmin : PolyTime fun c => List.replicate (min (i c) (u c).length) () :=
    PolyTime.unaryMin hi hu.length
  have hget : PolyTime fun c => (u c).getD (min (i c) (u c).length) 0 :=
    PolyTime.listGetD hu hmin (polyTime_const 0)
  have hlt1 : PolyTime fun c => decide (i c < (u c).length) := PolyTime.natLT hi hu.natLength
  have hlt2 : PolyTime fun c => decide (i c < (u c).length + e c) :=
    PolyTime.natLT hi (hu.natLength.add he)
  have heq0 : PolyTime fun c => decide ((u c).getD (min (i c) (u c).length) 0 = g c) :=
    PolyTime.natEq hget hg
  have heq1 : PolyTime fun c => decide (g c = a₁) := PolyTime.natEq hg (polyTime_const a₁)
  have heq2 : PolyTime fun c => decide (g c = a₀) := PolyTime.natEq hg (polyTime_const a₀)
  have hw : PolyTime fun c => cert c + (i c - (u c).length) :=
    hcert.add (hi.natSub hu.natLength)
  have hnil : PolyTime fun _ : γ => ([] : List (List ℕ)) := polyTime_const []
  have hone : PolyTime fun _ : γ => ([[]] : List (List ℕ)) := polyTime_const [[]]
  have ht1 : PolyTime fun c => [[cert c + (i c - (u c).length)]] :=
    (hw.cons (polyTime_const [])).cons (polyTime_const [])
  have ht0 : PolyTime fun c => [[], [cert c + (i c - (u c).length)]] :=
    (polyTime_const []).cons ((hw.cons (polyTime_const [])).cons (polyTime_const []))
  have h : PolyTime fun c =>
      if i c < (u c).length then
        (if (u c).getD (min (i c) (u c).length) 0 = g c then [[]] else ([] : List (List ℕ)))
      else if i c < (u c).length + e c then
        (if g c = a₁ then [[cert c + (i c - (u c).length)]]
          else if g c = a₀ then [[], [cert c + (i c - (u c).length)]] else [])
      else [] :=
    PolyTime.ite hlt1 (PolyTime.ite heq0 hone hnil)
      (PolyTime.ite hlt2 (PolyTime.ite heq1 ht1 (PolyTime.ite heq2 ht0 hnil)) hnil)
  refine h.congr fun c => ?_
  unfold cellTerms
  by_cases h1 : i c < (u c).length
  · rw [if_pos h1, if_pos h1, min_eq_left h1.le]
  · rw [if_neg h1, if_neg h1]

/-- The terms of the wires of the input row are computed in polynomial time. -/
theorem polyTime_inputTerms (W : WindowMachine) (q₀ i₀ a₀ a₁ : ℕ) {u : γ → List ℕ}
    {H cert e j : γ → ℕ} (hH : PolyTime H) (hu : PolyTime u) (hcert : PolyTime cert)
    (he : PolyTime e) (hj : PolyTime j) :
    PolyTime fun c => W.inputTerms (H c) q₀ i₀ (u c) a₀ a₁ (cert c) (e c) (j c) := by
  have hcell : PolyTime fun c => cellTerms (u c) a₀ a₁ (cert c) (e c)
      ((j c - W.numStates) / W.numSymbols % H c) ((j c - W.numStates) % W.numSymbols) :=
    polyTime_cellTerms a₀ a₁ hu hcert he (by fun_prop) (by fun_prop)
  have hlt : PolyTime fun c => decide (j c < W.numStates) :=
    PolyTime.natLT hj (polyTime_const _)
  have heq : PolyTime fun c => decide (j c = q₀) := PolyTime.natEq hj (polyTime_const q₀)
  have hk : PolyTime fun c => decide ((j c - W.numStates) / W.numSymbols / H c = i₀) :=
    PolyTime.natEq (by fun_prop) (polyTime_const i₀)
  have hnil : PolyTime fun _ : γ => ([] : List (List ℕ)) := polyTime_const []
  have hone : PolyTime fun _ : γ => ([[]] : List (List ℕ)) := polyTime_const [[]]
  exact PolyTime.ite hlt (PolyTime.ite heq hone hnil) (PolyTime.ite hk hcell hnil)

/-- **The program of the input row is computed in polynomial time** from the first wire of the
tableau, the number of cells of a stack in unary, the constant letters, the first certificate
wire and the number of certificate wires in unary. -/
theorem polyTime_inputOps (W : WindowMachine) (q₀ i₀ a₀ a₁ : ℕ) {base H cert e : γ → ℕ}
    {u : γ → List ℕ} (hbase : PolyTime base) (hH : PolyTime fun c => List.replicate (H c) ())
    (hu : PolyTime u) (hcert : PolyTime cert) (he : PolyTime fun c => List.replicate (e c) ()) :
    PolyTime fun c => W.inputOps (base c) (H c) q₀ i₀ (u c) a₀ a₁ (cert c) (e c) := by
  have hL : PolyTime fun c => List.replicate (W.layerSize (H c)) () :=
    ((polyTime_const (List.replicate W.numStates ())).append
      (((polyTime_const (List.replicate W.numStacks ())).unaryMul hH).unaryMul
        (polyTime_const (List.replicate W.numSymbols ())))).congr fun c => by
      rw [List.replicate_append_replicate, layerSize]
  have hterm : PolyTime fun p : γ × ℕ =>
      W.inputTerms (H p.1) q₀ i₀ (u p.1) a₀ a₁ (cert p.1) (e p.1) p.2 :=
    polyTime_inputTerms W q₀ i₀ a₀ a₁ ((PolyTime.of_unary hH).comp PolyTime.fst')
      (hu.comp PolyTime.fst') (hcert.comp PolyTime.fst')
      ((PolyTime.of_unary he).comp PolyTime.fst') PolyTime.snd'
  have hassign : PolyTime fun c => W.inputAssign (base c) (H c) q₀ i₀ (u c) a₀ a₁ (cert c) (e c) :=
    PolyTime.map (g := fun c (j : ℕ) =>
        (base c + j, W.inputTerms (H c) q₀ i₀ (u c) a₀ a₁ (cert c) (e c) j))
      (((hbase.comp PolyTime.fst').add PolyTime.snd').prodMk hterm) (PolyTime.listRange hL)
  exact PolyTime.flatMap (g := fun _ a => assignOps a) (by unfold assignOps; fun_prop) hassign

end WindowMachine

end Complexity
