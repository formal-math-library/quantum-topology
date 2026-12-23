import Canon.Lemmas.Complexity.Window.InputRowPolyTime
import Canon.Lemmas.Complexity.Window.TableauPolyTime
import Canon.Lemmas.Complexity.Window.Verifier

/-!
# The program of a run of a window machine is written in polynomial time

The program `Complexity.WindowMachine.verifierOps` and, in unary, its wire of the answer
`Complexity.WindowMachine.verifierOut` are computed in polynomial time, in the typed layer
`Complexity.PolyTime`, from the constant letters of the input and the numbers of certificate
wires and of steps in unary.
-/

namespace Complexity

namespace WindowMachine

open Quantum.Wire

variable (W : WindowMachine) {γ : Type} [PCode γ]

/-- The number of cells of a stack in the tableau of a run is computed in unary in polynomial
time. -/
theorem polyTime_verifierHeight {n e T : γ → ℕ} (hn : PolyTime fun c => List.replicate (n c) ())
    (he : PolyTime fun c => List.replicate (e c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => List.replicate (W.verifierHeight (n c) (e c) (T c)) () := by
  have hT1 : PolyTime fun c => List.replicate (T c + 1) () :=
    (hT.append (polyTime_const (List.replicate 1 ()))).congr fun c =>
      List.replicate_append_replicate
  have hmul : PolyTime fun c => List.replicate ((T c + 1) * W.window) () :=
    hT1.unaryMul (polyTime_const (List.replicate W.window ()))
  refine (((hn.append he).append hmul).append (polyTime_const (List.replicate 1 ()))).congr
    fun c => ?_
  rw [List.replicate_append_replicate, List.replicate_append_replicate,
    List.replicate_append_replicate, verifierHeight]

/-- The number of wires of a layer of the tableau is computed in unary in polynomial time from
the number of cells of a stack in unary. -/
theorem polyTime_unary_layerSize {H : γ → ℕ} (hH : PolyTime fun c => List.replicate (H c) ()) :
    PolyTime fun c => List.replicate (W.layerSize (H c)) () :=
  ((polyTime_const (List.replicate W.numStates ())).append
    (((polyTime_const (List.replicate W.numStacks ())).unaryMul hH).unaryMul
      (polyTime_const (List.replicate W.numSymbols ())))).congr fun c => by
    rw [List.replicate_append_replicate, layerSize]

/-- The wire of the answer of the program of a run is computed in unary in polynomial time. -/
theorem polyTime_verifierOut {n e T : γ → ℕ} (hn : PolyTime fun c => List.replicate (n c) ())
    (he : PolyTime fun c => List.replicate (e c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => List.replicate (W.verifierOut (n c) (e c) (T c)) () := by
  have hH := W.polyTime_verifierHeight hn he hT
  have hstride : PolyTime fun c =>
      List.replicate (W.stride (W.verifierHeight (n c) (e c) (T c))) () :=
    (W.polyTime_stride.comp hH).congr fun c => by rw [List.length_replicate]
  refine (((he.append (polyTime_const (List.replicate 1 ()))).append
    ((hT.unaryMul hstride).append (W.polyTime_unary_layerSize hH))).congr fun c => ?_)
  rw [List.replicate_append_replicate, List.replicate_append_replicate,
    List.replicate_append_replicate, verifierOut, tableauSize]

/-- **The program of a run is written in polynomial time** from the constant letters of the
input and the numbers of certificate wires and of steps in unary. -/
theorem polyTime_verifierOps (q₀ i₀ i₁ a₀ a₁ b : ℕ) {u : γ → List ℕ} {e T : γ → ℕ}
    (hu : PolyTime u) (he : PolyTime fun c => List.replicate (e c) ())
    (hT : PolyTime fun c => List.replicate (T c) ()) :
    PolyTime fun c => W.verifierOps q₀ i₀ i₁ a₀ a₁ b (u c) (e c) (T c) := by
  have hH := W.polyTime_verifierHeight hu.length he hT
  have hbase : PolyTime fun c => e c + 1 := (PolyTime.of_unary he).add (polyTime_const 1)
  have hHn : PolyTime fun c => W.verifierHeight (u c).length (e c) (T c) := PolyTime.of_unary hH
  have hstride : PolyTime fun c => W.stride (W.verifierHeight (u c).length (e c) (T c)) :=
    PolyTime.of_unary ((W.polyTime_stride.comp hH).congr fun c => by rw [List.length_replicate])
  have hout : PolyTime fun c => W.verifierOut (u c).length (e c) (T c) :=
    PolyTime.of_unary (W.polyTime_verifierOut hu.length he hT)
  have hcell : PolyTime fun c =>
      W.cellWire (e c + 1) (W.verifierHeight (u c).length (e c) (T c)) (T c) i₁ 0 b :=
    ((((hbase.add ((PolyTime.of_unary hT).mul hstride)).add (polyTime_const W.numStates)).add
      ((((polyTime_const i₁).mul hHn).add (polyTime_const 0)).mul
        (polyTime_const W.numSymbols))).add (polyTime_const b))
  exact ((polyTime_inputOps W q₀ i₀ a₀ a₁ hbase hH hu (polyTime_const 1) he).append
    (W.polyTime_tableauOps hbase hH hT)).append
      ((hcell.cons (hout.cons (polyTime_const []))).cons (polyTime_const []))

end WindowMachine

end Complexity
