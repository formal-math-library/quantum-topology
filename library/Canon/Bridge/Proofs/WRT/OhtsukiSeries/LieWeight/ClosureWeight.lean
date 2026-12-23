/-
The weight system of the cross product on pairs of a diagram on strands and its closure.
-/
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.Bridge.Proofs.WRT.PerturbativePSU.ClosureWeight
import Canon.Lemmas.Jacobi.SO3Colours.Basic

/-!
# The weight of a diagram on strands and of its closure

A chord diagram on strands and the chord diagram on circles with the same Gauss code have the
same weight, the traces of the products of the matrices met along every component.

## Main results

* `Aarhus.colouredWeight_eq_of_mem_closurePairs`
-/

noncomputable section

namespace Aarhus

open Jacobi

variable {m : ℕ} {d : Fin m → ℕ} {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) ℂ}

/-- The weight on the strands is the weight on the circles of the closure. -/
theorem colouredWeight_eq_of_mem_closurePairs (hX : IsSpinFamily X)
    {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)} {Y : ChordDiagram.Space ℂ m}
    (h : (x, Y) ∈ closurePairs m) :
    colouredWeight hX _ (fun _ => Or.inl rfl) x = colouredChordWeight hX Y :=
  tensorWeight_eq_of_mem_closurePairs (J := fun s => Fin (d s)) (isStructureTensor_epsilon ℂ) hX h

end Aarhus

end
