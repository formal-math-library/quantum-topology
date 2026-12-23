/-
The degree of the reversal of the strands around one red strand.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# The shift of the reversal

The diagram that takes a red strand from the left of black strands to their right and reverses
these has as degree the pairing of their colours with the label minus that of each two of them.

## Main definitions

* `FloerLinks.Webster.OneRed.reversalShift`: this degree.
-/

noncomputable section

universe u

namespace FloerLinks.Webster.OneRed

open Canon

variable {I : Type u} (D : CartanDatum I) (lam : Fin 1 → I → ℕ)

/-- The degree of the diagram that takes the red strand past the black strands and reverses
them. -/
def reversalShift : List I → ℤ
  | [] => 0
  | j :: l => reversalShift l + (D.d j * lam 0 j - (l.map (D.dot j)).sum)

/-- One more strand on the right. -/
theorem reversalShift_append_singleton (l : List I) (j : I) :
    reversalShift D lam (l ++ [j]) =
      reversalShift D lam l + (D.d j * lam 0 j - (l.map (D.dot j)).sum) := by
  induction l with
  | nil => simp [reversalShift]
  | cons i l ih =>
    simp [reversalShift, ih, D.dot_comm j i]
    ring

/-- The shift depends only on the colours. -/
theorem reversalShift_perm {l l' : List I} (h : l.Perm l') :
    reversalShift D lam l = reversalShift D lam l' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [reversalShift, ih, (h.map (D.dot x)).sum_eq]
  | swap x y l =>
    simp [reversalShift, D.dot_comm x y]
    ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The step of the shift is the weight of the strand to the right of the others. -/
theorem mul_strandWeight_eq (l : List I) (j : I) :
    D.d j * QuantumGroup.HighestWeightTensor.strandWeight D lam (none :: l.map some) j =
      D.d j * lam 0 j - (l.map (D.dot j)).sum := by
  rw [show (l.map (D.dot j)).sum = D.d j * (l.map (D.a j)).sum from
    List.sum_map_mul_left l (D.a j) (D.d j : ℤ)]
  simp [QuantumGroup.HighestWeightTensor.strandWeight, QuantumGroup.HighestWeightTensor.redStrands,
    QuantumGroup.HighestWeightTensor.factorValue, mul_sub, Function.comp_def]

end FloerLinks.Webster.OneRed

end
