/-
Part of the Canon library: counting the tensors of chord diagrams by their numbers of chords.
-/
import Canon.Lemmas.ChordDiagram.OrderCount
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Counting the tensors of two chord diagrams

The linear functional `ChordDiagram.Space.orderCountTensor` on the tensor square of the space of
chord diagrams that is one on the tensor of a diagram with `p` chords and a diagram with `q`
chords and zero on the tensors of diagrams with other numbers of chords. It tells elements of
the tensor square apart.
-/

noncomputable section

open scoped TensorProduct

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The linear functional on the tensor square of the space of chord diagrams on `k` circles
that counts the tensors of a diagram with `p` chords and a diagram with `q` chords. -/
def Space.orderCountTensor (k p q : ℕ) : Space R k ⊗[R] Space R k →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (Space.orderCount R k p) (Space.orderCount R k q)

/-- The value of the counting functional at the tensor of the classes of two diagrams. -/
theorem Space.orderCountTensor_of_tmul_of (p q : ℕ) (D E : OnCircles k) :
    Space.orderCountTensor R k p q (Space.of R D ⊗ₜ[R] Space.of R E)
      = if D.order = p ∧ E.order = q then 1 else 0 := by
  rw [Space.orderCountTensor, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, Space.orderCount_of, Space.orderCount_of]
  by_cases hD : D.order = p <;> by_cases hE : E.order = q <;> simp [hD, hE]

/-- The value of the counting functional at the tensor of the classes of two Gauss codes. -/
theorem Space.orderCountTensor_ofWords_tmul_ofWords (p q : ℕ) {v w : Fin k → List ℕ}
    (hv : IsCode v) (hw : IsCode w) :
    Space.orderCountTensor R k p q (Space.ofWords R v ⊗ₜ[R] Space.ofWords R w)
      = if (flat v).length / 2 = p ∧ (flat w).length / 2 = q then 1 else 0 := by
  rw [Space.ofWords_of_isCode R hv, Space.ofWords_of_isCode R hw,
    Space.orderCountTensor_of_tmul_of, OnCircles.order_mk, OnCircles.order_mk, length_flat,
    length_flat]

end ChordDiagram

end
