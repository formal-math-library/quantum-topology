import Canon.Algebra.CircuitAlgebra.Directed
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.BigOperators

namespace DirectedCircuitAlgebra.Widening

/-- The product model over `ℚ`: every circuit module is `ℚ` and a diagram multiplies its inputs. -/
def rationalProduct : LinearDirectedCircuitAlgebra.{0} ℚ where
  C _ := ℚ
  act D := MultilinearMap.mkPiAlgebra ℚ _ ℚ
  act_id t x := by
    show MultilinearMap.mkPiAlgebra ℚ (Fin 1) ℚ (fun _ => x) = x
    rw [MultilinearMap.mkPiAlgebra_apply]
    simp
  act_comp := by
    intro ι _ ins out D κ _ ins' Ds x
    show MultilinearMap.mkPiAlgebra ℚ (Σ j, κ j) ℚ x = MultilinearMap.mkPiAlgebra ℚ ι ℚ
      (fun j => MultilinearMap.mkPiAlgebra ℚ (κ j) ℚ (fun i => x ⟨j, i⟩))
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_sigma x
  act_reindex := by
    intro ι ι' _ _ ins out e D x
    show MultilinearMap.mkPiAlgebra ℚ ι' ℚ (fun i' => x (e.symm i')) =
      MultilinearMap.mkPiAlgebra ℚ ι ℚ x
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

end DirectedCircuitAlgebra.Widening
