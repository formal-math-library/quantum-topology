import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike

/-!
# The integral of a q-tangle is group-like

For a series `Φ` whose coproduct is its square, the composite value of a q-tangle diagram, the
series `ν` and the composite with powers of `ν` on the components have this property: the values
of the levels are exponentials of chords and cabled copies of `Φ` or of its inverse.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.isComulSquare_compositeValue`.
* `FiniteTypeFoundations.isComulSquare_nu`.
* `FiniteTypeFoundations.QTangleDecomposition.isComulSquare_withNu`.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (IsComulSquare)

noncomputable section

namespace FiniteTypeFoundations

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
  (hΦ : IsComulSquare R Φ)
include h0 hΦ

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] (D : QTangleDecomposition X)

/-- **The composite value of a q-tangle diagram has coproduct equal to its square.** -/
theorem isComulSquare_compositeValue : IsComulSquare R (D.compositeValue Φ) := by
  refine (IsComulSquare.list_prod fun Z hZ => ?_).glue _ _
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hZ
  exact (Kontsevich.ParenthesizedDiagram.isComulSquare_value h0 hΦ _).pull _

end QTangleDecomposition

/-- The series `ν` has coproduct equal to its square. -/
theorem isComulSquare_nu : IsComulSquare R (nu Φ) :=
  have hu := GradedCompletion.isUnit_of_component_zero_eq_one _
    (QTangleDecomposition.zigzag.component_zero_compositeValue Φ h0)
  (QTangleDecomposition.isComulSquare_compositeValue h0 hΦ _).of_mul_eq_one
    (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)

/-- **The composite with powers of `ν` on the components has coproduct equal to its square.** -/
theorem QTangleDecomposition.isComulSquare_withNu {X : Type} [DecidableEq X] [Fintype X]
    (D : QTangleDecomposition X) (n : X → ℕ) : IsComulSquare R (D.withNu Φ n) := by
  refine (IsComulSquare.list_prod fun Z hZ => ?_).mul (D.isComulSquare_compositeValue h0 hΦ)
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hZ
  refine IsComulSquare.pull ?_ _
  rw [← List.prod_replicate]
  exact IsComulSquare.list_prod fun W hW =>
    List.eq_of_mem_replicate hW ▸ isComulSquare_nu h0 hΦ

end FiniteTypeFoundations

end
