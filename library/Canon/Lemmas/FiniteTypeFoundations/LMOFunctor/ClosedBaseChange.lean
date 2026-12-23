import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Kontsevich.Combinatorial.BaseChange
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike

/-!
# The integral of a q-tangle diagram and extension of the coefficients

The composite value of a diagram and the series `ν` are made by operations that commute with an
extension of the coefficients.

## Main results

* `FiniteTypeFoundations.isComulSquare_baseChange`.
* `FiniteTypeFoundations.baseChange_withNu`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

noncomputable section

namespace FiniteTypeFoundations

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  {X : Type} [DecidableEq X] (φ : R →+* S) {Φ : CompletedChordAlgebra R (Fin 3)}

/-- A group-like series over `ℚ` has an image whose coproduct is its square. -/
theorem isComulSquare_baseChange {Ψ : CompletedChordAlgebra ℚ (Fin 3)} (hG : IsGroupLike Ψ) :
    IsComulSquare S (CompletedChordAlgebra.baseChange (algebraMap ℚ S) Ψ) := fun d => by
  rw [CompletedChordAlgebra.component_baseChange, comul_baseChange,
    hG.comul_component d, map_sum]
  simp only [tensorBaseChange_tmul, CompletedChordAlgebra.component_baseChange]

/-- The composite value commutes with the extension. -/
theorem baseChange_compositeValue (D : QTangleDecomposition X)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    CompletedChordAlgebra.baseChange φ (D.compositeValue Φ) =
      D.compositeValue (CompletedChordAlgebra.baseChange φ Φ) := by
  rw [QTangleDecomposition.compositeValue, CompletedChordAlgebra.baseChange_glue, map_list_prod,
    List.map_ofFn, QTangleDecomposition.compositeValue]
  congr 3
  funext j
  simp only [Function.comp_apply, QTangleDecomposition.levelValue,
    CompletedChordAlgebra.baseChange_pull,
    Kontsevich.ParenthesizedDiagram.baseChange_value φ h0]

/-- The series `ν` commutes with the extension. -/
theorem baseChange_nu (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    CompletedChordAlgebra.baseChange φ (nu Φ) = nu (CompletedChordAlgebra.baseChange φ Φ) := by
  have h := congrArg (CompletedChordAlgebra.baseChange φ) (QTangleDecomposition.nu_mul_zigzag Φ h0)
  rw [map_mul, map_one, baseChange_compositeValue φ QTangleDecomposition.zigzag h0] at h
  have h0' : component (ChordAlgebra.degreePart S (Fin 3)) 0
      (CompletedChordAlgebra.baseChange φ Φ) = 1 := by
    rw [CompletedChordAlgebra.component_baseChange, h0, map_one]
  exact left_inv_eq_right_inv h (Ring.mul_inverse_cancel _
    (isUnit_of_component_zero_eq_one _
      (QTangleDecomposition.component_zero_compositeValue QTangleDecomposition.zigzag _ h0')))

/-- **The value with powers of `ν` commutes with the extension.** -/
theorem baseChange_withNu [Fintype X] (D : QTangleDecomposition X)
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) (n : X → ℕ) :
    CompletedChordAlgebra.baseChange φ (D.withNu Φ n) =
      D.withNu (CompletedChordAlgebra.baseChange φ Φ) n := by
  rw [QTangleDecomposition.withNu, map_mul, map_list_prod, List.map_map,
    baseChange_compositeValue φ D h0, QTangleDecomposition.withNu]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, QTangleDecomposition.onComponent,
    CompletedChordAlgebra.baseChange_pull, map_pow, baseChange_nu φ h0]

end FiniteTypeFoundations

end
