/-
The linear bracket is one of a transposed pair of proper maps.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose
import Canon.FieldTheory.BV.LocalLInfinity

/-!
# The transpose of the linear bracket

A differential operator on the fields and its formal transpose are a transposed pair of proper
maps, as both are differential operators on the fields.

## Main results

* `BVTheory.IsFieldOperator.isTransposePair_transpose`
* `BVTheory.LInfinityTheory.exists_isTransposePair_linear`
-/

open scoped Manifold ContDiff
open MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- An operator on the fields and its transpose are a transposed pair of proper maps. -/
theorem IsFieldOperator.isTransposePair_transpose (hμ : IsSmoothPositiveDensity n μ)
    {E : FieldBundle n M} {d : ℤ} {A : FieldOp E} (h : IsFieldOperator d A) :
    IsTransposePair μ A (BVTheory.transpose μ A) :=
  ⟨h.isProperFieldMap, (h.isFieldOperator_transpose hμ).isProperFieldMap,
    (h.isTranspose_transpose hμ).2⟩

/-- **The linear bracket has a proper transpose.** -/
theorem LInfinityTheory.exists_isTransposePair_linear (T : LInfinityTheory n M) :
    ∃ B, IsTransposePair T.density (T.bracket 1).toFieldOp B :=
  ⟨_, T.isEllipticComplex.isFieldOperator.isTransposePair_transpose T.isSmoothPositiveDensity⟩

end BVTheory
