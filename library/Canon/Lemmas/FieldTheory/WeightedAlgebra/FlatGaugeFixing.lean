/-
The gauge fixings of the theory of a weighted algebra are flat.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Flat
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing

/-!
# The gauge fixings of weighted algebras are flat

## Main results

* `BVTheory.WeightedAlgebra.Contractions.isFlat_gaugeFixing`
-/

open FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.WeightedAlgebra.Contractions

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (K : A.Contractions)

/-- The gauge fixing of the theory of a weighted algebra is flat. -/
theorem isFlat_gaugeFixing : K.gaugeFixing.IsFlat where
  density_eq := rfl
  proj_eq _ := rfl
  coevaluation_eq _ := rfl
  exists_differential_eq := ⟨A.genMul, fun u _ => congrFun A.toFieldOp_bracket u⟩
  exists_op_eq := ⟨_, fun _ _ => rfl⟩
  laplacian_eq _ hu := K.laplacian_gaugeFixing hu

end BVTheory.WeightedAlgebra.Contractions
