import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Limits

namespace EvaluationTypesWidening

open SymmetricSpectrum

/-- The instance: in the category of types, `ε_{Bool,Bool}` evaluates negation at `true` to
`false`. -/
theorem derivedEvaluation_types_not :
    derivedEvaluation Bool Bool (TypeCat.ofHom (fun b : Bool => !b), true) = false := rfl

/-- The instance: in the category of types, `ε_{Bool,Bool}` evaluates the constant map at `true`
to `true` at every argument, here at `false`: the evaluation reads the function, not the point. -/
theorem derivedEvaluation_types_const :
    derivedEvaluation Bool Bool (TypeCat.ofHom (fun _ : Bool => true), false) = true := rfl

/-- The source's assumption fails: the category of types has no zero object (a zero object would
receive a map from a point and send a map to the empty type), whereas the stable homotopy
category has one. -/
theorem types_not_hasZeroObject : ¬ HasZeroObject Type := by
  rintro ⟨⟨Z, hZ⟩⟩
  exact ((hZ.to_ PEmpty) ((hZ.from_ PUnit) PUnit.unit)).elim

end EvaluationTypesWidening
