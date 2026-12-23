import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Limits

namespace CompositionTypesWidening

open SymmetricSpectrum

/-- The instance: in the category of types, the derived composite of negation after the constant
map at `true` takes the value `false` at `false` (the other order would give `true`). -/
theorem derivedComposition_types_not_const :
    (show Bool ⟶ Bool from derivedComposition Bool Bool Bool
      (TypeCat.ofHom (fun b : Bool => !b), TypeCat.ofHom (fun _ : Bool => true))) false =
        false := rfl

/-- The instance: in the category of types, the derived composite of the constant map at `true`
after negation takes the value `true` at `false`. -/
theorem derivedComposition_types_const_not :
    (show Bool ⟶ Bool from derivedComposition Bool Bool Bool
      (TypeCat.ofHom (fun _ : Bool => true), TypeCat.ofHom (fun b : Bool => !b))) false =
        true := rfl

/-- The source's assumption fails: the category of types has no zero object (a zero object would
receive a map from a point and send a map to the empty type), whereas the stable homotopy
category has one. -/
theorem types_not_hasZeroObject : ¬ HasZeroObject Type := by
  rintro ⟨⟨Z, hZ⟩⟩
  exact ((hZ.to_ PEmpty) ((hZ.from_ PUnit) PUnit.unit)).elim

end CompositionTypesWidening
