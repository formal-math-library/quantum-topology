import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Limits Opposite

namespace FunctionSpectrumTypesWidening

open SymmetricSpectrum

/-- The instance: in the category of types, `F(Bool, −)` applied to negation sends the identity
of `Bool` to negation: its value at `true` is `false`. -/
theorem derivedFunctionSpectrum_types_map_not :
    (show Bool ⟶ Bool from ((derivedFunctionSpectrum Type).obj (op Bool)).map
      (TypeCat.ofHom fun b : Bool => !b) (𝟙 Bool)) true = false := rfl

/-- The instance: in the category of types, `F(−, Bool)` applied to the constant map at `true`
sends negation to the constant map at `false`: its value at `false` is `false`. -/
theorem derivedFunctionSpectrum_types_comap_const :
    (show Bool ⟶ Bool from ((derivedFunctionSpectrum Type).map
      (TypeCat.ofHom fun _ : Bool => true).op).app Bool (TypeCat.ofHom fun b : Bool => !b))
        false = false := rfl

/-- The instance: the adjunction `− ⊗ Bool ⊣ F(Bool, −)` in the category of types curries:
exclusive or, curried at `true`, sends `false` to `true` (symmetric: the side is not shown). -/
theorem derivedFunctionSpectrumAdjunction_types_xor :
    (show Bool ⟶ Bool from (derivedFunctionSpectrumAdjunction Bool).homEquiv Bool Bool
      (TypeCat.ofHom fun p : Bool × Bool => xor p.1 p.2) true) false = true := rfl

/-- The source's assumption fails: the category of types has no zero object (a zero object would
receive a map from a point and send a map to the empty type), whereas the stable homotopy
category has one. -/
theorem types_not_hasZeroObject : ¬ HasZeroObject Type := by
  rintro ⟨⟨Z, hZ⟩⟩
  exact ((hZ.to_ PEmpty) ((hZ.from_ PUnit) PUnit.unit)).elim

end FunctionSpectrumTypesWidening
