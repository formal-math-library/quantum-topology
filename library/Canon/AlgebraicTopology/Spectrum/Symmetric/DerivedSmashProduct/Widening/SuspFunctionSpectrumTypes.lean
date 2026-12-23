import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Limits

namespace SuspFunctionSpectrumTypesWidening

open SymmetricSpectrum

/-- The instance: in the category of types with `Σ = Bool × −`, `ψ` sends `(true, not)` to the
map `y ↦ (true, not y)`, whose value at `true` is `(true, false)`. -/
theorem suspFunctionSpectrumHom_types_not :
    (show Bool ⟶ Bool ⊗ Bool from suspFunctionSpectrumHom (Iso.refl (tensorLeft Bool)) Bool Bool
      (true, TypeCat.ofHom fun b : Bool => !b)) true = (true, false) := rfl

/-- The instance: `ψ` keeps the circle coordinate: `(false, not)` goes to `y ↦ (false, not y)`,
whose value at `false` is `(false, true)`. -/
theorem suspFunctionSpectrumHom_types_not_false :
    (show Bool ⟶ Bool ⊗ Bool from suspFunctionSpectrumHom (Iso.refl (tensorLeft Bool)) Bool Bool
      (false, TypeCat.ofHom fun b : Bool => !b)) false = (false, true) := rfl

/-- The source's assumption fails: the category of types has no zero object (a zero object would
receive a map from a point and send a map to the empty type), whereas the stable homotopy
category has one. -/
theorem types_not_hasZeroObject : ¬ HasZeroObject Type := by
  rintro ⟨⟨Z, hZ⟩⟩
  exact ((hZ.to_ PEmpty) ((hZ.from_ PUnit) PUnit.unit)).elim

/-- The source's assumption fails: here `S = Bool` is not invertible for `⊗`: no type `X` has
`Bool × X` isomorphic to the unit (a point), so `Σ = Bool × −` is not an equivalence, whereas the
suspension of the stable homotopy category is one. -/
theorem bool_tensor_not_iso_unit (X : Type) : IsEmpty ((tensorLeft Bool).obj X ≅ 𝟙_ Type) := by
  refine ⟨fun i => ?_⟩
  let x : X := (i.toEquiv.symm PUnit.unit).2
  have h : ((true, x) : Bool × X) = (false, x) := i.toEquiv.injective rfl
  exact Bool.noConfusion (congrArg Prod.fst h)

end SuspFunctionSpectrumTypesWidening
