import Canon.AlgebraicTopology.Spectrum.Symmetric.DerivedSmashProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

open CategoryTheory MonoidalCategory Limits

namespace SuspSmashTypesWidening

open SymmetricSpectrum

/-- The instance: in the category of types with `Σ = Bool × −`, `κ` reassociates
`((s, a), y) ↦ (s, (a, y))`, here at `((true, false), true)`. -/
theorem suspSmashIso_types_hom :
    (suspSmashIso (Iso.refl (tensorLeft Bool)) Bool Bool).hom ((true, false), true) =
      (true, (false, true)) := rfl

/-- The instance: the inverse of `κ` in the category of types, at `(true, (false, true))`. -/
theorem suspSmashIso_types_inv :
    (suspSmashIso (Iso.refl (tensorLeft Bool)) Bool Bool).inv (true, (false, true)) =
      ((true, false), true) := rfl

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

end SuspSmashTypesWidening
