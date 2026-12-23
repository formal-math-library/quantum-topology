import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.SetTheory.Cardinal.Finite

open CategoryTheory Limits MonoidalCategory

namespace FamilyPair.Widening.ConcentratedHomologyInTypes

/-- In `Type` with `π₀ = 𝟭`, `E[𝒞', 𝒞]₀(Bool) = (c × E) × Bool` for `c = Fin 3`, `E = Bool` has
`12` elements. -/
theorem card_concentratedHomology_types :
    Nat.card ((GSpectrum.concentratedHomology (Fin 3) Bool (fun _ => 𝟭 (Type)) 0).obj Bool) =
      12 := by
  change Nat.card ((Fin 3 × Bool) × Bool) = 12
  simp

/-- In `Type` with `π₀ = 𝟭`, `E₀[𝒞', 𝒞](Bool) = E × (c × Bool)` for `c = Fin 3`, `E = Bool` has
`12` elements. -/
theorem card_homologyConcentrated_types :
    Nat.card ((GSpectrum.homologyConcentrated (Fin 3) Bool (fun _ => 𝟭 (Type)) 0).obj Bool) =
      12 := by
  change Nat.card (Bool × (Fin 3 × Bool)) = 12
  simp

/-- `Type` has no zero object: a zero object would receive a map from the point, so have an
element, at which the two constant maps to `Bool` would agree. The category of `G`-spectra that the
source assumes (its homotopy category, stable) has one; so `Type` is not such a category. -/
theorem not_hasZeroObject_types : ¬ HasZeroObject (Type) := by
  intro h
  obtain ⟨Z, hZ⟩ := h.zero
  have z : Z := TypeCat.homEquiv (hZ.from_ PUnit) PUnit.unit
  have := congrArg (fun f : Z ⟶ Bool => TypeCat.homEquiv f z)
    (hZ.eq_of_src (TypeCat.ofHom fun _ => true) (TypeCat.ofHom fun _ => false))
  change true = false at this
  exact Bool.false_ne_true this.symm

end FamilyPair.Widening.ConcentratedHomologyInTypes
