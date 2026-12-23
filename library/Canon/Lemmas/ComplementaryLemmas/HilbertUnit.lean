import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The complex numbers as state space

A field theory whose state spaces are all the complex numbers is called invertible. Its
identification of the state space of a disjoint union with the tensor product is the inverse of a
unitor, and does not notice an exchange of the two summands.

## Main results

* `ComplementaryLemmas.HilbertUnit.braidingEquiv_unit`: exchanging the factors does nothing to the tensor
  square of the unit object.
-/

open CategoryTheory MonoidalCategory

universe u

namespace ComplementaryLemmas.HilbertUnit

/-- Exchanging the factors does nothing to the tensor square of `ℂ`. -/
theorem braidingEquiv_unit (z : (𝟙_ Hil.{u} : Hil.{u})) :
    Hil.braidingEquiv (𝟙_ Hil.{u}) (𝟙_ Hil.{u}) ((Hil.leftUnitorEquiv (𝟙_ Hil.{u})).symm z) =
      (Hil.leftUnitorEquiv (𝟙_ Hil.{u})).symm z := by
  have h : (λ_ (𝟙_ Hil.{u})).inv ≫ (β_ (𝟙_ Hil.{u}) (𝟙_ Hil.{u})).hom = (λ_ (𝟙_ Hil.{u})).inv := by
    rw [braiding_tensorUnit_left, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      unitors_inv_equal]
  exact congrArg (fun f : (𝟙_ Hil.{u} : Hil.{u}) ⟶ 𝟙_ Hil.{u} ⊗ 𝟙_ Hil.{u} => f z) h

end ComplementaryLemmas.HilbertUnit
