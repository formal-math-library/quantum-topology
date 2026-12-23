/-
Normal homomorphisms as maps of elements.
-/
import Canon.ConformalNet.Defect

/-!
# Normal homomorphisms as maps of elements

A normal homomorphism of von Neumann algebras is a map of their elements. Statements made with this
map are free of the instances of the algebras of operators.

## Main definitions and results

* `ConformalNet.elementMap`: the map of the elements.
* `ConformalNet.exists_isOrientedHom_eq`: it is linear and preserves the orientation.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {M N : VonNeumannAlgCat.{0}}

/-- A normal homomorphism as a map of the elements. -/
def elementMap (φ : NormalStarAlgHom M.alg N.alg) (x : M.Elements) : N.Elements := φ x

/-- A normal homomorphism is a linear map that preserves the orientation. -/
theorem exists_isOrientedHom_eq (φ : NormalStarAlgHom M.alg N.alg) :
    ∃ f : M.Elements →ₗ[ℂ] N.Elements, IsOrientedHom True f ∧ ∀ x, elementMap φ x = f x :=
  ⟨{  toFun := elementMap φ
      map_add' := φ.toStarAlgHom.toAlgHom.toLinearMap.map_add'
      map_smul' := φ.toStarAlgHom.toAlgHom.toLinearMap.map_smul' },
    ⟨_root_.map_one φ.toStarAlgHom, fun x => StarHomClass.map_star φ.toStarAlgHom x,
      fun _ x y => _root_.map_mul φ.toStarAlgHom x y, fun h => absurd True.intro h, φ.isNormal⟩,
    fun _ => rfl⟩

end ConformalNet
