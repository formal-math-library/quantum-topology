/-
Normal homomorphisms as linear maps.
-/
import Canon.ConformalNet.Defect

/-!
# Normal homomorphisms as linear maps

A normal homomorphism of von Neumann algebras is an oriented homomorphism that preserves the
orientation. The maps of nets and defects are linear, so composites with them are formed in this
way.

## Main definitions

* `ConformalNet.homLinear`: the linear map of a normal homomorphism.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {M N P : VonNeumannAlgCat.{0}}

/-- The linear map of a normal homomorphism. -/
def homLinear (φ : NormalStarAlgHom M.alg N.alg) : M.Elements →ₗ[ℂ] N.Elements :=
  φ.toStarAlgHom.toAlgHom.toLinearMap

/-- The linear map takes the values of the homomorphism. -/
theorem homLinear_apply (φ : NormalStarAlgHom M.alg N.alg) (x : M.Elements) :
    homLinear φ x = φ x := rfl

/-- A normal homomorphism preserves the orientation. -/
theorem isOrientedHom_homLinear (φ : NormalStarAlgHom M.alg N.alg) :
    IsOrientedHom True (homLinear φ) :=
  ⟨_root_.map_one φ.toStarAlgHom, fun x => StarHomClass.map_star φ.toStarAlgHom x,
    fun _ x y => _root_.map_mul φ.toStarAlgHom x y, fun h => absurd True.intro h, φ.isNormal⟩

/-- The linear map of a composite. -/
theorem homLinear_comp (ψ : NormalStarAlgHom N.alg P.alg) (φ : NormalStarAlgHom M.alg N.alg) :
    homLinear (ψ.comp φ) = homLinear ψ ∘ₗ homLinear φ :=
  LinearMap.ext fun _ => rfl

end ConformalNet

end
