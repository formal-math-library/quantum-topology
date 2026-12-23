/-
The four structure maps that a two-dimensional topological quantum field theory induces on its
value on the circle.
-/
import Canon.Bordism.TQFT
import Canon.Bordism.TwoDim
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The structure maps on the value of a two-dimensional theory on the circle

A two-dimensional topological quantum field theory `Z` with values in `k`-modules gives four
linear maps on the module `A = Z(S¹)`: the images of the pair of pants `BordismB.pants`, the disc
`BordismB.disc` and their reverses `BordismB.copants` and `BordismB.cap`, read through the identifications
`Z(S¹ ⊔ S¹) ≅ A ⊗ A` and `Z(∅) ≅ k` which belong to `Z`.

## Main definitions

* `BordismB.TQFT.circleMul Z : A ⊗ A → A`, from the pair of pants;
* `BordismB.TQFT.circleUnit Z : k → A`, from the disc;
* `BordismB.TQFT.circleComul Z : A → A ⊗ A`, from the reversed pair of pants;
* `BordismB.TQFT.circleCounit Z : A → k`, from the reversed disc.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The product `μ : Z(S¹) ⊗ Z(S¹) → Z(S¹)` which a two-dimensional theory `Z` induces on its
value on the circle: the image under `Z` of the pair of pants, a bordism from two circles to
one, preceded by the identification of `Z(S¹) ⊗ Z(S¹)` with `Z(S¹ ⊔ S¹)` which belongs to `Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.28 -/
def circleMul : Z.obj circle ⊗[k] Z.obj circle →ₗ[k] Z.obj circle :=
  (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)).hom

/-- The unit `η : k → Z(S¹)` which a two-dimensional theory `Z` induces on its value on the
circle: the image under `Z` of the disc, a bordism from the empty manifold to the circle,
preceded by the identification of `k` with `Z(∅)` which belongs to `Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.28 -/
def circleUnit : k →ₗ[k] Z.obj circle :=
  (ε Z.toFunctor ≫ Z.map (Hom.mk disc)).hom

/-- The coproduct `Δ : Z(S¹) → Z(S¹) ⊗ Z(S¹)` which a two-dimensional theory `Z` induces on its
value on the circle: the image under `Z` of the reversed pair of pants, a bordism from one
circle to two, followed by the identification of `Z(S¹ ⊔ S¹)` with `Z(S¹) ⊗ Z(S¹)` which
belongs to `Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.28 -/
def circleComul : Z.obj circle →ₗ[k] Z.obj circle ⊗[k] Z.obj circle :=
  (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle).hom

/-- The counit `ε : Z(S¹) → k` which a two-dimensional theory `Z` induces on its value on the
circle: the image under `Z` of the reversed disc, a bordism from the circle to the empty
manifold, followed by the identification of `Z(∅)` with `k` which belongs to `Z`.

See more: carqueville-runkel-introductory-lectures-tqft p.28 -/
def circleCounit : Z.obj circle →ₗ[k] k :=
  (Z.map (Hom.mk cap) ≫ η Z.toFunctor).hom

end TQFT

end BordismB
