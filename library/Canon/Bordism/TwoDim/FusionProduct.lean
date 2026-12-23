/-
The fusion product on the value of a two-dimensional topological quantum field theory on the
circle.
-/
import Canon.Bordism.TwoDim.CircleAlgebra

/-!
# The fusion product on the circle state space

Let `Z` be a two-dimensional topological quantum field theory and `E = Z(S¹)` the space that it
assigns to the circle.  The sphere with three open discs removed, with two of its boundary
circles incoming and one outgoing, is the pair of pants; the theory sends it to a linear map
`E ⊗ E → E`, and this map is a multiplication on `E`, the fusion product.

## Main definition

* `BordismB.TQFT.fusionProduct Z`: the fusion product `x × y` on `Z(S¹)`, as a bilinear map.  It
  is the product `BordismB.TQFT.circleMul Z` read as a bilinear map.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- The **fusion product** on the circle state space `E = Z(S¹)` of a two-dimensional
topological quantum field theory `Z`: the bilinear multiplication `x × y = Z_{Y₃} (x ⊗ y)`.
Here `Y₃` is the sphere with three open discs removed, two of its boundary circles incoming and
one outgoing, that is the pair of pants, and `Z_{Y₃} : E ⊗ E → E` is the linear map that the
theory assigns to it, the tensor product `E ⊗ E` being identified with the value of `Z` on two
circles by the monoidal structure of `Z`.

See more: freed-quinn-finite-gauge-group p.32
See more: freed-quinn-finite-gauge-group p.32
Convention: the two negatively oriented boundary circles of `Y₃` are taken as its incoming end, so `Z_{Y₃}` is a map out of `E ⊗ E` and no inner product is needed to read it as one; the theory is a symmetric monoidal functor to the modules over a commutative ring, the source's case being complex vector spaces. -/
def fusionProduct {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.obj circle →ₗ[k] Z.obj circle →ₗ[k] Z.obj circle :=
  TensorProduct.curry (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)).hom

end TQFT

end BordismB
