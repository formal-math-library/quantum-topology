/-
Three-dimensional topological quantum field theories on extended cobordisms.
-/
import Canon.Bordism.Bend
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Extended three-dimensional topological quantum field theories

An extended cobordism from `S` to `T` is a compact oriented 3-manifold with its two ends
identified with the surfaces of `S` and `T`, and with a weight; the weight and the Lagrangian
subspaces of the surfaces are the extension data.  An extended theory gives finite-dimensional
complex vector spaces to extended surfaces and linear maps to extended cobordisms, depends only
on diffeomorphism classes, takes gluing to composition and disjoint union to tensor product, and
takes reversal of orientation to duality.

## Main definitions

* `BordismB.ExtendedSurface.reverse S`: `S` with the opposite orientation.
* `BordismB.ExtendedBordismB.evaluation S`: the bent cylinder, of weight `0`.
* `BordismB.ThreeDimExtendedTQFT V`: the theories with the state spaces `V S`.
-/

open scoped TensorProduct

noncomputable section

namespace BordismB

/-- The extended surface `-S`: the surface of `S` with the opposite orientation and the same
subspace, which is Lagrangian for the opposite intersection form. -/
def ExtendedSurface.reverse (S : ExtendedSurface) : ExtendedSurface where
  surface := S.surface.reverse
  lagrangian := S.lagrangian
  isLagrangian := S.isLagrangian.reverse

/-- The cylinder over `S` read as an extended bordism from `-S ⊔ S` to the empty surface, of
weight `0`. -/
def ExtendedBordismB.evaluation (S : ExtendedSurface) :
    ExtendedBordismB (S.reverse.sum S) ExtendedSurface.empty where
  toBordismB := (BordismB.cylinder S.surface).bendOut
  weight := 0

/-- An **extended three-dimensional topological quantum field theory** with the state spaces
`V S`, for the extended surfaces `S`.

It is a functor on the category of extended cobordisms.  In that category the objects are the
extended surfaces; a morphism is a class of extended bordisms, two of them having one class when
an orientation-preserving diffeomorphism agrees with the collars of the ends and keeps the
weight; morphisms are composed by gluing, the weights with their Maslov correction, and disjoint
union is the monoidal product.  The axioms are:

* the linear map of an extended bordism depends only on its class, gluing goes to composition
  and the cylinder to the identity;
* disjoint union goes to the tensor product and the empty surface to `ℂ`, symmetric monoidally;
* every space `V S` has finite dimension;
* reversal of orientation is duality: the linear map of the cylinder over `S`, read from
  `-S ⊔ S` to the empty surface, pairs `V (-S)` with `V S` and makes it the dual space.

See more: ohtsuki-problems-invariants p.121
Convention: of framing data admitted beside the standard p1-structure, takes Walker's and Turaev's: Lagrangians on surfaces, integer weights on 3-manifolds, Maslov-corrected on gluing, equal weights for homotopic data; on representatives; V(-S) = V(S)* is perfection of the weight-0 bent cylinder's pairing. -/
structure ThreeDimExtendedTQFT (V : ExtendedSurface → Type*) [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] extends ExtendedTQFTB V where
  /-- The state spaces have finite dimension. -/
  finiteDimensional : ∀ S : ExtendedSurface, FiniteDimensional ℂ (V S)
  /-- The bent cylinder pairs `V (-S)` perfectly with `V S`. -/
  bijective_pairing : ∀ S : ExtendedSurface, Function.Bijective (TensorProduct.curry
    (unit.toLinearMap ∘ₗ map (ExtendedBordismB.evaluation S) ∘ₗ
      (tensor S.reverse S).toLinearMap))

end BordismB
