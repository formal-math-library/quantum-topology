/-
The adjoint representation of a group with regular functions.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.RepresentationTheory.Lie.RegularFunctions
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The adjoint representation

An affine group `K`, given by its regular functions, acts on its Lie algebra by Lie automorphisms.
The values `ξ(f)` of the point derivations at a regular function are differentiable along this
action, and the derivative in the direction `η` is `ad η`.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.points`: the elements of `K` as points of the coordinate ring.
* `ComplementaryLemmas.RegularFunctions.adjoint`: the adjoint representation.

## Main results

* `ComplementaryLemmas.RegularFunctions.hasDerivative_adjoint`: its derivative.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k K : Type*} [Field k] [Group K] (S : RegularFunctions k K)

/-- The elements of the group as points of its coordinate ring. -/
def points : K →* WithConv (S.Ring →ₐ[k] k) where
  toFun x := toConv (S.eval x)
  map_one' := rfl
  map_mul' x y := ofConv_injective (AlgHom.ext fun f ↦ by
    rw [AlgHom.convMul_apply, ofConv_toConv, ← eval₂_comul]
    rfl)

/-- The adjoint representation of the group on its Lie algebra. -/
def adjoint : Representation k K (PointDerivation k S.Ring) :=
  (lieAdjointRepresentation k S.Ring).comp S.points

/-- The values of the adjoint representation. -/
theorem adjoint_apply (x : K) (ξ : PointDerivation k S.Ring) :
    S.adjoint x ξ = PointDerivation.adjoint (S.eval x) ξ :=
  rfl

/-- **The derivative of the adjoint representation**: it is `ad` along the values at a regular
function. -/
theorem hasDerivative_adjoint (f : S.Ring) :
    S.HasDerivative S.adjoint (fun ξ ↦ LieAlgebra.ad k (PointDerivation k S.Ring) ξ)
      ((PointDerivation.toForm k S.Ring).flip f) := fun η ↦
  ⟨adjointCoefficient η f, fun x ↦ apply_adjointCoefficient (S.eval x) η f,
    fun ξ ↦ pointDerivation_tmul_conjugationCoaction ξ η f⟩

end ComplementaryLemmas.RegularFunctions
