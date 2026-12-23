import Canon.Algebra.Lie.Bialgebra.Defs

/-!
# Tangent vectors of the square of a group

## Main definitions

* `ComplementaryLemmas.tangentPair`: the value on functions of a tangent vector of `G × G` at the unit.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra

namespace ComplementaryLemmas

variable {R : Type u} [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

/-- The value on functions of the tangent vector `(X, Y)` of `G × G` at the unit. -/
def tangentPair (X Y : TangentLieAlgebra R G) :
    FunctionAlgebra R G ⊗[R] FunctionAlgebra R G →ₗ[R] R :=
  TensorProduct.lift
    ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G X) Coalgebra.counit +
      (LinearMap.mul R R).compl₁₂ Coalgebra.counit (TangentLieAlgebra.toDual R G Y))

end ComplementaryLemmas
