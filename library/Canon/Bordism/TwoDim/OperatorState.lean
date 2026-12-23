/-
The operator-state correspondence of a two-dimensional topological quantum field theory.
-/
import Canon.Bordism.TwoDim.CircleAlgebra

/-!
# The operator-state correspondence

Let `Z` be a two-dimensional topological quantum field theory and `H = Z(S¹)` the space of
states that it assigns to the circle.  The pair of pants gives a linear map `C : H ⊗ H → H`, so
every state `φ` acts on `H` by `φ' ↦ C (φ ⊗ φ')`.  Sending a state to this operator is a linear
map from `H` to the endomorphisms of `H`, the operator-state correspondence.

## Main definition

* `BordismB.TQFT.operatorStateCorrespondence Z`: the linear map `g : Z(S¹) → End (Z(S¹))`.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- The **operator-state correspondence** of a two-dimensional topological quantum field theory
`Z` with space of states `H = Z(S¹)`: the linear map `g : H → End H` that sends a state `φ` to
the operator `φ̂` on `H` with `φ̂ (φ') = C (φ ⊗ φ')`.  Here `C : H ⊗ H → H` is the linear map
that the theory assigns to the pair of pants, the sphere with three open discs removed, two of
its boundary circles incoming and one outgoing, the tensor product `H ⊗ H` being identified
with the value of `Z` on two circles by the monoidal structure of `Z`.

See more: lazaroiu-open-closed-tft-2d p.10
See more: lazaroiu-open-closed-tft-2d p.11
Convention: the theory is a symmetric monoidal functor on the bordism category with values in the modules over a commutative ring, the source's case being the complex vector spaces; the state `φ` enters at the first incoming circle of the pair of pants and the state `φ'` on which its operator acts at the second. -/
def operatorStateCorrespondence {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    Z.obj circle →ₗ[k] Module.End k (Z.obj circle) :=
  TensorProduct.curry Z.circleMul

end TQFT

end BordismB
