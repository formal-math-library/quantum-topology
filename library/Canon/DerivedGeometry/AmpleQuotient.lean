import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.QuotientStack
import Mathlib.RingTheory.FiniteType

/-!
# Quotient stacks with an ample linearisation

## Main definitions

* `DerivedGeometry.Prestack.IsAmpleQuotientStack k H X Z`: `Z` is the quotient stack of `X` by an
  action of the affine algebraic group `Spec H` that has an ample linearised line bundle.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The prestack `Z` is the étale quotient stack `X/G` of some action on `X` of the affine algebraic
group `G = Spec H` that has a linearised line bundle which is ample on the classical truncation:
`H` is of finite type over `k`, some projection `q : X ⟶ Z` exhibits `Z` as the quotient stack and
some sheaf on `Z` is an ample linearisation along `q`.  As the bundle on `X` is the pullback of one
on `Z`, it is linearised: an ample bundle on `X` that the action does not lift to does not count.

See more: ben-zvi-francis-nadler-integral-transforms p.24
Convention: the action, the projection and the bundle are quantified existentially, so every action with such a bundle gives an instance; `X`, in the source a quasi-projective derived scheme with a linear action, is any prestack with such a bundle; `k` is any commutative ring containing `ℚ`; `X` is not asked to be of finite type: theorems that need a derived scheme say so. -/
def IsAmpleQuotientStack (H : Type u) [CommRing H] [HopfAlgebra k H] (X Z : Prestack k) : Prop :=
  Algebra.FiniteType k H ∧ ∃ q : X ⟶ Z, IsQuotientStack k H q ∧
    ∃ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsAmpleLinearisation q L

end DerivedGeometry.Prestack
