/-
The distinguished group-like elements of a finite-dimensional Hopf algebra and of its dual, read
off the Drinfeld double.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Hopf.DualHopfAlgebra
import Canon.Hopf.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Distinguished group-like elements

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with Drinfeld double `D(H)` and
its canonical R-matrix. The Drinfeld element `u` of `D(H)` is invertible, and `g = u⁻¹ S(u)` is a
group-like element of `D(H)`. It is a product `g = a α⁻¹` of a group-like element `a` of `H` and
of the inverse of a group-like element `α` of the dual of `H`: the distinguished group-like
elements of `H` and of the dual with the opposite coproduct.

## Main definitions

* `Hopf.DrinfeldDouble.drinfeldGroupLike k H`: the element `g = u⁻¹ S(u)` of the double.
* `Hopf.IsDistinguishedGroupLikePair k H a α`: `a` and `α` are the distinguished group-like
  elements of `H` and of its dual.
-/

namespace Hopf

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The element `g = u⁻¹ S(u)` of the Drinfeld double `D(H)` of a finite-dimensional Hopf algebra
`H`: here `u` is the Drinfeld element of the canonical R-matrix of `D(H)` and `S` is the antipode
of `D(H)`. The Drinfeld element is invertible, and `Ring.inverse` is its inverse. -/
noncomputable def DrinfeldDouble.drinfeldGroupLike : DrinfeldDouble k H :=
  Ring.inverse (drinfeldElement k (DrinfeldDouble.rMatrix k H)) *
    HopfAlgebra.antipode k (drinfeldElement k (DrinfeldDouble.rMatrix k H))

/-- The *distinguished group-like elements* of a finite-dimensional Hopf algebra `H` over a field
`k` and of its dual: `IsDistinguishedGroupLikePair k H a α` says that `a` is a group-like element
of `H`, that `α` is a group-like element of the dual Hopf algebra `H*`, and that the element
`g = u⁻¹ S(u)` of the Drinfeld double `D(H)`, where `u` is the Drinfeld element of the canonical
R-matrix of `D(H)` and `S` the antipode of `D(H)`, is the product `a α⁻¹` in `D(H)` of `a` and
of the inverse of `α` in `H*`. Then `a` is the distinguished group-like element of `H`, and `α`
is the distinguished group-like element of `H*` with the opposite coproduct.

See more: egno-tensor-categories p.232
See more: egno-tensor-categories p.216
Convention: the source's tensor `a ⊗ α⁻¹` in `D(H) = H ⊗ H*` is the product of `a` and `α⁻¹` in the double, here `inr a * inl α⁻¹`; the double `Hopf.DrinfeldDouble k H` is carried by `H* ⊗ H`, on which `f ⊗ h` is the product of the form `f` and the element `h`. The inverse of `α` for the convolution product of `H*` is `Ring.inverse α`; a group-like element is invertible. The group-like elements of `H*` and of `H*` with the opposite coproduct are the same. -/
structure IsDistinguishedGroupLikePair (a : H) (α : Dual k H) : Prop where
  /-- The element `a` of `H` is group-like. -/
  isGroupLikeElem_left : IsGroupLikeElem k a
  /-- The linear form `α` is group-like in the dual Hopf algebra. -/
  isGroupLikeElem_right : IsGroupLikeElem k α
  /-- The element `g = u⁻¹ S(u)` of the double is the product of `a` and of the inverse of `α`. -/
  inr_mul_inl_inverse : DrinfeldDouble.inr k H a * DrinfeldDouble.inl k H (Ring.inverse α) =
    DrinfeldDouble.drinfeldGroupLike k H

end Hopf
