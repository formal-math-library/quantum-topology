import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# The adjoint module of a Harish-Chandra pair

For a Harish-Chandra pair `(𝔤, K)` with finite-dimensional `𝔤`, the Lie algebra `𝔤` is a
`(𝔤, K)`-module under the adjoint actions of `𝔤` and of `K`.

## Main definitions

* `ComplementaryLemmas.HarishChandraPair.adjointModule`: the adjoint `(𝔤, K)`-module.
-/

noncomputable section

open LieAlgebra

namespace ComplementaryLemmas.HarishChandraPair

variable {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K] [FiniteDimensional k g]

/-- The adjoint `(𝔤, K)`-module `𝔤`, for finite-dimensional `𝔤`: `K` acts by `Ad`. -/
def adjointModule (P : HarishChandraPair k g K) : P.GKModule g where
  rep := (Units.coeHom _).comp P.Ad
  locallyFinite := P.isAlgebraic_Ad.locallyFinite
  hasDerivative := P.isAlgebraic_Ad.hasDerivative
  rep_lie κ x v := P.map_lie κ x v

end ComplementaryLemmas.HarishChandraPair
