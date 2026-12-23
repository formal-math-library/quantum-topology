/-
Subspaces and lines of a representation that are stable under a closed subgroup.
-/
import Canon.Comodule.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stable subspaces

Let `G = Spec H` be an affine group scheme over a field `k` and `V` a representation of `G`. A
closed subgroup `B` is given by its ideal `J`, with coordinate ring `H ⧸ J`, and acts on `V`
through the coaction followed by `H → H ⧸ J`. A subspace is stable under `B` if this sends it
into its tensor product with `H ⧸ J`.

## Main definitions

* `FDComod.IsStableUnder`: stability of a subspace under a closed subgroup.
* `FDComod.IsStableLine`: a line stable under a closed subgroup.
-/

noncomputable section

open scoped TensorProduct

universe u v

namespace FDComod

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Bialgebra k H]

/-- The action of the closed subscheme with ideal `J` on a representation, as a map
`V → V ⊗ (H ⧸ J)`. -/
def restrictCoact (J : Ideal H) (V : FDComod k H) : V →ₗ[k] V ⊗[k] (H ⧸ J) :=
  (Ideal.Quotient.mkₐ k J).toLinearMap.lTensor V ∘ₗ V.coact

/-- The subspace `W` of the representation `V` is stable under the closed subgroup with ideal
`J`: the coaction of `H ⧸ J` carries `W` into `W ⊗ (H ⧸ J)`, which says that `g W ⊆ W` for the
points `g` of the subgroup with values in every `k`-algebra.

See more: standard textbooks
Convention: the closed subgroup is given by its ideal; for an ideal that is no Hopf ideal the same condition is used. -/
def IsStableUnder (J : Ideal H) {V : FDComod k H} (W : Submodule k V) : Prop :=
  ∀ v ∈ W, restrictCoact J V v ∈ LinearMap.range (W.subtype.rTensor (H ⧸ J))

/-- A line in the representation `V` stable under the closed subgroup with ideal `J`: a subspace
of dimension one that is stable under it.

See more: standard textbooks -/
def IsStableLine (J : Ideal H) {V : FDComod k H} (L : Submodule k V) : Prop :=
  Module.finrank k L = 1 ∧ IsStableUnder J L

end FDComod

end
