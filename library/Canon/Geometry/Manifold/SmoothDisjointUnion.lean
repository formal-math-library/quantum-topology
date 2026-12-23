import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The disjoint union `M + M'` of two smooth manifolds

`Manifold.IsDisjointUnion I ι ι'` says that the manifold `N`, with the maps `ι : M → N` and
`ι' : M' → N`, is the disjoint union `M + M'` of the manifolds `M` and `M'`: the topological sum
of `M` and `M'`, regarded as a smooth manifold.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The manifold `N`, with the maps `ι : M → N` and `ι' : M' → N`, is the disjoint union `M + M'`
of the manifolds `M` and `M'`, all modelled on `I`: the map `M ⊕ M' → N` which is `ι` on `M` and
`ι'` on `M'` is a diffeomorphism (smooth with smooth inverse) from the topological sum `M ⊕ M'`,
a manifold with the charts of `M` and of `M'`, onto `N`.

The sum `M ⊕ M'` itself, with the two inclusions, is one; any other is identified with it by the
displayed map. The three spaces are charted on the model space of `I`, over any nontrivially
normed field, and nothing more is assumed of them.

See more: standard textbooks -/
def IsDisjointUnion (ι : M → N) (ι' : M' → N) : Prop :=
  ∃ Φ : (M ⊕ M') ≃ₘ^∞⟮I, I⟯ N, ⇑Φ = Sum.elim ι ι'

end Manifold
