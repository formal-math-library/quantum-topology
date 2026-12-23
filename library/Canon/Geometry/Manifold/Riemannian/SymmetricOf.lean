import Canon.Geometry.Manifold.Riemannian.Symmetric

open scoped Topology

namespace Manifold

/-- `s` is a *symmetry at `p`* relative to the automorphism group `A`: an involution in `A` having
`p` as an isolated fixed point, `s ∈ A`, `s * s = 1`, `s p = p`, and `p` is the only fixed point of
`s` near `p`. The group `A` is free data, not tied to any structure on `M`: for
`A = riemannianIsometryGroup I M` it is `Manifold.IsSymmetryAt`.
See more: Milne, Introduction to Shimura varieties, p. 8, Symmetric spaces, prose.
Catalogue: nt-def-symmetric-manifold-symmetry-at-a-point. -/
def IsSymmetryAtOf {M : Type*} [TopologicalSpace M] (A : Subgroup (Equiv.Perm M)) (p : M)
    (s : Equiv.Perm M) : Prop :=
  s ∈ A ∧ s * s = 1 ∧ s p = p ∧ ∀ᶠ x in 𝓝 p, s x = x → x = p

end Manifold
