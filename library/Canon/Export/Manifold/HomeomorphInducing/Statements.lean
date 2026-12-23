/-
Realisation of isomorphisms of surface groups by homeomorphisms.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Homeomorphisms inducing a given isomorphism

The statement that every isomorphism of the fundamental groups of closed orientable surfaces of
positive genus is induced by a homeomorphism, up to a change of base point.
-/

namespace Export.Manifold

open FundamentalGroup

/-- Let `F` and `S` be connected closed orientable surfaces, the fundamental group of `F` at `x`
nontrivial, and `ψ : π₁(F, x) → π₁(S, y)` an isomorphism.  There are a homeomorphism `g` from `F`
onto `S`, which may reverse orientation, and a path `q` from `g x` to `y` such that `ψ` is the
map induced by `g` followed by the change of base point along `q`.

Catalogue: qt-thm-w-export-exists-homeomorph-inducing -/
theorem exists_homeomorph_inducing {F S : Type} [TopologicalSpace F] [TopologicalSpace S]
    [ConnectedSpace F] [ConnectedSpace S]
    (hF : TopManifold.IsClosedManifold 2 F) (hFo : Nonempty (TopManifold.Orientation 2 F))
    (hS : TopManifold.IsClosedManifold 2 S) (hSo : Nonempty (TopManifold.Orientation 2 S))
    {x : F} [Nontrivial (FundamentalGroup F x)] {y : S} (ψ : Concat F x ≃* Concat S y) :
    ∃ (g : F ≃ₜ S) (q : Path (g x) y), ∀ a : Concat F x,
      ψ a = Concat.basepointChange q (Concat.map (g : C(F, S)) rfl a) := sorry

end Export.Manifold
