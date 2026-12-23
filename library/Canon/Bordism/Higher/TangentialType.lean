/-
Types of tangential structure for manifolds of dimension at most `d`.
-/
import Canon.Topology.VectorBundle.IsomorphismClass

/-!
# Types of tangential structure

A type of tangential structure for manifolds of dimension at most `d` is a space over `BO(d)`.
It is recorded here by the space with a real vector bundle of rank `d` over it; for a map to `BO(d)`
this is the pullback of the tautological bundle.

## Main definitions

* `HigherBord.TangentialType d`: a space with a real vector bundle of rank `d` over it.
-/

namespace HigherBord

/-- A **type of tangential structure** `(X, ξ)` for manifolds of dimension at most `d`: a space
`X` (`space`) with a real vector bundle of rank `d` over it (`bundle`), which stands for the map
`ξ : X → BO(d)`.  If `X` is paracompact and Hausdorff, each such bundle is the pullback of the
tautological one along a map to `BO(d)`, unique up to homotopy; over any other `X` it becomes such
a pullback on a weakly equivalent space.  A structure of this type on a manifold of dimension
`k ≤ d` is a map of bundles from its tangent bundle, stabilised by `d - k` trivial lines, to this
bundle, bijective on fibres; the bordism categories with such structures take the bundle as their
argument.

See more: schommer-pries-tori-detect-invertibility p.16
See more: schommer-pries-invertible-tft p.5
Convention: ξ : X → BO(d) is given by the pullback of the tautological bundle along it, so it need not be a fibration; X is any topological space in Type, empty and disconnected ones included. -/
structure TangentialType (d : ℕ) : Type 1 where
  /-- The space `X`. -/
  space : Type
  [topologicalSpace : TopologicalSpace space]
  /-- The bundle of rank `d` over `X`. -/
  bundle : Bundle.VectorBundleOfRank ℝ space d

instance {d : ℕ} (ξ : TangentialType d) : TopologicalSpace ξ.space := ξ.topologicalSpace

end HigherBord
