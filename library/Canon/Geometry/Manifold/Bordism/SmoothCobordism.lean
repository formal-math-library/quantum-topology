/-
Cobordisms between smooth manifolds with parametrised ends, and their equivalence.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Equivalence of cobordisms

A cobordism from a smooth `n`-manifold `M₀` to a smooth `n`-manifold `M₁`, in the sense of
Milnor, is a tuple `(W; V₀, V₁; h₀, h₁)`: a compact smooth `(n + 1)`-manifold `W` whose boundary
is the disjoint union of `V₀` and `V₁`, together with diffeomorphisms `h₀ : V₀ → M₀` and
`h₁ : V₁ → M₁`.  Two cobordisms from `M₀` to `M₁` are equivalent if a diffeomorphism of the
manifolds `W` carries the boundary pieces and their identifications with `M₀` and `M₁` to each
other.  Gluing of cobordisms is defined on the classes of this relation.

## Main definitions

* `Manifold.SmoothCobordism n M₀ M₁`: the cobordisms `(W; V₀, V₁; h₀, h₁)` from `M₀` to `M₁`.
* `Manifold.SmoothCobordism.Equivalent`: equivalence of two cobordisms from `M₀` to `M₁`.
-/

universe u

namespace Manifold

open Set
open scoped Manifold ContDiff

/-- A **cobordism** `(W; V₀, V₁; h₀, h₁)` from the smooth `n`-manifold `M₀` to the smooth
`n`-manifold `M₁`: a compact smooth `(n + 1)`-manifold `W`, modelled on `ℝⁿ × [0, ∞)`, whose
boundary is the disjoint union of `V₀` and `V₁`, with diffeomorphisms `h₀ : V₀ → M₀` and
`h₁ : V₁ → M₁`.  That the bijection `h_i` is a diffeomorphism from the piece `V_i` of the boundary
onto `M_i` is expressed through its inverse: `h_i⁻¹`, as a map from `M_i` to `W`, is a smooth
embedding.  No orientations are carried; cobordisms between closed oriented manifolds are
`ClosedOrientedManifold.Cobordism`.

See more: juhasz-tqft-via-surgery p.9
Convention: the manifold `W` is modelled on the product of `ℝⁿ` with the closed half-line `t ≥ 0`; the diffeomorphism `h_i : V_i → M_i` is a bijection whose inverse is a smooth embedding of `M_i` in `W`; no orientations are carried. -/
structure SmoothCobordism (n : ℕ) (M₀ M₁ : Type u) [TopologicalSpace M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀] [IsManifold (𝓡 n) ∞ M₀] [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁] where
  /-- The manifold `W` of the cobordism. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [isManifold : IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
  [compactSpace : CompactSpace W]
  [t2Space : T2Space W]
  /-- The incoming piece `V₀` of the boundary of `W`. -/
  V₀ : Set W
  /-- The outgoing piece `V₁` of the boundary of `W`. -/
  V₁ : Set W
  /-- The two pieces are disjoint. -/
  disjoint : Disjoint V₀ V₁
  /-- The two pieces make up the boundary of `W`. -/
  union_eq_boundary : V₀ ∪ V₁ = ((𝓡 n).prod (𝓡∂ 1)).boundary W
  /-- The identification `h₀` of the incoming piece with `M₀`. -/
  h₀ : V₀ ≃ M₀
  /-- The identification `h₁` of the outgoing piece with `M₁`. -/
  h₁ : V₁ ≃ M₁
  /-- The identification `h₀` is a diffeomorphism: its inverse is a smooth embedding in `W`. -/
  isSmoothEmbedding_h₀_symm : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ fun x => (h₀.symm x : W)
  /-- The identification `h₁` is a diffeomorphism: its inverse is a smooth embedding in `W`. -/
  isSmoothEmbedding_h₁_symm : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ fun x => (h₁.symm x : W)

namespace SmoothCobordism

variable {n : ℕ} {M₀ M₁ : Type u} [TopologicalSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀] [IsManifold (𝓡 n) ∞ M₀] [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]

instance (c : SmoothCobordism n M₀ M₁) : TopologicalSpace c.W := c.topologicalSpace

instance (c : SmoothCobordism n M₀ M₁) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) c.W :=
  c.chartedSpace

instance (c : SmoothCobordism n M₀ M₁) : IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ c.W := c.isManifold

instance (c : SmoothCobordism n M₀ M₁) : CompactSpace c.W := c.compactSpace

instance (c : SmoothCobordism n M₀ M₁) : T2Space c.W := c.t2Space

/-- Two cobordisms `(W; V₀, V₁; h₀, h₁)` and `(W'; V₀', V₁'; h₀', h₁')` from `M₀` to `M₁` are
**equivalent** if there is a diffeomorphism `g : W → W'` with `g(V_i) = V_i'` and
`h_i' ∘ g|_{V_i} = h_i` for `i = 0` and `i = 1`.

See more: juhasz-tqft-via-surgery p.9
See more: juhasz-tqft-via-surgery p.9
Convention: the manifold `W` of a cobordism is modelled on the product of `ℝⁿ` with the closed half-line `t ≥ 0`; the diffeomorphism `h_i : V_i → M_i` is a bijection whose inverse is a smooth embedding of `M_i` in `W`. -/
def Equivalent (c c' : SmoothCobordism n M₀ M₁) : Prop :=
  ∃ g : c.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ c'.W,
    (g '' c.V₀ = c'.V₀ ∧
      ∀ (x : c.W) (hx : x ∈ c.V₀) (hx' : g x ∈ c'.V₀), c'.h₀ ⟨g x, hx'⟩ = c.h₀ ⟨x, hx⟩) ∧
    (g '' c.V₁ = c'.V₁ ∧
      ∀ (x : c.W) (hx : x ∈ c.V₁) (hx' : g x ∈ c'.V₁), c'.h₁ ⟨g x, hx'⟩ = c.h₁ ⟨x, hx⟩)

end SmoothCobordism

end Manifold
