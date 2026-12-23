import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Basic

universe u v

open Bundle

namespace Bundle

/-- A *topological `ℝⁿ`-bundle* over `X`: a space `E` and a map `p : E → X` such that every
point of `X` has an open neighbourhood `U` with `p⁻¹(U) ≅ U × ℝⁿ` over `U`. By the
Kister–Mazur theorem every topological `n`-microbundle contains one, unique up to isomorphism.
`ℝ⁰`-bundles are the homeomorphisms onto `X`; over the empty space there is exactly one bundle
up to isomorphism.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, Theorem 7.7.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
structure EuclideanBundle (n : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The total space `E`. -/
  Total : Type u
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace Total]
  /-- The projection `p : E → X`. -/
  proj : Total → X
  /-- A local trivialization `p⁻¹(U) ≅ U × ℝⁿ` chosen at each point. -/
  trivializationAt : X → Trivialization (EuclideanSpace ℝ (Fin n)) proj
  /-- The trivialization chosen at `x` is defined over a neighbourhood of `x`. -/
  mem_baseSet : ∀ x, x ∈ (trivializationAt x).baseSet

attribute [instance] EuclideanBundle.topologicalSpace

/-- A *bundle map* `ξ → η` of `ℝⁿ`-bundles covering a map `f` of base spaces: a map of total
spaces carrying the fibre over `x` bijectively onto the fibre over `f(x)` (hence homeomorphically,
by invariance of domain). `ξ ≅ f*η` exactly when there is a bundle map `ξ → η` covering `f`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, Theorem 7.7.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
structure EuclideanBundle.Map {n : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (ξ : EuclideanBundle n X) (η : EuclideanBundle n Y) where
  /-- The map of base spaces `f : X → Y`. -/
  base : C(X, Y)
  /-- The map of total spaces. -/
  toFun : C(ξ.Total, η.Total)
  /-- The fibre over `x` goes bijectively onto the fibre over `f(x)`. -/
  bijOn : ∀ x, Set.BijOn toFun (ξ.proj ⁻¹' {x}) (η.proj ⁻¹' {base x})

end Bundle
