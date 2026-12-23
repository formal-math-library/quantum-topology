import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# `G`-manifolds

For a collection `G` of homeomorphisms between open subsets of a model space `H`, a `G`-manifold
is a Hausdorff space with an atlas of charts in `H` whose transition maps belong to `G`.
`GManifold G M` is the type of such structures on the space `M`.
-/

open scoped Manifold

/-- A `G`-manifold structure on the topological space `M`, for a collection `G` of homeomorphisms
between open subsets of the model space `H`: the space `M` is Hausdorff and carries a `G`-atlas.
The atlas is a family of charts, each a homeomorphism `φ` from an open set `U` of `M` (its
source) onto an open subset `φ(U)` of `H`; the sources of the charts cover `M`; and for any two
charts `φ` on `U` and `ψ` on `V` the transition map `ψ ∘ φ⁻¹`, from `φ(U ∩ V)` to `ψ(U ∩ V)`, is
an element of `G`.

The source's model space `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, and its `G` is a pseudogroup; here
`H` is any topological space and `G` any set of homeomorphisms between open subsets of `H`. The
family of charts is given by the set of its members. A homeomorphism between open subsets of `H`
is recorded as a map of `H` together with its domain, so the transition map is an element of `G`
when some member of `G` has the same domain and agrees with it there.

See more: thurston-gt3m-notes p.37 -/
structure GManifold {H : Type*} [TopologicalSpace H] (G : Set (OpenPartialHomeomorph H H))
    (M : Type*) [TopologicalSpace M] where
  /-- The charts of the atlas. -/
  atlas : Set (OpenPartialHomeomorph M H)
  /-- The space is Hausdorff. -/
  t2Space : T2Space M
  /-- The sources of the charts cover the space. -/
  cover : ∀ x : M, ∃ φ ∈ atlas, x ∈ φ.source
  /-- The transition map between any two charts is an element of `G`. -/
  compatible : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∃ g ∈ G, φ.symm ≫ₕ ψ ≈ g
