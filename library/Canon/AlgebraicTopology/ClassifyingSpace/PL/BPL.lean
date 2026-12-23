import Canon.AlgebraicTopology.ClassifyingSpace.PL

universe u v

open Bundle

/-- `B(Topₙ)`: a *classifying space for topological `ℝⁿ`-bundles*, a space with a universal
`ℝⁿ`-bundle `γ` such that every `ℝⁿ`-bundle over a paracompact Hausdorff base admits a
bundle map to `γ`, and any two such cover homotopic maps. So isomorphism classes of
`ℝⁿ`-bundles over `X` correspond to homotopy classes `[X, B(Topₙ)]`; the space is determined
up to homotopy type.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
structure BTopClassifyingSpace (n : ℕ) where
  /-- The space `B(Topₙ)`. -/
  carrier : Type u
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The universal `ℝⁿ`-bundle over it. -/
  universal : EuclideanBundle n carrier
  /-- Every bundle over a paracompact Hausdorff base maps to the universal one. -/
  exists_map : ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (ξ : EuclideanBundle n X), Nonempty (ξ.Map universal)
  /-- Two bundle maps to the universal bundle cover homotopic maps. -/
  homotopic : ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (ξ : EuclideanBundle n X) (φ ψ : ξ.Map universal), φ.base.Homotopic ψ.base

attribute [instance] BTopClassifyingSpace.topologicalSpace
