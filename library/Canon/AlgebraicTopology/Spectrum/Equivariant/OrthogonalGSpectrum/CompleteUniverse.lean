import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant

universe u

namespace OrthogonalGSpectrum
variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The `0`th equivariant stable homotopy group `π₀^G(X) = colim_{V ∈ s(U_G)} [S^V, X(V)]_G` of an
orthogonal `G`-spectrum `X`: the colimit, along the stabilization maps, over the framed
finite-dimensional `G`-subrepresentations of a complete `G`-universe `U_G`, the universe-indexed
`stableHomotopyGroupZero` at the action of `U_G`. Not claimed: that the quotient is independent of
the frames (the colimit over the poset `s(U_G)`), or of the choice of `U_G`.
See more: Schwede, Global homotopy theory, p. 232, prose (before (3.1.10)).
Catalogue: ht-def-equivariant-stable-homotopy-group. -/
def stableHomotopyGroupZeroComplete (𝒰 : CoordinateFree.GUniverse G U) (_h𝒰 : 𝒰.IsComplete)
    (X : OrthogonalGSpectrum.{u} G) : Type u :=
  X.stableHomotopyGroupZero U 𝒰.act

end OrthogonalGSpectrum
