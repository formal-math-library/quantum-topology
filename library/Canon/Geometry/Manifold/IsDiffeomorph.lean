import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Diffeomorphisms, as a property of a map

A map `f : M → N` between smooth manifolds, possibly with boundary, is a diffeomorphism when it is
a bijection and both `f` and its inverse function are smooth. Mathlib bundles such maps as
`Diffeomorph`; here the notion is a property of a given function.
-/

open scoped Manifold ContDiff

/-- A map `f : M → N` between manifolds, possibly with boundary, is a *diffeomorphism* if it is a
bijection and both `f` and its inverse function `f⁻¹ : N → M` are smooth.
Smooth means `C^∞` in Mathlib's sense for manifolds with corners (`ContMDiff`): at each point,
`f` is continuous and its expression in the charts is `C^∞` within the range of the model; for
the half-space model `𝓡∂ n` these are the manifolds with boundary, for `𝓡 n` those without.
`M` and `N` may be any charted spaces over models with corners `I` and `J` over `ℝ` (corners and
infinite dimension are allowed); that their atlases are smooth, `IsManifold I ∞ M` and
`IsManifold J ∞ N`, is not assumed here, and smoothness is then read in the preferred charts.
See more: standard textbooks -/
structure ChartedSpace.IsDiffeomorph {E H F G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    (f : M → N) : Prop where
  /-- The map `f` is a bijection. -/
  bijective : Function.Bijective f
  /-- The map `f` is smooth. -/
  contMDiff : ContMDiff I J ∞ f
  /-- The inverse function `f⁻¹ : N → M` is smooth. -/
  contMDiff_symm : ContMDiff J I ∞ (Equiv.ofBijective f bijective).symm
