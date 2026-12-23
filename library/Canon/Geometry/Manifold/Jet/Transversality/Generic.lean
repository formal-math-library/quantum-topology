import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Lemmas.Geometry.Manifold.JetBundle.Smooth

/-!
# Generic maps

A smooth map is generic relative to a stratification of a jet space when its jet prolongation is
transverse to every stratum.

## Main definitions

* `Manifold.Stratification.IsGeneric`: the map `f` is generic relative to the stratification.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth map `f : X → Y` is **generic** relative to a stratification `𝒮` of the jet space
`J^k(X, Y) = ⋃ S_i`: its jet prolongation `j^k f : X → J^k(X, Y)`, `x ↦ j^k f (x)`, is transverse
to every stratum `S_i`. That is, for every `i`, every `x` and every `p ∈ S_i` with
`j^k f (x) = p`, the image of `d(j^k f)_x` and the tangent space of `S_i` at `p` span the tangent
space of the jet space: `d(j^k f)_x (T_x X) + T_p S_i = T_p J^k(X, Y)`. A stratum that `j^k f`
misses imposes nothing. The jet space is taken with its structure of smooth manifold
(`JetSpace.instChartedSpace`), in which a chart of `X` and a chart of `Y` give the chart of the
coordinates of a jet: the point, the value and the derivatives of order `1, …, k`.

See more: schommer-pries-thesis-2d-extended-tqft p.36; schommer-pries-thesis-2d-extended-tqft p.36
Convention: `X` and `Y` are manifolds without boundary, `X` Hausdorff of finite dimension: the setting in which the jet space is a smooth manifold (`JetSpace.instIsManifold`). -/
def Stratification.IsGeneric [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] {k : ℕ}
    (𝒮 : Stratification 𝓘(ℝ, JetSpace.Model E E' k) (JetSpace I I' M N k))
    (f : C^∞⟮I, M; I', N⟯) : Prop :=
  ∀ i, IsTransverse I 𝓘(ℝ, JetSpace.Model E E' k) (𝓡 (𝒮.dim i)) (jet I I' k f)
    (Subtype.val : 𝒮.stratum i → JetSpace I I' M N k)

end Manifold
