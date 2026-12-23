/-
Bundles with simply connected group over closed surfaces are trivial.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.Gauge.SimplyConnectedSection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A global section for a simply connected group

A smooth principal bundle with simply connected group over a closed surface has a smooth section,
so it is trivial.

## Main results

* `ChernSimons.SurfaceBundle.exists_smooth_section`: the section.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

omit [FiniteDimensional ℝ E] in
/-- When the group is simply connected the bundle of a surface bundle has a smooth section. -/
theorem exists_smooth_section [SimplyConnectedSpace G] (P : SurfaceBundle I G) :
    ∃ s : P.surface.carrier → P.bundle.E,
      ContMDiff (𝓡 2) P.IQ ∞ s ∧ ∀ x, P.bundle.proj (s x) = x :=
  PrincipalBundle.IsSmooth.exists_smooth_section P.isSmooth

end ChernSimons.SurfaceBundle
