/-
Every bounding manifold has a fundamental cycle.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Manifold.CollaredFundamentalCycle

/-!
# Fundamental cycles of bounding manifolds

A bounding manifold `W` of `P` (`BordismB.Bounding`) is a compact oriented manifold with a
collar of its boundary, so `P` is compact and `W` has a fundamental cycle
(`Manifold.exists_isFundamentalCycle_of_collar`).

## Main results

* `BordismB.Bounding.compactSpace_boundary`: a manifold with a bounding manifold is compact.
* `BordismB.Bounding.exists_isFundamentalCycle`: a bounding manifold has a fundamental cycle.
-/

open scoped Manifold ContDiff
open Module AlgebraicTopology

noncomputable section

namespace BordismB

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

include W in
/-- A manifold with a bounding manifold is compact: it is the boundary of a compact manifold. -/
theorem compactSpace_boundary : CompactSpace P :=
  Manifold.compactSpace_of_collar W.isLocalDiffeomorph_collar W.injective_collar W.boundary_eq

/-- **Every bounding manifold has a fundamental cycle.** -/
theorem exists_isFundamentalCycle :
    ∃ w : singularChain W.carrier (finrank ℝ E + 1),
      Manifold.IsFundamentalCycle W.orientation w :=
  Manifold.exists_isFundamentalCycle_of_collar W.orientation W.isLocalDiffeomorph_collar
    W.injective_collar W.boundary_eq

end Bounding

end BordismB
