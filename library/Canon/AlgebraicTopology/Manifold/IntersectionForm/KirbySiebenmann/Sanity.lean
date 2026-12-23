import Canon.AlgebraicTopology.Manifold.IntersectionForm.KirbySiebenmann
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory Opposite SimplexCategory
open scoped Manifold ContDiff

namespace Manifold

/-- `ks(N) = 0` for a smooth 4-manifold `N`. -/
theorem KirbySiebenmannInvariant.eq_zero_of_isManifold (ks : KirbySiebenmannInvariant)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] :
    ks.toFun M = 0 :=
  (ks.eq_zero_iff M).mpr ⟨_, inferInstance, inferInstance, _, inferInstance,
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, ℝ), inferInstance, inferInstance,
    inferInstance⟩

/-- Any two Kirby–Siebenmann invariants agree, as classes in `H⁴(M; ℤ/2)`, on a smooth
4-manifold `M`. -/
theorem KirbySiebenmannInvariant.toFun_eq_of_isManifold (ks₁ ks₂ : KirbySiebenmannInvariant)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] :
    (ks₁.toFun M : (TopCat.of M).singularCohomology (ZMod 2) 4) = ks₂.toFun M := by
  rw [ks₁.eq_zero_of_isManifold M, ks₂.eq_zero_of_isManifold M]

/-- The 4-sphere `S⁴ ⊆ ℝ⁵` is connected. -/
instance : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)

/-- The 4-sphere `S⁴ ⊆ ℝ⁵` is a smooth (`C^∞`) manifold. -/
instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) :=
  IsManifold.of_le (n := ω) le_top

/-- On a concrete manifold: `ks(S⁴) = 0`. This also shows that the hypotheses of
`toFun` (compact, Hausdorff, connected, charted on `ℝ⁴`, smooth) are jointly satisfiable. -/
theorem KirbySiebenmannInvariant.toFun_sphere_eq_zero (ks : KirbySiebenmannInvariant) :
    ks.toFun (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) = 0 :=
  ks.eq_zero_of_isManifold _

end Manifold
