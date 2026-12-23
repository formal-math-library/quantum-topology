/-
Oriented collars of a surface along which a manifold is split.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.MappingTorusQuotient
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Collars of a splitting surface

An oriented manifold `M` is split along a surface into a low piece `U` and a high piece `V`.  An
oriented surface `S` is placed on the splitting surface by the zero level of a collar whose line
coordinate increases from `U` to `V`.

## Main definition

* `Export.IsSplittingSurfaceCollar oS o U V C`: `C` is such a collar.
-/

open scoped Manifold ContDiff

namespace Export

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H₀ S] [IsManifold J ∞ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `C` is an **oriented collar of the splitting surface** `U ∩ V`, with low side `U` and
high side `V`, in the oriented manifold `(M, o)`: it maps `S × ℝ` injectively and by a local
diffeomorphism into `M`, carrying the orientation of `S` followed by the increasing direction of
the line to `o`; it sends exactly the non-positive heights into `U` and exactly the non-negative
ones into `V`; and the height zero covers the whole surface `U ∩ V`.  So `p ↦ C (p, 0)` places
`S` on the surface with the orientation in which a normal pointing from `U` to `V`, appended to
a positive frame of the surface, gives a positive frame of `M`.

See more: standard textbooks
Convention: the surface is oriented as the boundary of the low side, outward normal last (for surfaces the same as first); the sides are arbitrary sets and `S` a manifold of any dimension, the standard case being the two pieces of a manifold split along a closed surface. -/
structure IsSplittingSurfaceCollar (oS : Manifold.Orientation J S) (o : Manifold.Orientation I M)
    (U V : Set M) (C : S × ℝ → M) : Prop where
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (J.prod 𝓘(ℝ)) I ∞ C
  /-- The collar is injective. -/
  injective : Function.Injective C
  /-- The collar preserves orientations, the line being oriented from the low to the high side. -/
  preserves : (oS.prod Manifold3.realLineOrientation).Preserves o C
  /-- The low side contains exactly the non-positive heights. -/
  mem_low_iff : ∀ p t, C (p, t) ∈ U ↔ t ≤ 0
  /-- The high side contains exactly the non-negative heights. -/
  mem_high_iff : ∀ p t, C (p, t) ∈ V ↔ 0 ≤ t
  /-- The height zero is the whole surface. -/
  range_zero : (Set.range fun p => C (p, 0)) = U ∩ V

end Export
