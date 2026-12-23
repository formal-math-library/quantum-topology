/-
Cobordisms of links in a 3-manifold, and the split cobordisms of links in a connected sum.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Split cobordisms

A cobordism between links `K` and `K'` of a 3-manifold `Y` is a compact surface in `[0, 1] × Y`
with these two ends, orientable or not.  When `P` is the connected sum of `Y₁` and `Y₂` along two
balls, the complement of the balls in `Y₁ ⊔ Y₂` embeds in `P`, so a cobordism in `Y₁ ⊔ Y₂` that
avoids the balls becomes one in `P`: these are the split cobordisms.

## Main definitions

* `SingularInstanton.IsLinkSurface K K' S`: `S` is a cobordism from the link `K` to the link `K'`.
* `SingularInstanton.IsSumAlongBalls i₁ i₂ j₁ j₂`: the maps `j₁`, `j₂` present a connected sum
  along the balls `i₁`, `i₂`.
* `SingularInstanton.IsSplitCobordism i₁ i₂ j₁ j₂ K K' S'`: `S'` is the split cobordism of a
  cobordism from `K` to `K'` in the disjoint union.
-/

open scoped Manifold ContDiff
open Metric

namespace SingularInstanton

/-- The set `S` is a cobordism from the link `K` to the link `K'` of the 3-manifold `Y`: `K` and
`K'` are the images of links of finitely many components, possibly none, and `S` is a compact
subset of `[0, 1] × Y` that is the product `[0, ε) × K` near the time `0` and `(1 - ε, 1] × K'`
near the time `1`, and which at the times in between is a smooth surface: every point of it has a
chart of `ℝ × Y` with values in `ℝ² × ℝ²` in which it is the first plane.  Closed components are
allowed and no orientation is asked.

See more: kronheimer-mrowka-unknot-detector p.75
Convention: smooth, with product collars at both ends; a surface in the closed slab, not prolonged by cylinders; orientability is not asked, as for the cobordisms of the source. -/
def IsLinkSurface {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (K K' : Set Y) (S : Set (ℝ × Y)) : Prop :=
  (∃ (n : ℕ) (L : Knot.Link (𝓡 3) Y n), L.carrier = K) ∧
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) Y n), L.carrier = K') ∧
    IsCompact S ∧ (∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      (t < ε → ((t, x) ∈ S ↔ x ∈ K)) ∧ (1 - ε < t → ((t, x) ∈ S ↔ x ∈ K'))) ∧
    ∀ p ∈ S, p.1 ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ Φ : OpenPartialHomeomorph (ℝ × Y)
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), p ∈ Φ.source ∧
        ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ∞ Φ
          Φ.source ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
          Φ.symm Φ.target ∧
        ∀ q ∈ Φ.source, q ∈ S ↔ (Φ q).2 = 0

/-- The maps `j₁ : Y₁ → P` and `j₂ : Y₂ → P` present `P` as a connected sum along the balls
`i₁ '' closedBall 0 1` and `i₂ '' closedBall 0 1`: the balls are charts of `Y₁` and `Y₂` on all
of `ℝ³`; away from their centres `j₁` and `j₂` are injective local diffeomorphisms, whose images
cover `P` and meet in the punctured first ball, where they are matched by the inversion in the
unit sphere.  So `P` is obtained by deleting the two open balls and gluing their boundary spheres
along `i₁ u ↦ i₂ u`; this is `Manifold3.IsConnectedSum` without the orientations.

See more: kronheimer-mrowka-unknot-detector p.75
Convention: no orientations are asked, so of the two sums of oriented manifolds both occur; the balls are charts on all of `ℝ³` with the unit ball inside. -/
def IsSumAlongBalls {Y₁ Y₂ P : Type*} [TopologicalSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [TopologicalSpace Y₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] (i₁ : EuclideanSpace ℝ (Fin 3) → Y₁)
    (i₂ : EuclideanSpace ℝ (Fin 3) → Y₂) (j₁ : Y₁ → P) (j₂ : Y₂ → P) : Prop :=
  IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁ ∧ Function.Injective i₁ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂ ∧ Function.Injective i₂ ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₁ {i₁ 0}ᶜ ∧ Set.InjOn j₁ {i₁ 0}ᶜ ∧
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₂ {i₂ 0}ᶜ ∧ Set.InjOn j₂ {i₂ 0}ᶜ ∧
    j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = Set.univ ∧
    j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
    ∀ x, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))

/-- The union of the two closed balls `i₁ '' closedBall 0 1` and `i₂ '' closedBall 0 1` in the
disjoint union of `Y₁` and `Y₂`. -/
def balls {Y₁ Y₂ : Type*} (i₁ : EuclideanSpace ℝ (Fin 3) → Y₁)
    (i₂ : EuclideanSpace ℝ (Fin 3) → Y₂) : Set (Y₁ ⊕ Y₂) :=
  Sum.inl '' (i₁ '' closedBall 0 1) ∪ Sum.inr '' (i₂ '' closedBall 0 1)

/-- The set `S'` is a split cobordism between links of the connected sum `P` of the connected
3-manifolds `Y₁` and `Y₂`, coming from the links `K` and `K'` of `Y₁ ⊔ Y₂`: it is the image in
`ℝ × P` of a cobordism from `K` to `K'` in `Y₁ ⊔ Y₂` that is disjoint from `[0, 1] × (B₁ ∪ B₂)`,
under the identity of the time and the embedding `Sum.elim j₁ j₂` of the complement of the balls.
The links avoid the balls, as they are the ends of the cobordism.

See more: kronheimer-mrowka-unknot-detector p.75
See more: kronheimer-mrowka-unknot-detector p.115
See more: kronheimer-mrowka-unknot-detector p.75
Convention: the connected sum is presented by `IsSumAlongBalls`, its two closed balls being the images of the unit ball; its orientation plays no part; cobordisms are as in `IsLinkSurface`. -/
def IsSplitCobordism {Y₁ Y₂ P : Type*} [TopologicalSpace Y₁] [T2Space Y₁] [ConnectedSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y₂]
    [T2Space Y₂] [ConnectedSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂]
    [IsManifold (𝓡 3) ∞ Y₂] [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    (i₁ : EuclideanSpace ℝ (Fin 3) → Y₁) (i₂ : EuclideanSpace ℝ (Fin 3) → Y₂) (j₁ : Y₁ → P)
    (j₂ : Y₂ → P) (K K' : Set (Y₁ ⊕ Y₂)) (S' : Set (ℝ × P)) : Prop :=
  IsSumAlongBalls i₁ i₂ j₁ j₂ ∧ ∃ S : Set (ℝ × (Y₁ ⊕ Y₂)), IsLinkSurface K K' S ∧
    (∀ p ∈ S, p.2 ∉ balls i₁ i₂) ∧ S' = Prod.map id (Sum.elim j₁ j₂) '' S

end SingularInstanton
