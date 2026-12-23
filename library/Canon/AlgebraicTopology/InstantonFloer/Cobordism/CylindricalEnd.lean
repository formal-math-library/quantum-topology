import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Manifold.ConeAnglePiMetric

/-!
# Metrics with cylindrical ends on a cobordism of pairs

A cobordism of pairs `(W, S)` from `(Y₁, K₁)` to `(Y₀, K₀)` gets two cylindrical ends: in a
collar `[0, 1) × Y₁` of the incoming end one sets `t = log r`, in a collar `(-1, 0] × Y₀` of the
outgoing end `t = -log (-r)`, and asks the orbifold metric of the interior to be `dt²` plus the
metric of the end there.  In both collars `dt² = dr² / r²`.

## Main definitions

* `InstantonFloer.Cobordism.IsCylindricalCollar`: a collar of one end on which the metric is
  cylindrical.
* `InstantonFloer.Cobordism.IsCylindricalEndMetric`: orbifold metrics with two cylindrical ends.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Cobordism

variable {Y W : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The map `j` is a collar of the end `ι : Y → ∂W` over the interval `D` of values of the
coordinate `r` (`[0, 1)` for an incoming end, `(-1, 0]` for an outgoing one) in which the surface
`S` is the product with `K` and the metric `g` is `dt² + g'` away from `r = 0` and `K`, where
`dt² = dr² / r²`.  Thus `j` is an injective smooth map from `D × Y` onto an open subset of `W`
with bijective differentials, it is `ι` at `r = 0`, and it meets `S` exactly in `D × K`. -/
def IsCylindricalCollar (D : Set ℝ) (ι : Y → W) (S : Set W) (K : Set Y)
    (g : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] ℝ)
    (g' : ∀ y : Y, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ)
    (j : ℝ × Y → W) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ j (D ×ˢ univ) ∧
  InjOn j (D ×ˢ univ) ∧
  IsOpen (j '' (D ×ˢ univ)) ∧
  (∀ p ∈ D ×ˢ (univ : Set Y), Function.Bijective
    (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (D ×ˢ univ) p)) ∧
  (∀ y, j (0, y) = ι y) ∧
  (∀ p ∈ D ×ˢ (univ : Set Y), j p ∈ S ↔ p.2 ∈ K) ∧
  ∀ r ∈ D, r ≠ 0 → ∀ y ∉ K, ∀ v w : ℝ × EuclideanSpace ℝ (Fin 3),
    g (j (r, y)) (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) w) =
      v.1 * w.1 / r ^ 2 + g' y v.2 w.2

variable {X₁ X₀ : ThreeManifoldWithLink}

/-- The field `g` is a cylindrical-end metric on the cobordism of pairs `c = (W, S)` from
`(Y₁, K₁)` to `(Y₀, K₀)`, for orbifold metrics `g₁` and `g₀` of the ends.  Here each `Yᵢ` is a
closed connected oriented 3-manifold with a link `Kᵢ`, possibly empty, `W` is a connected oriented
cobordism and `S` a smooth surface in `W`, orientable or not, with boundary the two links; `g` is
an orbifold metric on the interior of `W` with cone angle `π` along `S`, and there are disjoint
collars `[0, 1) × Y₁` and `(-1, 0] × Y₀` of the two ends in which it is `dt² + g₁` and
`dt² + g₀`, for `t = log r` and `t = -log (-r)`.

The singular bundle data on `(W, S)` and the perturbations and base points of the auxiliary data
of the ends are no arguments, as the condition does not depend on them.

See more: kronheimer-mrowka-unknot-detector p.37
See more: kronheimer-mrowka-unknot-detector p.27
See more: kronheimer-mrowka-unknot-detector p.37
Convention: cone angle π on ends and along S; t runs over (-∞,0) and (0,∞) on the collars, so t = 0 follows by continuity; P, π_i and θ_i do not enter the condition and are no arguments; the collars are disjoint; W is connected, as in the entry. -/
structure IsCylindricalEndMetric (c : LinkCobordism X₁ X₀)
    (g₁ : ∀ y : X₁.Y, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ)
    (g₀ : ∀ y : X₀.Y, TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ)
    (hg₁ : Manifold.IsConeAnglePiMetric 1 (𝓡 3) X₁.link g₁)
    (hg₀ : Manifold.IsConeAnglePiMetric 1 (𝓡 3) X₀.link g₀)
    (g : ∀ x : c.W, TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] ℝ) :
    Prop where
  /-- `W` is connected. -/
  connectedSpace : ConnectedSpace c.W
  /-- `g` is an orbifold metric on the interior, singular along `S`. -/
  isConeAnglePiMetric : Manifold.IsConeAnglePiMetric 2 (𝓡∂ (3 + 1)) c.surface g
  /-- There are two disjoint collars on which `g` is cylindrical. -/
  exists_collars : ∃ (j₁ : ℝ × X₁.Y → c.W) (j₀ : ℝ × X₀.Y → c.W),
    IsCylindricalCollar (Ico 0 1) (fun y => c.incl (.inl y)) c.surface X₁.link g g₁ j₁ ∧
    IsCylindricalCollar (Ioc (-1) 0) (fun y => c.incl (.inr y)) c.surface X₀.link g g₀ j₀ ∧
    Disjoint (j₁ '' (Ico 0 1 ×ˢ univ)) (j₀ '' (Ioc (-1) 0 ×ˢ univ))

end InstantonFloer.Cobordism
