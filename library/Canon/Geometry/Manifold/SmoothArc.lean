import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth arcs, curves and stars in a manifold

The local pictures out of which graphs in a smooth manifold are made: a smooth embedded arc, a
subset which near one of its points is such an arc, and a subset which at one of its points is a
star of finitely many such arcs.

## Main definitions

* `Manifold.IsSmoothArcOn`: a map of the real line restricted to a set of parameters is a smooth
  embedded arc.
* `Manifold.IsCurveAt`: a subset is, near one of its points, the image of a smooth embedded arc.
* `Manifold.HasStarAt`: a subset has, at one of its points, a star of `n` smooth arcs.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

/-- The map `γ` of the real line into `M`, restricted to the set `J` of parameters, is a smooth
embedded arc: it is smooth on `J`, its velocity vanishes at no parameter of `J`, and it is a
homeomorphism of `J` onto its image. -/
def IsSmoothArcOn (γ : ℝ → M) (J : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧ (∀ t ∈ J, mfderivWithin 𝓘(ℝ, ℝ) I γ J t ≠ 0) ∧
    IsEmbedding (J.domRestrict γ)

/-- The subset `S` of `M` is a smooth curve near its point `x`, with local form `J`: some open
subset `U` of `M` meets `S` exactly in the image of `J` under a map `γ` which is a smooth embedded
arc on `J` and sends the parameter `0` to `x`. With `J` the open interval from `-1` to `1` the point
`x` lies inside the curve, and with `J` the half-open interval from `0` to `1` the curve ends at
`x`. -/
def IsCurveAt (S : Set M) (x : M) (J : Set ℝ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ ∃ γ : ℝ → M, γ 0 = x ∧ IsSmoothArcOn I γ J ∧ S ∩ U = γ '' J

/-- The subset `Γ` of `M` has a star of `n` arcs at the point `v`, off the set `V`: there are `n`
smooth embedded arcs, parametrised by the closed unit interval and starting at `v`, which pairwise
meet only at `v`, whose union with the point `v` is a neighbourhood of `v` in `Γ`, and which away
from `v` lie in `Γ` and avoid `V`. -/
def HasStarAt (Γ V : Set M) (v : M) (n : ℕ) : Prop :=
  ∃ γ : Fin n → ℝ → M, (∀ i, γ i 0 = v ∧ IsSmoothArcOn I (γ i) (Icc 0 1)) ∧
    (∀ i j, i ≠ j → γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 = {v}) ∧
    insert v (⋃ i, γ i '' Icc 0 1) ∈ 𝓝[Γ] v ∧ (⋃ i, γ i '' Icc 0 1) \ {v} ⊆ Γ \ V

end Manifold
