/-
Faces of the unit ball of a seminorm and the open cones over them.
-/
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Faces of the unit ball of a seminorm

For a seminorm `p` on a finite-dimensional real vector space `V`, the unit ball
`B = {v | p v ≤ 1}` is convex and symmetric, possibly unbounded.  A face of `B` is a nonempty set
cut out of `B` by a supporting affine hyperplane.  Such a hyperplane does not pass through `0`,
which lies in the interior of `B`, so it can be written `{v | ℓ v = 1}` with `ℓ ≤ 1` on `B`.

## Main definitions

* `Seminorm.IsUnitBallFace p F`: the set `F` is a face of the unit ball of `p`.
* `Seminorm.IsTopDimensionalFace p F`: a face whose affine span has dimension `dim V - 1`.
* `Seminorm.openConeOver F`: the open cone `{t v | t > 0, v in the relative interior of F}`.
-/

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The set `F` is a **face of the unit ball** `B = {v | p v ≤ 1}` of the seminorm `p`: it is
nonempty and is the intersection of `B` with the hyperplane `{v | ℓ v = 1}`, for a linear
functional `ℓ` with `ℓ ≤ 1` on `B`.

See more: afw-3-manifold-groups p.90
Convention: a face is an exposed one, cut out by a supporting hyperplane normalised to level 1; the ball itself is no face. -/
def IsUnitBallFace (p : Seminorm ℝ V) (F : Set V) : Prop :=
  F.Nonempty ∧ ∃ ℓ : V →ₗ[ℝ] ℝ,
    (∀ v ∈ p.closedBall 0 1, ℓ v ≤ 1) ∧ F = p.closedBall 0 1 ∩ {v | ℓ v = 1}

/-- The set `F` is a **top-dimensional face** of the unit ball of the seminorm `p`: a face whose
affine span has dimension one less than the dimension of `V`.

See more: afw-3-manifold-groups p.90
Convention: `V` is meant to be finite-dimensional; if it is not, `Module.finrank ℝ V = 0` and no face is top-dimensional. -/
def IsTopDimensionalFace (p : Seminorm ℝ V) (F : Set V) : Prop :=
  IsUnitBallFace p F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Module.finrank ℝ V

/-- The **open cone** over a subset `F` of `V`, written `ℝ₊ F` when `F` is an open face: the
multiples `t v` with `t > 0` and `v` in the relative interior of `F`, that is, in the interior of
`F` within its affine span.

See more: afw-3-manifold-groups p.90
Convention: the relative interior is taken for the module topology of `V`, its only Hausdorff vector space topology when `V` is finite-dimensional. -/
def openConeOver (F : Set V) : Set V :=
  letI : TopologicalSpace V := moduleTopology ℝ V
  {w | ∃ t : ℝ, 0 < t ∧ ∃ v ∈ intrinsicInterior ℝ F, w = t • v}

end Seminorm
