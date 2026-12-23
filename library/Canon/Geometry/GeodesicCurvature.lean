/-
Geodesic curvature of a co-oriented closed curve on a surface in Euclidean 3-space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Geodesic curvature

A closed curve `C` on a surface `Σ` embedded in Euclidean 3-space, with or without boundary,
bends inside the surface: if
`C` is run through at unit speed, with unit tangent field `T`, the part of its acceleration that
is tangent to `Σ` is the covariant derivative `∇_T T` for the metric that `Σ` inherits from the
space, and it is perpendicular to `C`.  A co-orientation of `C` in `Σ`, a continuous unit field
`N` along `C` that is tangent to `Σ` and perpendicular to `C`, turns it into a number at each
point, the geodesic curvature `κ_C = ⟨∇_T T, N⟩`.

## Main definitions

* `EuclideanSurface.IsEmbeddedSurface S`: the subset `S` of the space is an embedded surface,
  with or without boundary.
* `EuclideanSurface.tangentSpace S p`: the tangent plane of the surface `S` at `p`.
* `EuclideanSurface.CoorientedCurve S`: a closed curve in the surface `S`, given by an arc-length
  parametrization, with a co-orientation.
* `EuclideanSurface.CoorientedCurve.acceleration`: the covariant derivative `∇_T T`.
* `EuclideanSurface.CoorientedCurve.geodesicCurvature`: the geodesic curvature `κ_C`.
-/

open scoped InnerProductSpace ContDiff

noncomputable section

namespace EuclideanSurface

/-- The subset `S` of Euclidean 3-space is a surface embedded in the space, a smooth submanifold
of dimension two, with or without boundary: every point `p` of `S` has an open neighbourhood `U`
in the space in which `S` is the part `0 ≤ g` of the zero set of a smooth function `f` whose
derivative at `p` is not zero.  Here `g` is a smooth function, and if `g p = 0`, so that `p`
lies on the boundary curve `f = 0`, `g = 0`, the derivative of `g` at `p` does not vanish on
the vectors that the derivative of `f` kills.  Away from the boundary one may take `g = 1`. -/
def IsEmbeddedSurface (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ S, ∃ (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ fderiv ℝ f p ≠ 0 ∧
      (g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0) ∧
      IsOpen U ∧ p ∈ U ∧ S ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x}

/-- The tangent plane at the point `p` of the surface `S` in Euclidean 3-space: the linear span
of the tangent directions of `S` at `p`.  At a point of the boundary of `S` the directions
pointing into `S` already span the plane. -/
def tangentSpace (S : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (tangentConeAt ℝ S p)

/-- A co-oriented closed curve in the surface `S` embedded in Euclidean 3-space: a smooth simple
closed curve in `S`, given by a parametrization by arc length that is periodic with period the
length of the curve, together with a co-orientation, a continuous field `normal` of unit vectors
along the curve that are tangent to `S` and perpendicular to the curve.  The surface may have a
boundary, and the curve may run along it.  There is no such curve unless `S` is an embedded
surface. -/
structure CoorientedCurve (S : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The parametrization of the curve by arc length. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The unit normal field of the co-orientation, at the point with the given parameter. -/
  normal : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The length of the curve. -/
  length : ℝ
  /-- The subset `S` is a surface embedded in the space. -/
  isEmbeddedSurface : IsEmbeddedSurface S
  /-- The curve has positive length. -/
  length_pos : 0 < length
  /-- The parametrization is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The curve lies in `S`. -/
  mem (s : ℝ) : toFun s ∈ S
  /-- The parametrization has unit speed. -/
  norm_deriv (s : ℝ) : ‖deriv toFun s‖ = 1
  /-- The curve closes up after its length. -/
  periodic : Function.Periodic toFun length
  /-- The curve does not meet itself before it closes up. -/
  injOn : Set.InjOn toFun (Set.Ico 0 length)
  /-- The normal field is continuous. -/
  continuous_normal : Continuous normal
  /-- The normal field is a field along the closed curve. -/
  periodic_normal : Function.Periodic normal length
  /-- The normal field has unit length. -/
  norm_normal (s : ℝ) : ‖normal s‖ = 1
  /-- The normal field is tangent to `S`. -/
  normal_mem (s : ℝ) : normal s ∈ tangentSpace S (toFun s)
  /-- The normal field is perpendicular to the curve. -/
  inner_deriv_normal (s : ℝ) : ⟪deriv toFun s, normal s⟫_ℝ = 0

namespace CoorientedCurve

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

instance : CoeFun (CoorientedCurve S) fun _ => ℝ → EuclideanSpace ℝ (Fin 3) :=
  ⟨toFun⟩

/-- The covariant derivative `∇_T T` of the unit tangent field `T` of the curve `C` along the
curve, at the point `C s`, for the Levi-Civita connection of the metric that the surface `S`
inherits from Euclidean space: the part tangent to `S` of the acceleration of the arc-length
parametrization, its orthogonal projection to the tangent plane of `S`. -/
def acceleration (C : CoorientedCurve S) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (tangentSpace S (C s)).starProjection (deriv (deriv C) s)

/-- The geodesic curvature `κ_C` of the co-oriented closed curve `C` in the surface `S` at its
point `C s`: the number `⟨∇_T T, N⟩`, where `T` is the unit tangent field of the arc-length
parametrization, `∇` is the Levi-Civita connection of the metric that `S` inherits from Euclidean
3-space and `N` is the unit normal field of the co-orientation.  It is the signed length of the
acceleration of the curve inside the surface, positive when the curve turns towards `N`.

See more: freed-remarks-chern-simons p.5
Convention: `κ_C` is given in the arc-length parameter, `s ↦ κ_C (C s)`; `∇_T T` is the part tangent to Σ of the acceleration in space (Gauss's formula); Σ may have a boundary, which C may be, and need not be compact; Σ and C are smooth; C is a subset of Σ, so its parametrization is injective on a period. -/
def geodesicCurvature (C : CoorientedCurve S) (s : ℝ) : ℝ :=
  ⟪C.acceleration s, C.normal s⟫_ℝ

end CoorientedCurve

end EuclideanSurface
