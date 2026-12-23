/-
Vector fields without zeros on a manifold that are tangent to a link along the link.
-/
import Canon.InstantonFloer.ArcLink
import Canon.InstantonFloer.UnitQuaternion
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Vector fields tangent to a link

Kronheimer and Mrowka orient the moduli spaces of singular instantons over the cylinder on a pair
`(Y, K)` with the help of an almost complex structure of the cylinder for which the cylinder on
`K` is a complex curve.  Up to homotopy such a structure is given by a vector field on `Y` that
has no zeros and is tangent to `K` along `K`.  This file holds these vector fields for a link in
any smooth manifold.  When the manifold is the 3-sphere, read as the group of unit quaternions,
a field also has three components in the left-invariant frame `e₁, e₂, e₃`, and the Floer
complex of a link in the sphere is written with these components.

## Main definitions

* `SingularInstanton.TangentField K`: the smooth vector fields without zeros on the manifold of
  the link `K` that are tangent to `K` along `K`.
* `SingularInstanton.TangentField.toFun`: the components of such a field on the 3-sphere in the
  left-invariant frame.
* `SingularInstanton.TangentField.vector`: the value of such a field on the 3-sphere at a point, a
  quaternion.
-/

open scoped Manifold Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

/-- A vector field on a manifold that has no zeros and is tangent to the link `K` along `K`: a
smooth section `toSection` of the tangent bundle of the manifold of `K`, whose value is nowhere
zero and at every point of `K` is a multiple of the velocity of `K` there.  The multiple is then
not zero, and it may be negative: the directions of the components are not used.  Such a field
determines, up to homotopy, the almost complex structure of the cylinder on the manifold that is
used to orient the moduli spaces of trajectories.

See more: kronheimer-mrowka-unknot-detector p.63
Convention: the manifold is any smooth manifold that carries the link, with any model; the source's case is a closed oriented 3-manifold. The field is smooth, and no length is prescribed. -/
structure TangentField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (K : Knot.Link I M n) where
  /-- The value of the field at each point. -/
  toSection : (x : M) → TangentSpace I x
  /-- The field is smooth. -/
  contMDiff : ContMDiff I I.tangent ∞ fun x => (⟨x, toSection x⟩ : TangentBundle I M)
  /-- The field has no zero. -/
  ne_zero : ∀ x, toSection x ≠ 0
  /-- Along the link the field is a multiple of the velocity of the link. -/
  tangent : ∀ i t, ∃ c : ℝ, toSection (K i t) = c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)

namespace TangentField

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The value of a field on the 3-sphere at a point, seen in `ℝ⁴` through the differential of the
inclusion of the sphere. -/
def ambient (J : TangentField K) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
    (J.toSection x)

/-- The components of a field on the 3-sphere of unit quaternions in the left-invariant frame
`e₁, e₂, e₃`, whose value at `q` is the orthonormal frame `(q i, q j, q k)`: the component `a` at
a unit quaternion `q` is the inner product of the value of the field at `q` with `q uₐ`.  As
functions of a quaternion the components are zero off the sphere. -/
def toFun (J : TangentField K) (a : Fin 3) (q : ℍ[ℝ]) : ℝ :=
  if h : ‖q‖ = 1 then
    ⟪toQuaternion (J.ambient ⟨Quaternion.linearIsometryEquivTuple q, mem_sphere_zero_iff_norm.2
      ((Quaternion.linearIsometryEquivTuple.norm_map q).trans h)⟩), q * imUnit a⟫
  else 0

/-- The value at the unit quaternion `x` of a field on the 3-sphere, written with its components:
the quaternion `∑ vₐ(x) x uₐ`, a tangent vector of the sphere at `x`. -/
def vector (J : TangentField K) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ a, J.toFun a x • (x * imUnit a)

end TangentField

end SingularInstanton
