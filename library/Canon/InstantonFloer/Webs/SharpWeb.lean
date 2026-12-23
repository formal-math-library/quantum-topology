/-
The instanton homology J♯ of a web in space.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.InstantonFloer.Webs.Web

/-!
# The instanton homology `J♯` of a web

The 3-sphere is space with a point at infinity.  A web `K` is completed by a standard Hopf link
`H` in a ball at infinity, disjoint from `K`, and marked on that ball by the bundle whose `w₂` is
dual to an arc joining the two circles of `H`.  The group `J♯(K)` is the instanton homology of
this marked bifold, with coefficients in `ZMod 2`.

## Main definitions

* `InstantonWeb.ThreeSphere`, `InstantonWeb.toSphere`, `InstantonWeb.fromInfinity`.
* `InstantonWeb.sharpSet`, `InstantonWeb.markedBall`, `InstantonWeb.hopfArc`.
* `InstantonWeb.SharpData`, `InstantonWeb.SharpData.homology`: the group `J♯(K)`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric

noncomputable section

namespace InstantonWeb

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev ThreeSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space as the complement of the point at infinity `(0, 0, 0, 1)`: the inverse of stereographic
projection. -/
def toSphere (x : Space) : ThreeSphere :=
  ⟨WithLp.toLp 2 fun k => ![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k / (‖x‖ ^ 2 + 1), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    simp [Fin.sum_univ_four, div_pow, h]
    field_simp
    ring⟩

/-- Coordinates at the point at infinity, which is at the origin: the point `x` of space has the
coordinates `(x 0, x 1, -x 2) / |x|²`, of the same orientation. -/
def fromInfinity (y : Space) : ThreeSphere :=
  ⟨WithLp.toLp 2 fun k => ![2 * y 0, 2 * y 1, -(2 * y 2), 1 - ‖y‖ ^ 2] k / (1 + ‖y‖ ^ 2), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    simp [Fin.sum_univ_four, div_pow, h]
    field_simp
    ring⟩

/-- The standard Hopf link of size `r` at the origin: two round circles of radius `r / 4`, in the
planes `x 2 = 0` and `x 1 = 0`, each passing through the centre of the other. -/
def hopfLink (r : ℝ) : Set Space :=
  {x | x 2 = 0 ∧ (x 0 + r / 8) ^ 2 + x 1 ^ 2 = (r / 4) ^ 2} ∪
    {x | x 1 = 0 ∧ (x 0 - r / 8) ^ 2 + x 2 ^ 2 = (r / 4) ^ 2}

/-- The segment that joins the two circles of the standard Hopf link. -/
def hopfSegment (r : ℝ) : Set Space :=
  {x | x 1 = 0 ∧ x 2 = 0 ∧ -(3 * r / 8) ≤ x 0 ∧ x 0 ≤ -(r / 8)}

/-- The singular set `K ∪ H` in the 3-sphere, `H` the standard Hopf link of size `r` at infinity. -/
def sharpSet (K : Web) (r : ℝ) : Set ThreeSphere :=
  toSphere '' K.carrier ∪ fromInfinity '' hopfLink r

/-- The ball of radius `r` at infinity, on which the bundle is marked. -/
def markedBall (r : ℝ) : Set ThreeSphere :=
  fromInfinity '' ball 0 r

/-- The arc in the marked ball that is dual to `w₂` of the marking bundle. -/
def hopfArc (r : ℝ) : Set ThreeSphere :=
  fromInfinity '' hopfSegment r

/-- The orientation of a chart is that of the 3-sphere, the boundary of the unit ball: at free
points the point, followed by the images of the coordinate vectors, is a positive basis of `ℝ⁴`. -/
def IsPositiveAtlas {S : Set ThreeSphere} (A : BifoldAtlas 3 (𝓡 3) ThreeSphere S) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
    0 < (Matrix.of fun (r c : Fin 4) =>
      (Fin.cons ((A.chart i x : EuclideanSpace ℝ (Fin 4)))
        (fun μ => fderiv ℝ (fun y => (A.chart i y : EuclideanSpace ℝ (Fin 4))) x
          (EuclideanSpace.single μ 1)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) r c).det

/-- The number `r` is the radius of a closed ball at infinity that is disjoint from the web. -/
def IsBallRadius (K : Web) (r : ℝ) : Prop :=
  0 < r ∧ Disjoint (toSphere '' K.carrier) (fromInfinity '' closedBall 0 r)

/-- Auxiliary data for `J♯(K)`: a ball at infinity disjoint from the web, and data for the
instanton homology of the 3-sphere, oriented as usual, singular along the web and the Hopf link in
the ball and marked on the ball with `w₂` dual to the arc.  The bifold is made from the 3-sphere by
normal coordinates along the web and the link.  Every web has such data
(`FurtherProofs.WebHomology.nonempty_sharpData`).  The homology does not depend on these data
(`InstantonWeb.SharpData.exists_homology_equiv`).

See more: kronheimer-mrowka-tait-colorings-instanton p.27 ; kronheimer-mrowka-tait-colorings-instanton p.5
Convention: the framed basepoint is the point at infinity with the frame of the coordinates there; charts have convex domains, as small balls do, so that every bundle of the data is trivial over each; normal coordinates enter by squares, `w ↦ w²` across an edge. -/
structure SharpData (K : Web) where
  /-- The ball at infinity. -/
  ball : {r : ℝ // IsBallRadius K r}
  /-- The data of the instanton homology, with the orientation of the 3-sphere and in normal
  coordinates along the singular set. -/
  orientedData : {d : FloerData (𝓡 3) (sharpSet K ball.1) (markedBall ball.1) (hopfArc ball.1) //
    IsPositiveAtlas d.atlas ∧ ∀ p ∈ sharpSet K ball.1, d.atlas.IsConicalAt p}

/-- The radius of the ball at infinity. -/
abbrev SharpData.radius {K : Web} (a : SharpData K) : ℝ :=
  a.ball.1

/-- The data of the instanton homology. -/
abbrev SharpData.data {K : Web} (a : SharpData K) :
    FloerData (𝓡 3) (sharpSet K a.radius) (markedBall a.radius) (hopfArc a.radius) :=
  a.orientedData.1

/-- The group `J♯(K)` formed with the auxiliary data: the instanton homology, with coefficients in
`ZMod 2`, of `K ∪ H` with the marking of the ball. It is the homology of a complex: the square of
the differential is zero by `InstantonWeb.SharpData.differential_comp_self`. The groups formed with
any two data are isomorphic by the maps of the cylinder over `K`, and these isomorphisms compose:
`InstantonWeb.SharpData.exists_homology_equiv`. Every web has such data, and the group has finite
dimension (`InstantonWeb.Foam.exists_functorial_maps`).

See more: kronheimer-mrowka-tait-colorings-instanton p.27
Convention: the group is that of given auxiliary data; that other data give an isomorphic one is a theorem, through the cylinder maps. -/
def SharpData.homology {K : Web} (a : SharpData K) : Type _ :=
  a.data.homology

instance {K : Web} (a : SharpData K) : AddCommGroup a.homology :=
  inferInstanceAs (AddCommGroup a.data.homology)

instance {K : Web} (a : SharpData K) : Module (ZMod 2) a.homology :=
  inferInstanceAs (Module (ZMod 2) a.data.homology)

end InstantonWeb
