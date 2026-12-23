/-
Unreduced singular instanton homology of a classical link, with the marking point at infinity.
-/
import Canon.InstantonFloer.Natural
import Canon.Knot.Sphere

/-!
# The group `I♯(K)` of a classical link

A classical link is a link `K` in `ℝ³`, and `ℝ³` lies in the 3-sphere `S³ = ℝ³ ∪ {∞}`.  The
unreduced singular instanton homology `I♯(S³, K)` is formed from a Hopf link `H` in a ball that
misses `K`, and it depends on where that ball is: on a marking point `y` off `K`, a plane `p` at
`y` and a vector `v` in `p`.  For a classical link the marking point is the point at infinity.

In this library a ball of `S³` that misses `K` is a `SingularInstanton.HopfBall`, a
parametrization `B` by the unit ball of `ℝ³`: its centre `B 0` is the marking point, the plane
and the vector are the images of the plane `z = 0` and of the first basis vector, and the first
circle `U` of `H` is the image of the circle of radius `1/4` around the origin of that plane.

## Main definitions

* `SingularInstanton.classicalUnreducedHomology.markingPoint`: the marking point of the group of
  a classical link, the point `∞` of `S³`, which is the pole `(0, 0, 0, 1)`.
* `SingularInstanton.classicalUnreducedHomology.IsAtInfinity`: the centre of a ball of `S³` is
  `∞`; these are the balls with which the group of a classical link is formed.
* `SingularInstanton.classicalUnreducedHomology B a J`: the group `I♯(K)` of a link `K` of
  `ℝ³`, formed with a ball `B` at infinity, the auxiliary data `a` and the vector field `J`.
-/

open scoped Manifold

namespace SingularInstanton

/-- The marking point of the group `I♯(K)` of a classical link: the point at infinity of the
3-sphere `S³ = ℝ³ ∪ {∞}`.  It is the pole `(0, 0, 0, 1)` of the unit sphere of `ℝ⁴`, the one
point that is not in the image of `Knot.stereoInv`. -/
noncomputable def classicalUnreducedHomology.markingPoint :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 3 1, by simp⟩

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A ball of the 3-sphere away from the classical link `K` is at infinity when its centre, the
marking point of the Hopf link in it, is the point at infinity. -/
def classicalUnreducedHomology.IsAtInfinity (B : HopfBall K.toSphere) : Prop :=
  B 0 = classicalUnreducedHomology.markingPoint

/-- The unreduced singular instanton homology `I♯(K)` of a classical link `K`, a link in `ℝ³`:
the group `I♯(S³, K)` of `K` as a link in `S³ = ℝ³ ∪ {∞}`, formed with the marking point at
infinity.  It is the singular instanton homology `I^ω(S³, K ⊔ H)`, where the Hopf link `H` with
the arc `ω` that joins its two circles lies in a ball `B` of `S³` that misses `K` and has the
point `∞` as its centre, the marking point `y`.  The plane `p` at `y` and the vector `v` in it
are the images under the differential of `B` of the plane `z = 0` and of the first basis vector;
the first circle `U` of `H` is the image of the circle of radius `1/4` around the origin in that
plane, and its basepoint lies in the direction of `v`.  The group is also the reduced group of
`K ⊔ U` with the basepoint on `U`.

See more: kronheimer-mrowka-unknot-detector p.56
See more: kronheimer-mrowka-unknot-detector p.55
See more: kronheimer-mrowka-unknot-detector p.56
See more: kronheimer-mrowka-unknot-detector p.55
Convention: `ℝ³` lies in the unit sphere `S³` of `ℝ⁴` by `Knot.stereoInv`, `∞` is the pole `(0, 0, 0, 1)`; the ball `B` with centre `y = ∞`, which gives `p` and `v`, the model connection `A₀`, the data `a` and the field `J` are arguments. -/
noncomputable def classicalUnreducedHomology {A₀ : Form}
    (B : {B : HopfBall K.toSphere // classicalUnreducedHomology.IsAtInfinity B})
    (a : AuxData B.1.arcLink A₀) (J : TangentField B.1.arcLink.link) : AddCommGrpCat :=
  unreducedHomology B.1 a J

end SingularInstanton
