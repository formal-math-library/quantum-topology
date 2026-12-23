import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.Perfect
import Canon.DerivedGeometry.DerivedStack

/-!
# Quasi-smooth derived schemes

A semifree commutative dg algebra is quasi-smooth when its cotangent complex, its module of
differentials, is perfect of Tor amplitude `[0, 1]` in homological degrees.  A derived scheme,
that is, a derived stack covered by affine opens, is quasi-smooth when it is covered by affine
opens presented by such algebras.

## Main definitions

* `DerivedGeometry.DG.IsQuasiSmoothAlgebra R`;
* `DerivedGeometry.Prestack.AffineChart Y`: the affine opens with a presentation;
* `DerivedGeometry.Prestack.IsCoveredByCharts Y S`: the charts in `S` cover `Y`;
* `DerivedGeometry.Prestack.IsQuasiSmooth Y`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

/-- A semifree commutative dg algebra is *quasi-smooth* if its cotangent complex, given by its
module of differentials, is perfect of Tor amplitude in cohomological degrees `-1` to `0`.

See more: arinkin-gaitsgory-singular-support p.17
Convention: the source's k is a field of characteristic 0; any ground ring is allowed, and without ℚ in k, outside that setting, this is a default, not quasi-smoothness. Homological degrees 0 to 1, ends included; a semifree presentation gives an affine scheme, its differentials T* when k contains ℚ. -/
def DG.IsQuasiSmoothAlgebra {k : Type u} [CommRing k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prop :=
  (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1

namespace Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- An affine chart of `Y`: an affine Zariski open, given by its point, with a semifree dg algebra
presenting its algebra.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: an affine open is given by the point that corepresents it, and its algebra by a semifree commutative dg algebra, which exists for every algebra when k contains ℚ. -/
abbrev AffineChart : Type (u + 1) :=
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ // IsAffineOpenPoint Y y.1.1}

variable {Y}

/-- The semifree dg algebra presenting the algebra of a chart.

See more: gaitsgory-rozenblyum-vol1 p.158 -/
noncomputable abbrev AffineChart.algebra (y : AffineChart Y) :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  algebraOf ((dgPoints.algebra Y).app _ y.1)

variable (Y)

/-- The charts in a set `S` cover `Y`: every point with values in a field is pushed forward from
the point of one of them.

See more: gaitsgory-rozenblyum-vol1 p.158
Convention: covering is tested on points whose π₀ is a field, a point lying in the open of a chart when an edge leads to it from the point of the chart. -/
def IsCoveredByCharts (S : Set (AffineChart Y)) : Prop :=
  ∀ x : Y.points _⦋0⦌, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
    ∃ y ∈ S, Nonempty (SSet.Edge y.1.1.1 x)

/-- A derived scheme is *quasi-smooth* if its cotangent complex is perfect of Tor amplitude in
cohomological degrees `-1` to `0`: it is a derived stack, and every point with values in a field
lies in an affine open presented by a quasi-smooth dg algebra.

See more: arinkin-gaitsgory-singular-support p.17
Convention: stated for any prestack, false unless it is a derived scheme, a derived stack covered by affine opens; quasi-smooth Artin stacks (BG_m) fall outside and take IsQuasiSmoothStack. One cover decides, locally. Finite type is assumed separately; charts exist and differentials are T* if k contains ℚ. -/
def IsQuasiSmooth : Prop :=
  IsDerivedStack Y.obj ∧ IsCoveredByCharts Y {y | DG.IsQuasiSmoothAlgebra y.algebra}

end Prestack

end DerivedGeometry
