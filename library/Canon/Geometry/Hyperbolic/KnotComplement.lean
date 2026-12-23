import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Abelianization.Defs
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.Topology.Knot.Diagram.Basic
import Canon.Topology.Knot.Isotopy.CircleLoop

noncomputable section
open scoped MatrixGroups OnePoint Real
open Complex Topology

/-- A closed tubular neighbourhood of a knot in the 3-sphere, given with its parametrisation.
For a map `f` of the unit circle into the 3-sphere (the unit sphere of Euclidean 4-space), a
`KnotTube f` is a topological embedding `toFun` of the solid torus `S¹ × D²`, the unit circle
times the closed unit disc of `ℂ`, into the 3-sphere whose restriction to the core circle
`S¹ × {0}` is `f`.  Its image is the solid torus `νE` around the knot `E = f(S¹)`, and the images
of the discs `{z} × D²` are its meridian discs.  A map `f` with such a tube is an embedded circle
and a tame knot.

See more: murakami-intro-volume-conjecture p.30
See more: kegel-legendrian-knot-complement p.5
Convention: the knot is a map of the unit circle into the unit sphere of ℝ⁴; its closed tubular neighbourhood is data, a topological embedding of S¹ × D² (D² the closed unit disc of ℂ) whose core S¹ × {0} is the knot; tameness is not a hypothesis, since a map with such a tube is a tame knot. -/
structure KnotTube (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  /-- The parametrisation of the solid torus around the knot. -/
  toFun : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The parametrisation is a topological embedding. -/
  isEmbedding : IsEmbedding toFun
  /-- The core circle of the solid torus is the knot. -/
  toFun_zero : ∀ z, toFun (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = f z

namespace KnotTube

/-- The boundary torus `∂νE` of a tube of the knot `E = f(S¹)`: the restriction of the tube to
the boundary `S¹ × S¹` of the solid torus, as a continuous map into the knot complement
`S³ ∖ E`.  The point `(z, w)` of the torus goes to `T (z, w)`.

See more: murakami-intro-volume-conjecture p.30
See more: kegel-legendrian-knot-complement p.5
Convention: the boundary torus is parametrised by S¹ × S¹, the first factor running along the knot and the second around it, and its points are taken in the complement of the knot. -/
def torus {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f) :
    C(Circle × Circle, ↥(Set.range f)ᶜ) where
  toFun x := ⟨T.toFun (x.1, ⟨x.2, by
      simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩),
    fun h => Circle.coe_ne_zero x.2
    (congrArg (fun y : Circle × Metric.closedBall (0 : ℂ) 1 => (y.2 : ℂ))
      (T.isEmbedding.injective ((T.toFun_zero h.choose).trans h.choose_spec))).symm⟩
  continuous_toFun := by
    exact (T.isEmbedding.continuous.comp (continuous_fst.prodMk (by fun_prop))).subtype_mk _

/-- The meridian of a tube of the knot `E = f(S¹)`: the loop `t ↦ T (1, e^{2πit})`,
`0 ≤ t ≤ 1`, of the knot complement `S³ ∖ E`, based at the point `T (1, 1)` of the boundary
torus.  It is the boundary circle of the meridian disc `T ({1} × D²)` of the solid torus, run
through once, counterclockwise in the disc coordinate.

See more: murakami-intro-volume-conjecture p.30
See more: kegel-legendrian-knot-complement p.5
Convention: of the two orientations that the source allows, the meridian is run counterclockwise in the disc coordinate of the tube; it is the boundary of the meridian disc over the point 1 of the circle, as a loop of the knot complement based at T (1, 1). -/
def meridian {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f) :
    Path (T.torus (1, 1)) (T.torus (1, 1)) :=
  (T.torus.comp ⟨fun w => (1, w), by fun_prop⟩).circleLoop

/-- A parallel of the knot `E = f(S¹)` on the boundary torus of a tube: for a continuous map `g`
of the circle to itself with `g 1 = 1`, the loop `t ↦ T (z, g z)` with `z = e^{2πit}`,
`0 ≤ t ≤ 1`, of the knot complement `S³ ∖ E`, based at `T (1, 1)`.  It runs alongside the knot,
once along its length and in its direction, and winds around the knot as `g` prescribes.

See more: murakami-intro-volume-conjecture p.30
Convention: a loop that runs alongside the knot is taken on the boundary torus of a tube, as the graph of a map g of the circle to itself with g 1 = 1, and is based at T (1, 1); that it be null-homologous is asked by `KnotTube.IsLongitude`. -/
def parallel {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f)
    (g : C(Circle, Circle)) (hg : g 1 = 1) : Path (T.torus (1, 1)) (T.torus (1, 1)) :=
  (T.torus.comp ⟨fun z => (z, g z), by fun_prop⟩).circleLoop.cast
    (congrArg T.torus (by simp only [ContinuousMap.coe_mk, hg]))
    (congrArg T.torus (by simp only [ContinuousMap.coe_mk, hg]))

/-- The parallel `T.parallel g hg` of the knot `E = f(S¹)` is a *longitude*: its class in the
first homology group of the knot complement `S³ ∖ E`, the abelianised fundamental group at the
base point `T (1, 1)`, is zero.

See more: murakami-intro-volume-conjecture p.30
Convention: the first homology group of the knot complement is taken as the abelianisation of its fundamental group at the base point T (1, 1), and a longitude is a null-homologous parallel on the boundary torus of a tube. -/
def IsLongitude {f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (T : KnotTube f)
    (g : C(Circle, Circle)) (hg : g 1 = 1) : Prop :=
  Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallel g hg))) = 1
end KnotTube

def UpperHalfSpace.loxodromic (κ : ℂ) (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨(exp κ * ⟨q.re, q.imI⟩).re, (exp κ * ⟨q.re, q.imI⟩).im, Real.exp κ.re * q.imJ, q.imK⟩

def Matrix.SpecialLinearGroup.IsComplexLength (g : SL(2, ℂ)) (κ : ℂ) : Prop :=
  0 < κ.re ∧ ∃ h : SL(2, ℂ), ∀ p : UpperHalfSpace,
    h.moebiusQuaternion (g.moebiusQuaternion p.toQuaternion) =
      UpperHalfSpace.loxodromic κ (h.moebiusQuaternion p.toQuaternion)
