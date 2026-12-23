/-
Tubes of knots given as subsets, and the peripheral elements of the knot group.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Tubes, meridians and longitudes of knots

A knot is identified here with its image `K`, a subset of a topological space `M` (in the
sources: the `3`-sphere).  A *tube* of `K` is a closed tubular neighbourhood of `K` with a
parametrisation: a topological embedding of the solid torus `S¹ × D²` whose core circle
`S¹ × {0}` is mapped onto `K` and whose image is a neighbourhood of `K`.  The solid torus is
`Circle × Metric.closedBall (0 : ℂ) 1`, and its boundary torus is parametrised by
`Circle × Circle`.

A tube and a point `p` of the torus `S¹ × S¹` give a base point of the complement `M ∖ K`, on
the boundary torus of the tube, and two commuting elements of the knot group
`π₁(M ∖ K)` at that base point: the meridian, which runs once around the disc factor, and the
parallel, which runs once around the circle factor.  The longitude is the parallel corrected by
the power of the meridian that makes it trivial in the abelianised knot group.

## Main definitions

* `Knot.IsTube K ν`: the map `ν` is a tube of the subset `K`.
* `Knot.IsTube.boundaryTorus`: the boundary torus of a tube, as a map into the complement of `K`.
* `Knot.IsTube.meridian`: the meridian of a tube, the class in the knot group of the boundary
  circle of a meridian disc, run counterclockwise in the disc factor.
* `Knot.IsTube.longitude`: the longitude of a tube, an element of the knot group based on the
  boundary torus.  It is built from the meridian and the parallel `Knot.IsTube.parallel` of the
  tube.
-/

open Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-- The map `ν` is a *tube* of the subset `K` of the space `M`, a closed tubular neighbourhood
of `K` given with its parametrisation (in the source: a regular tubular neighbourhood): it is a
topological embedding of the solid torus `S¹ × D²` into `M` which maps the core circle
`S¹ × {0}` onto `K` and whose image is a neighbourhood of `K`.  Here `S¹` is the unit circle and
`D²` the closed unit disc of the complex plane.  Nothing is assumed of `K`; a subset with a tube
is an embedded circle, a tame knot.  In the `3`-sphere the image of an embedded solid torus is
always a neighbourhood of its core.

See more: purcell-hyperbolic-knot-theory p.14
Convention: `M` may be any space, the source's being the 3-sphere, and the embedding is topological; the solid torus is the unit circle times the closed unit disc of `ℂ`, in this order. -/
def IsTube (K : Set M) (ν : Circle × Metric.closedBall (0 : ℂ) 1 → M) : Prop :=
  IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K ∧ Set.range ν ∈ nhdsSet K

/-- The inclusion of the torus `S¹ × S¹` into the solid torus `S¹ × D²`, as its boundary. -/
def torusInclusion : C(Circle × Circle, Circle × Metric.closedBall (0 : ℂ) 1) where
  toFun p := (p.1, ⟨(p.2 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe p.2).le⟩)
  continuous_toFun := by fun_prop

/-- The loop `t ↦ (z, w * exp (2πt))`, `0 ≤ t ≤ 1`, of the torus `S¹ × S¹` based at `(z, w)`:
it runs once, counterclockwise, around the second factor. -/
noncomputable def torusMeridianLoop (p : Circle × Circle) : Path p p where
  toFun t := (p.1, p.2 * Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The loop `t ↦ (z * exp (2πt), w)`, `0 ≤ t ≤ 1`, of the torus `S¹ × S¹` based at `(z, w)`:
it runs once, counterclockwise, around the first factor. -/
noncomputable def torusParallelLoop (p : Circle × Circle) : Path p p where
  toFun t := (p.1 * Circle.exp (2 * Real.pi * t), p.2)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

namespace IsTube

/-- A point of the boundary torus of a tube of `K` does not lie on `K`. -/
theorem torus_notMem (h : IsTube K ν) (p : Circle × Circle) : ν (torusInclusion p) ∉ K := by
  rw [← h.2.1]
  rintro ⟨q, hq, hqp⟩
  have hq0 : (q.2 : ℂ) = 0 := hq
  have h1 : q = torusInclusion p := h.1.injective hqp
  have h2 : (q.2 : ℂ) = (p.2 : ℂ) := by rw [h1]; rfl
  have h3 : (p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero p.2
  exact h3 (h2 ▸ hq0)

/-- The boundary torus of a tube `ν` of `K`: the restriction of `ν` to the boundary
`S¹ × S¹` of the solid torus, as a continuous map into the complement of `K`.  Its values are
the possible base points of the knot group on the boundary of the tube.

See more: purcell-hyperbolic-knot-theory p.14 -/
noncomputable def boundaryTorus (h : IsTube K ν) : C(Circle × Circle, ↥Kᶜ) where
  toFun p := ⟨ν (torusInclusion p), h.torus_notMem p⟩
  continuous_toFun :=
    (h.1.continuous.comp torusInclusion.continuous).subtype_mk _

/-- The *meridian* of a tube `ν` of `K` at the point `p = (z, w)` of the torus: the element of
the knot group `π₁(M ∖ K)`, based at the point `ν (z, w)` of the boundary torus, represented by
the circle `ν ({z} × S¹)` run once as `t ↦ ν (z, w * exp (2πt))`, `0 ≤ t ≤ 1`.  This loop bounds
the disc `ν ({z} × D²)`, which is transverse to the knot, and it meets the circle `ν (S¹ × {w})`
of the parallel in the base point alone.  It is run in the sense given by the parametrisation of
the tube, counterclockwise in the disc factor, so the mirrored tube has the inverse meridian.

See more: purcell-hyperbolic-knot-theory p.239 ; entries p.9951
Convention: either orientation is allowed, as in both cited passages: the sense is the parametrisation's, counterclockwise in the disc factor; the sense of linking number +1 that Clay–Rolfsen adopt for convenience is `Knot.IsPositiveTube.meridian`. `M` and the base point on the torus are arbitrary. -/
noncomputable def meridian (h : IsTube K ν) (p : Circle × Circle) :
    FundamentalGroup ↥Kᶜ (h.boundaryTorus p) :=
  FundamentalGroup.map h.boundaryTorus p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop p)))

/-- The *parallel* of a tube `ν` of `K` at the point `p = (z, w)` of the torus: the element of
the knot group represented by the loop `t ↦ ν (z * exp (2πt), w)`, `0 ≤ t ≤ 1`, which runs once
along `K` on the boundary torus, in the direction of the circle factor of the tube. -/
noncomputable def parallel (h : IsTube K ν) (p : Circle × Circle) :
    FundamentalGroup ↥Kᶜ (h.boundaryTorus p) :=
  FundamentalGroup.map h.boundaryTorus p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop p)))

open Classical in
/-- The *longitude* of a tube `ν` of `K` at the point `p` of the torus: the element
`parallel * meridian ^ n` of the knot group, where `n` is the integer for which this product is
trivial in the abelianisation of the knot group (the first homology group of the complement).
It runs once along `K` on the boundary torus, in the direction of the circle factor of the tube,
and is homologically trivial in the complement.  The parallel and the meridian commute, so the
order of the product does not matter.

See more: clay-rolfsen-ordered-groups p.61
Convention: when no integer `n`, or more than one, makes `parallel * meridian ^ n` trivial in the abelianisation, the longitude is set to `1`; for a tube in the 3-sphere there is exactly one such `n`. -/
noncomputable def longitude (h : IsTube K ν) (p : Circle × Circle) :
    FundamentalGroup ↥Kᶜ (h.boundaryTorus p) :=
  if hn : ∃! n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 then
    h.parallel p * h.meridian p ^ Classical.choose hn.exists
  else 1

end IsTube

end Knot
