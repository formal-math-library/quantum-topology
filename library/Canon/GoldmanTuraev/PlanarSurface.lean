/-
A closed disc of the plane with round holes, with a base point on its outer circle.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Compact planar surfaces

A compact connected oriented surface of genus zero with `n + 1` boundary circles is, up to
orientation preserving diffeomorphism, a closed disc of the plane with `n` open discs with
disjoint closures removed from its interior, and we work with these.  The orientation is the one
of the plane and the framing is given by its constant vector fields.  The outer circle is
`∂₀` and carries the base point.

## Main definitions

* `GoldmanTuraev.PlanarSurface n`: the data of such a surface.
* `GoldmanTuraev.PlanarSurface.carrier`, `GoldmanTuraev.PlanarSurface.openPart`: the compact
  surface and its interior.
* `GoldmanTuraev.PlanarSurface.IsStandardSystem`: loops `γ₁, …, γₙ` around the holes that freely
  generate the fundamental group and have the outer circle as product.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace GoldmanTuraev

/-- A **planar surface with `n` holes**: a closed disc of the plane with `n` open discs removed,
the closures of which are disjoint and lie in the interior of the disc, and a base point on the
outer circle, given by its angle.

See more: akkn-goldman-turaev-lie p.24
Convention: the compact oriented surface of genus `0` with `n + 1` boundary circles, the base point on `∂₀`, in standard form: the holes are round, the orientation is that of the plane and `∂₀` is the outer circle. -/
structure PlanarSurface (n : ℕ) where
  /-- The centre of the outer circle. -/
  centre : EuclideanSpace ℝ (Fin 2)
  /-- The radius of the outer circle. -/
  radius : ℝ
  /-- The centres of the holes. -/
  holeCentre : Fin n → EuclideanSpace ℝ (Fin 2)
  /-- The radii of the holes. -/
  holeRadius : Fin n → ℝ
  /-- The angle of the base point on the outer circle. -/
  baseAngle : ℝ
  radius_pos : 0 < radius
  holeRadius_pos : ∀ i, 0 < holeRadius i
  subset_ball : ∀ i,
    Metric.closedBall (holeCentre i) (holeRadius i) ⊆ Metric.ball centre radius
  disjoint : Pairwise fun i j => Disjoint (Metric.closedBall (holeCentre i) (holeRadius i))
    (Metric.closedBall (holeCentre j) (holeRadius j))

namespace PlanarSurface

variable {n : ℕ} (P : PlanarSurface n)

/-- The point of angle `a` on the circle with centre `c` and radius `r`. -/
def circlePoint (c : EuclideanSpace ℝ (Fin 2)) (r a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c + r • (!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2))

theorem dist_circlePoint (c : EuclideanSpace ℝ (Fin 2)) (r a : ℝ) (hr : 0 ≤ r) : dist (circlePoint c r a) c = r := by
  rw [dist_eq_norm, circlePoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- The compact surface: the closed disc without the open holes.

See more: akkn-goldman-turaev-lie p.24 -/
def carrier : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall P.centre P.radius \
    ⋃ i, Metric.ball (P.holeCentre i) (P.holeRadius i)

/-- The interior of the surface, on which closed curves are drawn. -/
def openPart : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball P.centre P.radius \ ⋃ i, Metric.closedBall (P.holeCentre i) (P.holeRadius i),
    Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall)⟩

/-- The orientation of the surface, that of the plane. -/
def orientation : Manifold.Orientation (𝓡 2) P.openPart :=
  (Manifold.Orientation.euclidean 2).restrictOpens P.openPart

/-- The inclusion of the interior in the surface. -/
def inclusion : C(P.openPart, P.carrier) where
  toFun x := ⟨x.1, Metric.ball_subset_closedBall x.2.1, fun h => x.2.2 <|
    Set.iUnion_mono (fun _ => Metric.ball_subset_closedBall) h⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem circlePoint_mem_carrier (a : ℝ) : circlePoint P.centre P.radius a ∈ P.carrier := by
  have hd := dist_circlePoint P.centre P.radius a P.radius_pos.le
  refine ⟨Metric.mem_closedBall.2 hd.le, fun h => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  have := Metric.mem_ball.1 (P.subset_ball i (Metric.ball_subset_closedBall hi))
  linarith

theorem holePoint_mem_carrier (i : Fin n) (a : ℝ) :
    circlePoint (P.holeCentre i) (P.holeRadius i) a ∈ P.carrier := by
  have hd := dist_circlePoint (P.holeCentre i) (P.holeRadius i) a (P.holeRadius_pos i).le
  have hm : circlePoint (P.holeCentre i) (P.holeRadius i) a ∈
      Metric.closedBall (P.holeCentre i) (P.holeRadius i) := Metric.mem_closedBall.2 hd.le
  refine ⟨Metric.ball_subset_closedBall (P.subset_ball i hm), fun h => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
  rcases eq_or_ne i j with rfl | hij
  · exact (lt_irrefl _) (hd ▸ Metric.mem_ball.1 hj)
  · exact Set.disjoint_left.1 (P.disjoint hij) hm (Metric.ball_subset_closedBall hj)

/-- The base point `*`, on the outer circle.

See more: akkn-goldman-turaev-lie p.24 -/
def basePoint : P.carrier :=
  ⟨circlePoint P.centre P.radius P.baseAngle, P.circlePoint_mem_carrier _⟩

/-- The group `π = π₁(Σ, *)`, the product running first through the left factor.

See more: akkn-goldman-turaev-lie p.20 -/
abbrev Pi : Type := (FundamentalGroup P.carrier P.basePoint)ᵐᵒᵖ

/-- The free homotopy class of an element of `π`. -/
def classOf (g : P.Pi) : Goldman.FreeLoopClass P.carrier :=
  Goldman.freeClassOf (FundamentalGroup.toPath g.unop)

/-- The class of the boundary circle of the hole `i` with the orientation induced from the
surface, which is the clockwise one. -/
def holeClass (i : Fin n) : Goldman.FreeLoopClass P.carrier :=
  Goldman.FreeLoopClass.mk
    ⟨fun z => ⟨P.holeCentre i + P.holeRadius i • (!₂[(z : ℂ).re, -(z : ℂ).im] : EuclideanSpace ℝ (Fin 2)), by
      obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨(z : ℂ).arg, Circle.exp_arg z⟩
      have h := P.holePoint_mem_carrier i (-a)
      simpa [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h⟩,
      by fun_prop⟩

/-- The based loop that runs once clockwise around the outer circle, against the orientation
induced from the surface. -/
def outerLoop : P.Pi :=
  MulOpposite.op <| FundamentalGroup.fromPath <| Path.Homotopic.Quotient.mk
    { toFun := fun t => ⟨circlePoint P.centre P.radius (P.baseAngle - 2 * π * t),
        P.circlePoint_mem_carrier _⟩
      continuous_toFun := by unfold circlePoint; fun_prop
      source' := by simp [basePoint]
      target' := by simp [basePoint, circlePoint, Real.cos_sub_two_pi, Real.sin_sub_two_pi] }

/-- The loops `γ₁, …, γₙ` at the base point form a **standard system** of the surface: they freely
generate its fundamental group, each `γᵢ` is freely homotopic to the boundary circle of the hole
`i` oriented as the boundary of the surface, and `γ₁ ⋯ γₙ` is the outer circle run against this
orientation, that is, clockwise.

See more: akkn-goldman-turaev-lie p.24
Convention: the positively oriented boundary has the surface on its left, so the holes and the product are run clockwise; in a product the left loop is run first. -/
def IsStandardSystem (γ : Fin n → P.Pi) : Prop :=
  Function.Bijective (FreeGroup.lift γ) ∧ (∀ i, P.classOf (γ i) = P.holeClass i) ∧
    (List.ofFn γ).prod = P.outerLoop

end PlanarSurface

end GoldmanTuraev

end
