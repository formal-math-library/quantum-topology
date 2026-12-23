/-
The fundamental quandle of an oriented tame knot of the 3-sphere.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.Skein.Quandle.Basic
import Canon.Topology.MovingStartPath

/-!
# The fundamental quandle of a knot

An oriented knot `k` of the `3`-sphere is given with an oriented tubular neighbourhood `ν`, an
open embedding of `S¹ × ℂ` that preserves orientation and has `k` as its core.  Removing the open
unit disc bundle leaves the exterior, and the meridian circles of its boundary torus are run
counterclockwise in the disc factor, so that they link `k` once positively.  Joyce's fundamental
quandle consists of the classes of paths of the exterior that start on the boundary torus and end
at a base point, with `[α] ▷ [β] = [α · β⁻¹ · m (β 0) · β]`.

## Main definitions

* `Knot.IsOrientedNeighbourhood k ν`: `ν` is an oriented tubular neighbourhood of `k`.
* `Knot.neighbourhoodExterior ν`: the exterior left by the neighbourhood.
* `Knot.FundamentalQuandle h p`: the elements of the fundamental quandle.
* `Knot.FundamentalQuandle.instQuandle`: its operation.
* `Quandle.IsIsomorphic Q Q'`: the quandles `Q` and `Q'` are isomorphic.
-/

open Metric Set Topology unitInterval Quandles

namespace Knot

/-- The map `ν : S¹ × ℂ → S³` is an *oriented tubular neighbourhood* of the oriented knot `k`: an
open topological embedding with `ν (z, 0) = k z` which preserves orientation on the solid torus
`S¹ × D²`.  Its open unit disc bundle is an open tubular neighbourhood of `k`, whose closure is a
closed one with a collar, and the boundary circle of the disc factor run counterclockwise links
`k` once positively.

See more: purcell-hyperbolic-knot-theory p.14
See more: standard textbooks
Convention: the sphere is oriented as the boundary of the unit ball and S¹ × D² as a product, circle first; the circle factor follows the parametrisation of the knot; every framing is allowed, and the closed neighbourhood of radius one has a collar. -/
structure IsOrientedNeighbourhood (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding ν
  /-- The core circle is the knot, with its parametrisation. -/
  core : ∀ z, ν (z, 0) = k z
  /-- The solid torus `S¹ × D²` is mapped preserving orientation. -/
  preservesOrientation : PreservesOrientation fun p => ν (p.1, (p.2 : ℂ))

variable {M : Type*} [TopologicalSpace M]

/-- The exterior left by the tubular neighbourhood `ν` of its core: what remains of the space when
the image of the open unit disc bundle is removed.

See more: standard textbooks
Convention: `ν` is an argument and stands for an open tubular neighbourhood parametrised by `S¹ × ℂ`; for other maps the set has no meaning, and the exterior contains the boundary torus at radius one. -/
def neighbourhoodExterior (ν : Circle × ℂ → M) : Set M :=
  (ν '' {p | ‖p.2‖ < 1})ᶜ

/-- The boundary torus of the neighbourhood, as a subset of the exterior. -/
def neighbourhoodBoundary (ν : Circle × ℂ → M) : Set (neighbourhoodExterior ν) :=
  {x | (x : M) ∈ ν '' {p | ‖p.2‖ = 1}}

namespace IsOrientedNeighbourhood

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A point `ν (z, w)` with `‖w‖ = 1` lies in the exterior. -/
theorem mem_neighbourhoodExterior (h : IsOrientedNeighbourhood k ν) (p : Circle × Circle) :
    ν (p.1, (p.2 : ℂ)) ∈ neighbourhoodExterior ν := by
  rintro ⟨q, hq, hqp⟩
  rw [Set.mem_ofPred_eq, h.isOpenEmbedding.injective hqp, Circle.norm_coe] at hq
  exact lt_irrefl 1 hq

/-- The point `ν (z, w)` of the boundary torus, for `‖w‖ = 1`. -/
noncomputable def boundaryPoint (h : IsOrientedNeighbourhood k ν) :
    C(Circle × Circle, neighbourhoodBoundary ν) where
  toFun p :=
    ⟨⟨ν (p.1, (p.2 : ℂ)), h.mem_neighbourhoodExterior p⟩, (p.1, (p.2 : ℂ)), Circle.norm_coe p.2,
      rfl⟩
  continuous_toFun :=
    ((h.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _

/-- The boundary torus is parametrised by `S¹ × S¹` without overlaps. -/
theorem boundaryPoint_bijective (h : IsOrientedNeighbourhood k ν) :
    Function.Bijective h.boundaryPoint := by
  refine ⟨fun p q hpq => ?_, ?_⟩
  · have := h.isOpenEmbedding.injective (congrArg (fun x => x.1.1) hpq)
    exact Prod.ext (Prod.ext_iff.1 this).1 (Subtype.ext (Prod.ext_iff.1 this).2)
  · rintro ⟨x, ⟨z, w⟩, hw, hx⟩
    exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext (Subtype.ext hx)⟩

/-- The boundary torus of the neighbourhood is homeomorphic to `S¹ × S¹` through `ν`. -/
noncomputable def boundaryHomeomorph (h : IsOrientedNeighbourhood k ν) :
    Circle × Circle ≃ₜ neighbourhoodBoundary ν :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ h.boundaryPoint_bijective)
    h.boundaryPoint.continuous

/-- The meridian circles: through the point `ν (z, w)` of the boundary torus the loop
`t ↦ ν (z, w * exp (2πt))`. -/
noncomputable def meridianFamily (h : IsOrientedNeighbourhood k ν) :
    C(neighbourhoodBoundary ν × I, neighbourhoodBoundary ν) where
  toFun x :=
    h.boundaryHomeomorph ((h.boundaryHomeomorph.symm x.1).1,
      (h.boundaryHomeomorph.symm x.1).2 * Circle.exp (2 * Real.pi * x.2))
  continuous_toFun := by fun_prop

/-- A meridian loop starts at its point. -/
theorem meridianFamily_zero (h : IsOrientedNeighbourhood k ν) (q : neighbourhoodBoundary ν) :
    h.meridianFamily (q, 0) = q := by
  simp [meridianFamily]

/-- A meridian loop ends at its point. -/
theorem meridianFamily_one (h : IsOrientedNeighbourhood k ν) (q : neighbourhoodBoundary ν) :
    h.meridianFamily (q, 1) = q := by
  simp [meridianFamily]

end IsOrientedNeighbourhood

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The elements of the *fundamental quandle* of the oriented knot `k`, formed from an oriented
tubular neighbourhood `ν` of `k` and a base point `p` of its exterior: the classes of paths of
the exterior that start on the boundary torus and end at `p`, up to homotopies through such
paths.

See more: kamada-knot-invariants-derived p.4
Convention: Joyce's topological form, which the page cites; the exterior is the complement of the open unit disc bundle of `ν`, and any point of it may be the base point. -/
def FundamentalQuandle (_h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν) : Type :=
  MovingStart.Class (neighbourhoodBoundary ν) p

/-- The operation of the fundamental quandle: `[β] ◃ [α]`, the source's `[α] ▷ [β]`, is the class
of `α · β⁻¹ · m · β`, where `m` is the meridian circle `t ↦ ν (z, w * exp (2πt))` through the
starting point `ν (z, w)` of `β` and paths are composed from left to right.

See more: kamada-knot-invariants-derived p.4
Convention: Mathlib writes a quandle as a left action, so the source's x ▷ y is `y ◃ x`; the meridian is counterclockwise in the disc factor of an orientation-preserving neighbourhood, linking number +1. -/
noncomputable instance FundamentalQuandle.instQuandle (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) : Quandle (FundamentalQuandle h p) :=
  MovingStart.quandle h.meridianFamily h.meridianFamily_zero h.meridianFamily_one

end Knot

namespace Quandle

/-- Two quandles are *isomorphic* if there is a bijection `f` between them with
`f (y ◃ x) = f y ◃ f x`, that is, `f (x ▷ y) = f x ▷ f y` in the right-handed notation.

See more: standard textbooks
Convention: Mathlib writes the operation as a left action, x ▷ y being `y ◃ x`. -/
def IsIsomorphic (Q Q' : Type*) [Quandle Q] [Quandle Q'] : Prop :=
  Nonempty (Q ≃◃ Q')

end Quandle
