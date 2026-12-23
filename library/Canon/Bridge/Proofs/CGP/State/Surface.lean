/-
Decorated surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.CGP.Colours
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.CGP.MeridianValue
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Decorated surfaces in the two parts of the library

A decorated surface of this library numbers its marked points by an arbitrary bijection with an
initial segment of the natural numbers, and so becomes one of the other part of the library.  The conventions
are those of the graphs that end at the points: a drawn ribbon runs upwards at a positive point
and carries the framing vector `-vec`, and in the other part of the library a ribbon runs downwards at a point
of sign `+` and carries the vector of the point times its sign.  So the sign is reversed, the
vector is `vec` at a positive and `-vec` at a negative point, and the class is negated, as for the
closed manifolds.  The condition on one meridian of every point is the condition on all of them,
by `CGP.evalLoop_eq_of_positive_loops`.

## Main definitions

* `CGP.DecoratedSurface.toOther`: a decorated surface read in the other part of the library.

## Main results

* `CGP.isPositiveLoopAround_circleLoop`: a meridian of the other part of the library is a positive loop.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP

/-- An anticlockwise meridian of the other part of the library runs as a positive loop around its point. -/
theorem isPositiveLoopAround_circleLoop {S : ClosedOrientedManifold 2} {P : Set S.carrier}
    {x : S.carrier} {γ : C(Circle, ↥Pᶜ)} (hx : x ∈ P)
    (h : Canon.IsPointMeridian S.toOther P x γ) :
    IsPositiveLoopAround S P x (FundamentalGroup.circleLoop γ) := by
  obtain ⟨φ, hl, hi, ho, hP, h0, hγ⟩ := h
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ := hl
  refine ⟨φ, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      hloc.contMDiff.continuous hi hloc.isOpenMap, hloc.contMDiff, ?_, h0, ?_, fun t => ?_⟩
  · rwa [← Manifold.Orientation.toOther_euclidean,
      Manifold.Orientation.preserves_toOther_iff] at ho
  · ext z
    constructor
    · rintro ⟨⟨w, -, rfl⟩, hw⟩
      rw [(hP w).1 hw]
      exact h0
    · rintro rfl
      exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one, h0⟩, hx⟩
  · refine (hγ _).trans (congrArg φ ?_)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

namespace DecoratedSurface

variable {r : ℕ} (S : DecoratedSurface r)

/-- A numbering of the marked points. -/
def markEquiv : Fin (Nat.card S.marks) ≃ S.marks :=
  haveI := S.finite_marks.to_subtype
  (Finite.equivFin S.marks).symm

/-- The `i`-th marked point. -/
def mark (i : Fin (Nat.card S.marks)) : MarkedPoint r S.surface :=
  (S.markEquiv i).1

/-- The numbered points are marked points. -/
theorem mark_mem (i : Fin (Nat.card S.marks)) : S.mark i ∈ S.marks :=
  (S.markEquiv i).2

/-- Every marked point has a number. -/
theorem exists_mark_eq {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) : ∃ i, S.mark i = p :=
  ⟨S.markEquiv.symm ⟨p, hp⟩, congrArg Subtype.val (S.markEquiv.apply_symm_apply ⟨p, hp⟩)⟩

/-- The positions of the numbered points are those of the marked points. -/
theorem range_mark_pt : range (fun i => (S.mark i).pt) = MarkedPoint.pt '' S.marks := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, S.mark_mem i, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    exact ⟨i, rfl⟩

/-- The complement of the numbered points in the complement of the marked points. -/
def markCompl : C(↥(range fun i => (S.mark i).pt)ᶜ, ↥(MarkedPoint.pt '' S.marks)ᶜ) :=
  ⟨fun v => ⟨v.1, fun h => v.2 (S.range_mark_pt.ge h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map of complements respects the base points. -/
theorem mapsTo_markCompl :
    MapsTo S.markCompl (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) :=
  fun _ h => h

/-- The base points correspond to the components. -/
theorem bijective_component_base :
    Function.Bijective fun i => (ConnectedComponents.mk (S.base i) :
      ConnectedComponents S.surface.carrier) := by
  refine ⟨fun i j h => ?_, fun c => ?_⟩
  · obtain ⟨k, -, hk⟩ := S.existsUnique_base (S.base j)
    exact (hk i (ConnectedComponents.coe_eq_coe'.1 h)).trans (hk j mem_connectedComponent).symm
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi, -⟩ := S.existsUnique_base x
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2 hi⟩

/-- The value of the class on a meridian of the other part of the library is the prescribed one. -/
theorem evalLoop_meridian (i : Fin (Nat.card S.marks))
    {γ : C(Circle, ↥(range fun i => (S.mark i).pt)ᶜ)}
    (hγ : Canon.IsPointMeridian S.surface.toOther (range fun i => (S.mark i).pt) (S.mark i).pt γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
        (FundamentalGroup.circleLoop (S.markCompl.comp γ)) S.cohomologyClass =
      if (S.mark i).positive then -(S.mark i).degree else (S.mark i).degree := by
  have hγ' : Canon.IsPointMeridian S.surface.toOther (MarkedPoint.pt '' S.marks) (S.mark i).pt
      (S.markCompl.comp γ) := by
    obtain ⟨φ, hl, hi, ho, hP, h0, hw⟩ := hγ
    refine ⟨φ, hl, hi, ho, fun x => ?_, h0, hw⟩
    rw [← S.range_mark_pt]
    exact hP x
  obtain ⟨y, δ, hδ, hval⟩ := S.exists_loop _ (S.mark_mem i)
  rw [← hval]
  exact evalLoop_eq_of_positive_loops
    (isPositiveLoopAround_circleLoop (mem_image_of_mem _ (S.mark_mem i)) hγ') hδ _ _

variable [r.AtLeastTwo]

/-- **A decorated surface read in the other part of the library**, its points numbered by `markEquiv`. -/
@[reducible]
def toOther : Canon.DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface.toOther
  numComponents := S.numComponentsB
  basePoint := S.base
  bijective_component := S.bijective_component_base
  numPoints := Nat.card S.marks
  point i := ⟨(S.mark i).pt, if (S.mark i).positive then (S.mark i).vec else -(S.mark i).vec⟩
  vector_ne_zero i := by
    have h := (S.mark i).vec_ne_zero
    show (if (S.mark i).positive then (S.mark i).vec else -(S.mark i).vec) ≠ 0
    split_ifs
    · exact h
    · exact neg_ne_zero.2 h
  injective_point i j h := S.markEquiv.injective
    (Subtype.ext (S.injOn_pt (S.mark_mem i) (S.mark_mem j) h))
  point_ne_basePoint i j h := S.base_notMem j ⟨_, S.mark_mem i, h⟩
  sign i := !(S.mark i).positive
  colour i := Bridge.toOtherObj (S.mark i).colour
  omega := -Canon.RelativeCohomologyOne.map S.markCompl S.mapsTo_markCompl
    (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ S.cohomologyClass)
  omega_meridian i γ hγ := by
    rw [map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
      Canon.singularHomologyMap_loopHomologyClass,
      relativeCohomology.toHomologyHom_equivOther_loopHomologyClass, S.evalLoop_meridian i hγ,
      Bridge.weightDegree_toOtherObj]
    have h := (S.mark i).hasDegree
    cases (S.mark i).positive <;> simpa using h

/-- The marked points of the image are the marked points. -/
theorem points_toOther : S.toOther.points = MarkedPoint.pt '' S.marks :=
  S.range_mark_pt

end DecoratedSurface

end CGP

end
