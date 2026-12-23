/-
The decorated surface in the middle of the surgered cylinder.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Cut
import Canon.Lemmas.Bordism.CarriedLagrangian

/-!
# The middle decorated surface

The cut and capped surface carries the marked points of the surface, moved by the identification
off the curve, and the centres of the two caps: of one colour, positive on the first cap only,
framed along the first coordinate of the tube of the new core.  Its Lagrangian subspace is the one
carried forwards through the half below.

## Main definitions

* `DGGPR.Spanning.BandSurgery.LevelCut.centreMark`, `DGGPR.Spanning.BandSurgery.LevelCut.pushMark`.
* `DGGPR.Spanning.BandSurgery.LevelCut.middle`: the middle decorated surface.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning.BandSurgery

open Canon.SimpleClosedCurve.CutAndCap (capMap injective_capMap isLocalDiffeomorph_capMap)

variable {C : Type u} {S : DecoratedSurface C}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {B : BandSurgery S}
  {c : γ.CutAndCap}

/-- The marked points lie off the curve. -/
theorem mark_notMem_curve (hc : c.band = B.band) {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    p.pt ∉ γ.range := by
  rintro ⟨t, ht⟩
  have e : B.band (t, 0) = p.pt := (congrFun hc (t, 0)).symm.trans ((c.band_core t).trans ht)
  by_cases hpm : p = B.mark
  · exact B.band_ne_core (by norm_num : (1 / 2 : ℝ) ≠ 0) t
      (B.band_mark.trans ((congrArg MarkedPoint.pt hpm).symm.trans e.symm))
  · exact B.notMem_range p hp hpm ⟨(t, 0), e⟩

namespace LevelCut

variable (c) in
/-- The centre of a cap as a marked point. -/
def centreMark (G : C) (b : Bool) : MarkedPoint C (cutSurface c) where
  pt := capMap c (b, 0)
  positive := b
  vec := mfderiv (𝓡 2) (𝓡 2) (fun v => capMap c (b, v)) 0
    (Complex.orthonormalBasisOneI.repr (1 : ℂ))
  vec_ne_zero := fun h => by
    have hi : Injective (mfderiv (𝓡 2) (𝓡 2) (fun v => capMap c (b, v)) 0) :=
      ((isLocalDiffeomorph_capMap (c := c) b 0).mfderivToContinuousLinearEquiv (by simp)).injective
    have e : Complex.orthonormalBasisOneI.repr (1 : ℂ) = (0 : EuclideanSpace ℝ (Fin 2)) :=
      hi (h.trans (map_zero _).symm)
    exact one_ne_zero (α := ℂ) (Complex.orthonormalBasisOneI.repr.map_eq_zero_iff.1 e)
  colour := G

variable (c) in
/-- A marked point off the curve, moved to the cut and capped surface. -/
def pushMark (p : MarkedPoint C S.surface) (hp : p.pt ∉ γ.range) :
    MarkedPoint C (cutSurface c) where
  pt := c.toFun p.pt
  positive := p.positive
  vec := mfderiv (𝓡 2) (𝓡 2) c.toFun p.pt p.vec
  vec_ne_zero := fun h => p.vec_ne_zero
    ((c.preservesOrientationAt p.pt hp).bijective.1 (h.trans (map_zero _).symm))
  colour := p.colour

theorem injOn_pushMark {p q : MarkedPoint C S.surface} (hp : p ∈ S.marks) (hq : q ∈ S.marks)
    (hp' : p.pt ∉ γ.range) (hq' : q.pt ∉ γ.range) (h : c.toFun p.pt = c.toFun q.pt) : p = q :=
  S.injOn_pt hp hq (c.leftInvOn.injOn hp' hq' h)

theorem toFun_ne_centre {x : S.surface.carrier} (hx : x ∉ γ.range) (b : Bool) :
    c.toFun x ≠ capMap c (b, 0) := fun h => by
  refine c.mapsTo_toFun hx ?_
  cases b
  · exact Or.inr h
  · exact Or.inl h

/-- The marked points of `S`, moved. -/
def pushedMarks (hc : c.band = B.band) : Set (MarkedPoint C (cutSurface c)) :=
  range fun p : ↥S.marks => pushMark c p.1 (B.mark_notMem_curve hc p.2)

/-- The middle decorated surface. -/
@[reducible]
def middle (K : LevelCut B c) (hc : c.band = B.band) (G : C) : DecoratedSurface C where
  surface := cutSurface c
  lagrangian := K.lower.pushLagrangian S.lagrangian
  isLagrangian := ⟨(cutSurface c).otherCupForm,
    (cutSurface c).isIntersectionForm_otherCupForm,
    K.lower.isLagrangianB_pushLagrangian S.surface.isIntersectionForm_otherCupForm
      (cutSurface c).isIntersectionForm_otherCupForm
      (S.isLagrangian.of_isCupPairing S.surface.isIntersectionForm_otherCupForm)⟩
  marks := pushedMarks hc ∪ range (centreMark c G)
  finite_marks :=
    have := S.finite_marks.to_subtype
    (finite_range _).union (finite_range _)
  injOn_pt := by
    rintro _ (⟨p, rfl⟩ | ⟨b, rfl⟩) _ (⟨q, rfl⟩ | ⟨b', rfl⟩) h
    · exact congrArg (fun r : ↥S.marks => pushMark c r.1 (B.mark_notMem_curve hc r.2))
        (Subtype.ext (injOn_pushMark p.2 q.2 (B.mark_notMem_curve hc p.2)
          (B.mark_notMem_curve hc q.2) h))
    · exact absurd h (toFun_ne_centre (B.mark_notMem_curve hc p.2) b')
    · exact absurd h.symm (toFun_ne_centre (B.mark_notMem_curve hc q.2) b)
    · change capMap c (b, 0) = capMap c (b', 0) at h
      exact congrArg (centreMark c G) (congrArg Prod.fst (injective_capMap (c := c) h))

end LevelCut

end DGGPR.Spanning.BandSurgery

end
