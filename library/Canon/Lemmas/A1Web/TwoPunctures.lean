/-
A1-webs on the twice-punctured half-plane: two circles exchanged by a diffeomorphism of the
surface and by no isotopy.
-/
import Canon.Lemmas.A1Web.Closed
import Canon.Lemmas.SurfaceDiagram.TwoPunctures

/-!
# Webs on the twice-punctured half-plane

A round circle in an open subset of the half-plane is an A1-web of the open subset, and it is
reduced when the open subset misses its centre.  On the twice-punctured half-plane
`Skein.SurfaceDiagram.TwoPunctures.surface`, the half-plane without the points `(2, 0)` and
`(2, 3)`, the circles of radius `1` about the two punctures are reduced webs, and they are not
isotopic, although the reflection `(x, y) ↦ (x, 3 - y)` of the surface exchanges them: an
isotopy starts at the identity.

## Main results

* `Skein.A1WebSpace.isWeb_preimage_circle`, `Skein.A1WebSpace.isReduced_preimage_circle`: round
  circles in open subsets of the half-plane as webs.
* `Skein.A1WebSpace.not_isotopic_cores`: the circles about the two punctures of the
  twice-punctured half-plane are not isotopic webs.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.A1WebSpace

open SurfaceDiagram

variable {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)} {a : ℝ}

/-- A round circle in an open subset of the half-plane is an A1-web of the open subset without
marked points: it has no end. -/
theorem isWeb_preimage_circle (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) :
    IsWeb (∅ : Set U) (Subtype.val ⁻¹' Circle.circle a : Set U) noMark := by
  refine ⟨?_, fun p hp => Or.inl (isArcAt_preimage_val (Circle.isArcAt_circle hp)),
    fun _ _ => rfl, fun p => ⟨fun hp => ?_, fun hp => absurd hp (notMem_empty p)⟩⟩
  · rw [← range_circleLoop hU]
    exact isCompact_range (circleLoop U a hU).continuous
  · exact absurd (isArcAt_preimage_val (Circle.isArcAt_circle hp.mem))
      (not_isArcAt_of_isEndAt hp)

/-- A round circle about a point that an open subset of the half-plane misses is a reduced web
of the open subset: it has no crossing, and it bounds no disc, because the radial projection
from the missing point retracts the open subset onto it. -/
theorem isReduced_preimage_circle (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2)))
    (hU' : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) :
    (Web.mk _ _ (isWeb_preimage_circle hU)).IsReduced := by
  refine ⟨fun p hc => ?_, fun p hp hC => ?_⟩
  · exact not_isCrossingAt_of_isArcAt
      (isArcAt_preimage_val (Circle.isArcAt_circle (a := a) hc.mem)) _ hc
  · have hconn : IsPreconnected (Subtype.val ⁻¹' Circle.circle a : Set U) := by
      rw [← range_circleLoop hU]
      exact isPreconnected_range (circleLoop U a hU).continuous
    have hc := hC.isContractibleCurve
    rw [show (Web.mk _ _ (isWeb_preimage_circle hU)).carrier =
      Subtype.val ⁻¹' Circle.circle a from rfl, hconn.connectedComponentIn hp,
      ← range_circleLoop hU] at hc
    exact Surface.not_isContractibleCurve_of_retraction (circleLoop U a hU)
      (isEmbedding_circleLoop hU) (Circle.ofNonzero.comp (circleDirection U a hU'))
      (ofNonzero_circleDirection_circleLoop hU hU') hc

open SurfaceDiagram.TwoPunctures in
/-- The circles about the two punctures of the twice-punctured half-plane are not isotopic
webs: the first circle goes once round the first puncture, the second does not. -/
theorem not_isotopic_cores
    (h : IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 0) noMark)
    (h' : IsWeb (∅ : Set surface) (Subtype.val ⁻¹' Circle.circle 3) noMark) :
    ¬ (Web.mk _ _ h).Isotopic (Web.mk _ _ h') := by
  rintro ⟨Φ, h1, h0, -, him, -⟩
  exact not_exists_isotopy_cores ⟨Φ, h1, h0, him⟩

end Skein.A1WebSpace
