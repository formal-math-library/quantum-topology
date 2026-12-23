/-
The flow on the closed manifold in which a side flow of a knot exterior is completed.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FloerAnalysis.Diagram
import Canon.Knot.Tube
import Canon.Lemmas.Knot.Circle
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Middle

/-!
# Closing the side flow of a knot exterior

The side outside a tube of a knot, with two meridians as sutures, carries a side flow.  Completed
by a source and a sink on the knot it becomes a flow with one source and one sink which carries
the knot; a doubly pointed diagram is read on its middle surface.  This file says what the
completed flow and the reading are.

## Main definitions

* `Canon.Sutured.IsExteriorSide`: a side is the outside of a tube, with the two meridians at the
  angles `± π / 2` as sutures, negative next to the angle `0`.
* `Canon.Sutured.FilledFlow`: a flow that completes a side flow.
* `Canon.Sutured.FilledFlow.Reading`: a pointed diagram on a middle surface of such a flow.
-/

noncomputable section

open Set Filter Module Function
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}

/-- The side `0 ≤ h` is the outside of the tube of radius `r`, and near it the function on the edge
is minus the cosine of the angle along the knot. -/
structure IsExteriorSide (T : Knot.Tube K) (r : ℝ) (h s : M.carrier → ℝ) : Prop where
  radius_pos : 0 < r
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  height_eq : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 * r → h (T.toFun 0 (t, w)) = ‖w‖ ^ 2 - r ^ 2
  sign_eq : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 2 * r → s (T.toFun 0 (t, w)) = -Real.cos t
  height_pos : ∀ x, (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ r → T.toFun 0 (t, w) ≠ x) → 0 < h x

/-- A flow with one source and one sink which completes a side flow: it carries the knot, agrees
with the side flow on the side and has no other saddles, and an orbit which is outside the side
stays there in the direction given by the sign. -/
structure FilledFlow (K : Knot.Link (𝓡 3) M.carrier 1) {h s : M.carrier → ℝ}
    (F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s) where
  /-- The flow. -/
  flow : HeegaardFlow M
  /-- A middle surface of the flow. -/
  middle : flow.MiddleSurface
  carries : flow.toLinearZeroFlow.CarriesKnot (K.toCircle 0)
  field_eq : ∀ x, 0 ≤ h x → flow.field x = F.field x
  zeros_one : (flow.zeros 1 : Set M.carrier) = range F.low
  zeros_two : (flow.zeros 2 : Set M.carrier) = range F.high
  knot_outside : ∀ z, h (K.toCircle 0 z) < 0
  forward_outside : ∀ x, h x ≤ 0 → 0 ≤ s x → ∀ t, 0 ≤ t → h (flow.flow t x) ≤ 0
  backward_outside : ∀ x, h x ≤ 0 → s x ≤ 0 → ∀ t, t ≤ 0 → h (flow.flow t x) ≤ 0

namespace FilledFlow

variable {h s : M.carrier → ℝ} {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s}
  (G : FilledFlow K F)

/-- A pointed diagram on the middle surface of a filled flow: the lower circles are the feet of
the orbits out of the zeros of index one, the upper circles those of the orbits into the zeros of
index two, the basepoints are the feet of the two arcs of the knot, and a positive frame of the
surface followed by the field is positive in the manifold. -/
structure Reading (D : FloerAnalysis.PointedDiagram) (z : Fin D.k → D.Surface) where
  /-- The identification of the surfaces. -/
  foot : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ G.middle.surface.carrier
  /-- The zero of a lower circle. -/
  lowIndex : Fin D.d ≃ Fin F.size
  /-- The zero of an upper circle. -/
  highIndex : Fin D.d ≃ Fin F.size
  k_eq : D.k = 1
  lower_eq : ∀ i, foot '' range (D.lower i) = G.middle.comingFrom (F.low (lowIndex i))
  upper_eq : ∀ i, foot '' range (D.upper i) = G.middle.reverse.comingFrom (F.high (highIndex i))
  w_eq : ∀ m, foot (D.w m) = G.middle.upperFoot (K.toCircle 0)
  z_eq : ∀ m, foot (z m) = G.middle.lowerFoot (K.toCircle 0)
  frame : ∀ p, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (G.middle.collar (foot p, 0))),
    (∀ k, b k =
      ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (foot q, 0)) p (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (foot q, 0)) p Complex.I,
        G.flow.field (G.middle.collar (foot p, 0))] (Fin.cast finrank_euclideanSpace_fin k)) ∧
      b.orientation =
        (Manifold.Orientation.ofOther M.orientation).toFun (G.middle.collar (foot p, 0))

end FilledFlow

end Canon.Sutured

end
