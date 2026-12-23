/-
Marked points of a drawn code over points of the plane.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.KhRTwo.PointAt
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip

/-!
# Marked points over the plane

Over a point of the projection that is no crossing lies one arc of the link, so the marked points
over it name one edge or one free circle of the code.  They are on one circle in every state and
have one signed dot.

## Main results

* `KhRTwo.isOver_pointAt`: the marked point at a parameter lies over its shadow.
* `KhRTwo.IsOver.samePlace`: marked points over one point name one place.
* `KhRTwo.signedDot_eq_of_samePlace`: they have one signed dot.
-/

noncomputable section

open Canon.LinkHomology Canon.LinkDiagram.Drawing Set

namespace KhRTwo

variable {Z : Canon.DrawnDiagram} {p q : MarkedPoint Z.diagram.toUnorientedDiagram} {y : ℝ × ℝ}

/-- Colours of ends kept between crossings give one colour to each place. -/
theorem markColour_eq_of_samePlace {col : Canon.PictureEnd → Bool}
    {circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool} (hcol : Z.link.IsEndColouring col circ)
    (h : Z.diagram.SamePlace p q) : markColour Z col circ p = markColour Z col circ q := by
  have key : ∀ x : Fin Z.diagram.numCrossings × Bool,
      markColour Z col circ (.inl (Z.diagram.edge (x.1, Z.diagram.outSlot x.1 x.2))) =
        markColour Z col circ (.inl (x.1, Z.diagram.outSlot x.1 x.2)) := fun x => by
    obtain ⟨c, b, he, hcomp, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := Z.drawing.next x.1 x.2
    have h := hcol.gap _ _ δ hδ hgap
    rw [hk, curve_add_int, ← hcomp] at h
    rw [he]
    exact (congrArg col (slotEnd_inSlot Z.drawing (c, b))).trans
      ((h.symm.trans (by rw [hcomp])).trans (congrArg col (slotEnd_outSlot Z.drawing x)).symm)
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · obtain ⟨x, hz | hz⟩ := exists_outSlot Z.diagram z
    · rw [hz, key]
    · have h := key x
      rw [← hz, Z.diagram.edge_edge] at h
      exact h.symm

/-- The marked point at a parameter that is no crossing lies over its shadow. -/
theorem isOver_pointAt {i : Fin Z.link.numComponents} {t : ℝ}
    (h : ¬Z.link.IsDoublePoint (i, t)) : IsOver Z (pointAt Z i t) (Z.link.shadow i t) := by
  refine ⟨i, t, rfl, h, fun col circ hcol => ?_⟩
  rcases exists_freeCircle_or_isLast i t with ⟨k, rfl⟩ | ⟨x, hx⟩
  · rw [pointAt_freeCircle]
    exact (hcol.circle _ t true (not_isDoublePoint_freeCircle _ k)).symm
  · rw [pointAt_of_isLast hx]
    obtain ⟨s, hs, hxs, hgap⟩ := hx
    have hlt : s < t := hs.lt_of_ne fun e => h (e ▸ (isDoublePoint_iff_strand _).2 ⟨x, hxs⟩)
    obtain ⟨rfl, k, hk⟩ := hxs
    have key := hcol.gap _ _ _ (sub_pos.2 hlt) fun w hw => hgap w ⟨hw.1, by linarith [hw.2]⟩
    rw [show s = (Z.drawing.strand x).2 + k from hk, curve_add_int, add_sub_cancel,
      ← hcol.through _ _ h] at key
    exact (congrArg col (slotEnd_outSlot Z.drawing x)).trans key

/-- **Marked points over one point name one place.** -/
theorem IsOver.samePlace (hp : IsOver Z p y) (hq : IsOver Z q y) : Z.diagram.SamePlace p q := by
  classical
  obtain ⟨i, s, hs, hd, hp⟩ := hp
  obtain ⟨j, t, ht, -, hq⟩ := hq
  have hst : Z.link.curve i s = Z.link.curve j t := by
    by_contra hne
    exact hd (isDoublePoint_iff_exists_ne.2 ⟨j, t, ht.trans hs.symm, Ne.symm hne⟩)
  obtain ⟨col, circ, hcol, hmark⟩ := exists_markColour_eq
    (fun r => decide (Z.diagram.SamePlace r q)) fun x =>
      decide_eq_decide.2 ⟨(Canon.LinkDiagram.SamePlace.symm (.inr ⟨x, rfl, rfl⟩)).trans,
        Canon.LinkDiagram.SamePlace.trans (.inr ⟨x, rfl, rfl⟩)⟩
  have h := (hp col circ hcol).trans ((congrArg (fun v => col (v, true)) hst).trans
    (hq col circ hcol).symm)
  rw [hmark, hmark, decide_eq_decide] at h
  exact h.2 (.inl rfl)

/-- Marked points of one place lie over the same points. -/
theorem IsOver.of_samePlace (hp : IsOver Z p y) (h : Z.diagram.SamePlace p q) : IsOver Z q y := by
  obtain ⟨i, s, hs, hd, hp⟩ := hp
  exact ⟨i, s, hs, hd, fun col circ hcol =>
    (markColour_eq_of_samePlace hcol h).symm.trans (hp col circ hcol)⟩

/-- Marked points of one place have one winding colour. -/
theorem windingColour_eq_of_samePlace (h : Z.diagram.SamePlace p q) :
    windingColour Z p = windingColour Z q :=
  (isLeftColouring_windingColour Z).eq_of_samePlace h

/-- Marked points of one place have one signed dot. -/
theorem signedDot_eq_of_samePlace (R : Type*) [CommRing R] (h : Z.diagram.SamePlace p q) :
    signedDot R Z p = signedDot R Z q := by
  rw [signedDot, signedDot, windingColour_eq_of_samePlace h, pointDot_eq_of_samePlace h]

end KhRTwo

end
