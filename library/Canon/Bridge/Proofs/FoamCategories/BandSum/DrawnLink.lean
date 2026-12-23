/-
Framed tangle diagrams without ends that draw a framed link.
-/
import Canon.Bridge.Proofs.FoamCategories.BandSum.RedirectedWords
import Canon.Lemmas.Links2.Proofs.SlicedTangle.FramedTangle
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Recolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedTransport

/-!
# Diagrams of framed links with named components

A framed tangle diagram without ends draws a framed link in space when the link projects to it, with
the blackboard framing, and the names of the strands are those of the components.

## Main definitions

* `FoamCat.FramedTangle.Draws`
-/

open Canon (SpatialFramedLink SlicedTangle TangleEnd)
open Canon.SlicedTangle
open Published2.Links.SlicedTangle (layerEquiv noCouponEquiv)

namespace FoamCat

variable {r : ℕ}

/-- The framed tangle diagram `T` without ends *draws* the framed link `F` in space, whose component
`k` has the name `α k`: the link is isotopic to one that projects to the diagram with the blackboard
framing, and the strands of the diagram are named and directed like the components. -/
def FramedTangle.Draws (T : FramedTangle r [] []) (F : SpatialFramedLink)
    (α : Fin F.numComponents ≃ Fin r) : Prop :=
  ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
    d.IsNumberedDiagram ∧ T.layers = (d.slices.map (Slice.colourStrands fun k => some (α k))).map
      (layerEquiv (.refl _) (noCouponEquiv _))

namespace FramedTangle

variable {T : FramedTangle r [] []} {F G : SpatialFramedLink} {α : Fin F.numComponents ≃ Fin r}

theorem Draws.of_isIsotopicVia (h : T.Draws F α) {σ : Fin F.numComponents ≃ Fin G.numComponents}
    (hσ : F.IsIsotopicVia G σ) : T.Draws G (σ.symm.trans α) := by
  obtain ⟨d, hd, hT⟩ := h
  refine ⟨_, hd.colourStrands_of_isIsotopicVia hσ, hT.trans (congrArg (List.map _) ?_)⟩
  rw [SlicedTangle.colourStrands, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, ← Slice.redirect_false, Slice.redirect_redirect]
  congr 1
  · funext k
    simp

end FramedTangle

end FoamCat
