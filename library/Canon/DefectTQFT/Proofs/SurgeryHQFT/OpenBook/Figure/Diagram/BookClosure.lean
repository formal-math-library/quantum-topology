/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookDiagram
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene

/-!
# The closed diagrams on the screen of a book

The screen of a book comes with one isotopy of space.  For every colouring of the closed braid for
which the screen shows the dual graph with the slots, the diagram of the screen with all ribbons in
their directions closes up by the round closure to the image under this isotopy of the braid and
the dual graph at its book points.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_bookClosure`: the screen, the isotopy and
  the diagrams.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory RibbonGraphB Manifold
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages (bookLayering bookFlips bookWord rowTable bookSchedule allLetters PageStrand)
open Cell (BookShears BookChoices BookScene IsShownBy straightFigure leaves facePorts shownCurve
  shownFrame shownPlaque)
open Coordinates (bookSpot seamBoundary)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G}
  {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

/-- **The closed diagrams on the screen of a book**, one screen and one isotopy for all colourings
`Y` of the closed braid: the boundary is the row at the seam in the colours `colS`, and the diagram
runs every ribbon in its direction, with the pieces and coupons of the flips. -/
theorem exists_bookClosure (P : Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {s : BookShears w} {slack : ℝ}
    (C : BookChoices s slack)
    {Cs : Fin (bookLayering w).flips → Set (page n)} {hf : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs hf)
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (D : ((P.system hh hB).map e he).DualData Cat) :
    ∃ (ec : Fin P.m ≃ ReshetikhinTuraev.Component w) (E : BookScene C)
      (Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ k, (Braid.strandPerm w).SameCycle
        (P.base (ec.symm (ReshetikhinTuraev.Component.mk w k))) k) ∧
      IsSupportedFamily univ Φ ∧
      (∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
        Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u)) ∧
      IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime ∧
      ∀ (Y : Fin P.m → Cat) (colS : PageStrand n → Cat),
        (∀ k, colS (.inr k) = Y (ec.symm (ReshetikhinTuraev.Component.mk w k))) →
        ∀ hshown : IsShownBy (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
          C.straighten C.depth E.margin E.scale E.map E.slot (fun m j => D.obj (m, j))
          (fun m => Arrow.mk (D.coupon m)) false (fun k => colS (.inr k)) (seamBoundary colS)
          (seamBoundary colS),
        (seamBoundary colS).IsCentred ∧
        ∃ (Dg : Diagram (seamBoundary colS) (seamBoundary colS))
          (Q : Dg.ShowsPieces (shownCurve (centres (bookWord w) ∘ (bookSchedule w).time)
            (bookFlips w) C.straighten C.depth E.margin E.map E.slot))
          (K : Fin (bookFlips w).length ≃ Fin Dg.graph.coupons),
          Dg.IsFrontPicture ∧
          ((∀ q, IsInFront (hshown.diagram.strand q) (hshown.diagram.framing q) ∨
              HasPassage (hshown.diagram.strand q) (hshown.diagram.framing q)) →
            ∀ q, IsInFront (Dg.strand q) (Dg.framing q) ∨
              HasPassage (Dg.strand q) (Dg.framing q)) ∧
          (∀ r, Dg.graph.dir r = true) ∧
          (∀ p, Q.forward p =
              Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) (fun _ => false) p ∧
            Dg.colouring.ribbon (Q.ribbon p) =
              Sum.elim (fun a => D.obj (a.1, a.2)) (fun k => colS (.inr k)) p ∧
            ∀ u ∈ Icc (0 : ℝ) 1, Dg.framing (Q.ribbon p) (Q.time p u) =
              shownFrame (κ := Fin n) (centres (bookWord w) ∘ (bookSchedule w).time)
                (bookFlips w) C.straighten C.depth E.margin E.scale E.map p u) ∧
          (∀ m, Dg.plaque (K m) = shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time)
              (bookFlips w) C.straighten E.map m ∧
            Arrow.mk (Dg.colouring.coupon (K m)) = Arrow.mk (D.coupon m) ∧
            ∀ top, Dg.graph.legs (K m) top = (facePorts (bookFlips w)[m.1].positive top).map
              fun j => (Q.ribbon (Sum.inl (m, j)), !top)) ∧
          (Dg.figure ⊔ (seamBoundary colS).cylinder.map (stretchHeight 1 3)).map
              (boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 E.boxTime) =
            (linkFigure P.link Y ⊔
              (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n)
                (bookFlips w) C.straighten (fun m j => D.obj (m, j))
                (fun m => Arrow.mk (D.coupon m))
                (((bookLayering w).withHeights hh).colour fun a => D.obj a)).map
                  (bookSpot (allLetters n) w (bookSchedule w).time)).map (Φ 1) := by
  obtain ⟨ec, hec⟩ := Cell.exists_componentEquiv P
  obtain ⟨E, Φ, hΦ, hvert, hstrand, hgerm, -⟩ :=
    Cell.exists_bookScene C (lk := P.link) P.isClosedBraidFrom
  refine ⟨ec, E, Φ, hec, hΦ, hvert, E.isBox, fun Y colS hY hshown =>
    ⟨Coordinates.seamBoundary_isCentred colS, ?_⟩⟩
  obtain ⟨Dg, Q, K, hfig, hfront, hrule, hdir, hpiece, hcoupon⟩ := hshown.exists_relabelled
  refine ⟨Dg, Q, K, hfront, hrule, hdir, hpiece, hcoupon, ?_⟩
  have hl := Cell.bookFlips_pos w
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 hl
  have hm : E.margin ≤ 1 / (10 * (bookFlips w).length) := by
    have e : 1 / (10 * ((bookFlips w).length : ℝ)) =
        8 / 10 * (1 / (8 * (bookFlips w).length)) := by ring
    linarith [E.margin_lt, E.seamTime_le, E.seamTime_pos]
  have hcol : (fun k => colS (.inr k)) =
      fun k => Y (ec.symm (ReshetikhinTuraev.Component.mk w k)) := funext hY
  revert hfig hpiece
  clear hrule
  revert hshown
  rw [hcol]
  intro hshown hfig hpiece
  exact P.map_boxMap_bookDiagram hB C.straightening hh D E.isMoved E.seamTime_pos
    E.seamTime_le_quarter E.margin_pos hm E.margin_lt.le hl C.duration_pos C.duration_lt
    (fun t ht htn y => (Cell.abs_columnDepth_le _ _ C.width_pos C.duration_pos C.duration_le
      E.seamTime_le C.column_le ht y).2 htn)
    hΦ hvert hstrand hgerm E.isBox E.boxTime_eq hec rfl
    (Coordinates.seamBoundary_isCentred colS) hshown hfig

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
