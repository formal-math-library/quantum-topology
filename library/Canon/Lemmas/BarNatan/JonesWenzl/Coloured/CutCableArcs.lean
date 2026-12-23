/-
The arcs of a cut cable on the darts of triples.
-/
import Canon.Lemmas.FurtherNotions.CutCable.CutBands

/-!
# The arcs of a cut cable

The marked points of a cut cable are the darts of the cable, given by their triples, and the
points of the boxes.  A dart on no cut keeps its arc of the cable, and a box is joined to the two
sides of the cut.

## Main results

* `Diagram.PD.cutBand_eq_some`, `Diagram.PD.cutBand_eq_none`: the band cut by a box.
* `Diagram.PD.cutCable_pair_cableEnd`: an arc that is not cut.
* `Diagram.PD.cutCable_pair_boxBottom`, `Diagram.PD.cutCable_pair_boxTop`: the arcs
  at a box.
-/

open BarNatan

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ}
  {hn : ∀ i, 0 < n i} {cut : P.CutPoints o}

/-- The marked point of a cut cable at the dart of the cable with the given triple. -/
def cableEnd (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (x : (P.Crossing × ℕ × ℕ) × ZMod 4)
    (hx : P.CableValid (colourMult e n) x.1) :
    ArcEnd (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0 :=
  ArcDiagram.cutOld n (dartEnd (P.cableDart (colourMult e n) x hx))

/-- The marked points at equal triples are equal. -/
theorem cableEnd_congr {x y : (P.Crossing × ℕ × ℕ) × ZMod 4}
    {hx : P.CableValid (colourMult e n) x.1} {hy : P.CableValid (colourMult e n) y.1}
    (h : x = y) : cableEnd e n x hx = cableEnd e n y hy := by
  subst h
  rfl

/-- Every dart of a cable is given by its triple. -/
theorem exists_eq_dartEnd_cableDart (u : ArcEnd (Fin (P.cable (colourMult e n)).numCrossings)
    (fun _ => 4) 0) :
    ∃ x hx, u = dartEnd (P.cableDart (colourMult e n) x hx) := by
  rcases u with q | ⟨c, i⟩
  · exact q.elim0
  refine ⟨(P.cableTriple (colourMult e n) c, (i : ZMod 4)), P.cableTriple_valid _ c, ?_⟩
  refine congrArg (fun c => (Sum.inr ⟨c, i⟩ :
    ArcEnd (Fin (P.cable (colourMult e n)).numCrossings) (fun _ => 4) 0)) ?_
  exact P.cableTriple_injective _
    ((cableTriple_cableDart (P.cableTriple (colourMult e n) c, (i : ZMod 4)) _).symm)

variable (e n hn cut) in
/-- The number of strands of the band cut by the box of a component with crossings. -/
theorem strandMult_cutDart {j : Fin k} {q : Quotient P.componentSetoid}
    (hq : e.symm j = Sum.inl q) : P.strandMult (colourMult e n) (cut.dart q) = n j := by
  rw [strandMult, componentOf, cut.mk_dart, show (Sum.inl q : P.Component) = e.symm j from hq.symm]
  simp only [colourMult, Equiv.apply_symm_apply]

/-- **The band of a component with crossings** is cut at its cut point. -/
theorem cutBand_eq_some {j : Fin k} {q : Quotient P.componentSetoid}
    (hq : e.symm j = Sum.inl q) : cutBand e n hn cut j = some fun p : Fin (n j) =>
      dartEnd (cutDart e n hn (cut.dart q) p
        (p.isLt.trans_eq (strandMult_cutDart e n cut hq).symm)) := by
  unfold cutBand
  split
  · next q' hq' =>
    obtain rfl : q' = q := Sum.inl_injective (hq'.symm.trans hq)
    rfl
  · next l hl => exact absurd (hq.symm.trans hl) Sum.inl_ne_inr

/-- **A component without crossings** has no band. -/
theorem cutBand_eq_none {j : Fin k} {l : Fin P.loops} (hl : e.symm j = Sum.inr l) :
    cutBand e n hn cut j = none := by
  unfold cutBand
  split
  · next q hq => exact absurd (hq.symm.trans hl) Sum.inl_ne_inr
  · rfl

/-- **An arc away from the cuts** is an arc of the cable. -/
theorem cutCable_pair_cableEnd {x : (P.Crossing × ℕ × ℕ) × ZMod 4}
    (hx : P.CableValid (colourMult e n) x.1)
    (h : ∀ (q : Quotient P.componentSetoid) (p : ℕ),
      p < P.strandMult (colourMult e n) (cut.dart q) →
        x ≠ P.cableEntry (colourMult e n) (cut.dart q) p ∧
          P.cableEdge (colourMult e n) x ≠ P.cableEntry (colourMult e n) (cut.dart q) p) :
    (cutCable e n hn cut).pair (cableEnd e n x hx) =
      cableEnd e n (P.cableEdge (colourMult e n) x) (P.cableEdge_valid _ x hx) := by
  unfold cableEnd
  rw [FurtherNotions.CutCable.cutCable_pair]
  refine (ArcDiagram.cutPair_of_not_cut (isParallel_cutBand e n hn cut).isCut
    (x := dartEnd (P.cableDart (colourMult e n) x hx)) (fun z hz => ?_) fun z hz => ?_).trans ?_
  · obtain ⟨q, -, hp, he⟩ := exists_of_cutPoint_cutBand hz
    exact (h q z.2 hp).1 (cableDart_inj.1 (dartEnd_injective he))
  · obtain ⟨q, -, hp, he⟩ := exists_of_cutPoint_cutBand hz
    rw [ofPD_pair_dartEnd, cable_edge_cableDart] at he
    exact (h q z.2 hp).2 (cableDart_inj.1 (dartEnd_injective he))
  · rw [ofPD_pair_dartEnd, cable_edge_cableDart]

/-- **The bottom of a box** receives the given ends. -/
theorem cutCable_pair_boxBottom {j : Fin k} {q : Quotient P.componentSetoid}
    (hq : e.symm j = Sum.inl q) (p : Fin (n j)) :
    (cutCable e n hn cut).pair (ArcDiagram.cutBox n _ 0 j (ArcDiagram.boxBottom p)) =
      cableEnd e n (P.cableEntry (colourMult e n) (cut.dart q) p)
        (P.cableEntry_valid _ _ _ (inCable_colourMult e n hn _)
          (p.isLt.trans_eq (strandMult_cutDart e n cut hq).symm)) := by
  rw [FurtherNotions.CutCable.cutCable_pair]
  exact ArcDiagram.cutPair_boxBottom (isParallel_cutBand e n hn cut).isCut (cutBand_eq_some hq) p

/-- **The top of a box** receives the ends beyond the cut. -/
theorem cutCable_pair_boxTop {j : Fin k} {q : Quotient P.componentSetoid}
    (hq : e.symm j = Sum.inl q) (p : Fin (n j)) :
    (cutCable e n hn cut).pair (ArcDiagram.cutBox n _ 0 j (ArcDiagram.boxTop p)) =
      cableEnd e n
        (P.cableEdge (colourMult e n) (P.cableEntry (colourMult e n) (cut.dart q) p))
        (P.cableEdge_valid _ _ (P.cableEntry_valid _ _ _ (inCable_colourMult e n hn _)
          (p.isLt.trans_eq (strandMult_cutDart e n cut hq).symm))) := by
  rw [FurtherNotions.CutCable.cutCable_pair]
  refine (ArcDiagram.cutPair_boxTop (isParallel_cutBand e n hn cut).isCut (cutBand_eq_some hq)
      p).trans ?_
  rw [ofPD_pair_dartEnd, cutDart, cable_edge_cableDart]
  rfl

/-- **A box without a band** stands on circles. -/
theorem cutCable_pair_box_none {j : Fin k} {l : Fin P.loops} (hl : e.symm j = Sum.inr l)
    (p : Fin (n j + n j)) :
    (cutCable e n hn cut).pair (ArcDiagram.cutBox n _ 0 j p) =
      ArcDiagram.cutBox n _ 0 j p.rev := by
  rw [FurtherNotions.CutCable.cutCable_pair]
  exact ArcDiagram.cutPair_cutBox_none (isParallel_cutBand e n hn cut).isCut (cutBand_eq_none hl) p

include hn in
/-- All crossings being kept, an arc leaves the grid of a crossing along the arc of the code. -/
theorem cableExit_colourMult (d : P.Dart) (p : ℕ) :
    P.cableExit (colourMult e n) d p =
      P.cableEntry (colourMult e n) (P.edge d)
        (P.strandMult (colourMult e n) d - 1 - p) := by
  have hnext : P.nextInCable (colourMult e n) d = P.edge d :=
    P.nextInCableAux_eq _ 0 _ _ (Nat.zero_le _) (fun s hs => absurd hs (Nat.not_lt_zero s))
      (inCable_colourMult e n hn _)
  rw [cableExit, hnext]

end PD

end Diagram
