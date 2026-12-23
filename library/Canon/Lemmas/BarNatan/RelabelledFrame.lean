/-
Frames of records moved along relabellings.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.RelabelCode
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.Knot.FrameRename

/-!
# Frames along relabellings

A frame of a record is, with the darts renamed, a frame of every relabelling of the record, and if
the record shows the plane diagram of the frame, then so does the relabelled one.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.mapDart`, `frame`;
* `BarNatan.OrientedTangleDiagram.IsRelabelling.isPlaneRecord_frame`.
-/

noncomputable section

open Set Function Diagram

namespace BarNatan.OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

namespace IsRelabelling

variable (h : X.IsRelabelling Y e r π)

/-- The rotation at a crossing, as a residue. -/
def turn (_ : X.IsRelabelling Y e r π) (c : Fin X.numCrossings) : ZMod 4 := r c

/-- The dart that a dart becomes. -/
def mapDart (d : X.toCode.1.Dart) : Y.toCode.1.Dart := (e d.1, d.2 + h.turn d.1)

theorem mapDart_eq_dartOf (d : X.toCode.1.Dart) :
    h.mapDart d = dartOf (TangleDiagram.relabel e r (Sum.inr ⟨d.1, d.2⟩)) := rfl

theorem mapDart_rot (d : X.toCode.1.Dart) :
    h.mapDart (X.toCode.1.rot d) = Y.toCode.1.rot (h.mapDart d) :=
  Prod.ext rfl (add_right_comm d.2 1 (h.turn d.1))

theorem out_mapDart (d : X.toCode.1.Dart) :
    Y.toCode.2.out (h.mapDart d) = X.toCode.2.out d :=
  (congrArg Y.start (inr_dartOf (TangleDiagram.relabel e r (Sum.inr ⟨d.1, d.2⟩)))).trans
    (h.2.2.1 _)

theorem mapDart_symm (d : X.toCode.1.Dart) : h.symm.mapDart (h.mapDart d) = d := by
  refine Prod.ext (e.symm_apply_apply d.1) ?_
  have ht : h.symm.turn (e d.1) = -h.turn d.1 :=
    congrArg (fun c => (-r c : Fin 4)) (e.symm_apply_apply d.1)
  show d.2 + h.turn d.1 + h.symm.turn (e d.1) = d.2
  rw [ht, add_neg_cancel_right]

theorem mapDart_surjective : Surjective h.mapDart := fun d =>
  ⟨(e.symm d.1, d.2 - h.turn (e.symm d.1)),
    Prod.ext (e.apply_symm_apply d.1) (sub_add_cancel d.2 (h.turn (e.symm d.1)))⟩

/-- The frame with the darts renamed. -/
def frame (F : Knot.Frame X.toCode) : Knot.Frame Y.toCode :=
  F.rename h.isIsoVia h.out_dartEquiv π

theorem frame_comp (F : Knot.Frame X.toCode) (d : X.toCode.1.Dart) :
    (h.frame F).comp (h.mapDart d) = F.comp d :=
  congrArg F.comp (h.isIsoVia.dartEquiv.symm_apply_apply d)

theorem frame_par (F : Knot.Frame X.toCode) (d : X.toCode.1.Dart) :
    (h.frame F).par (h.mapDart d) = F.par d :=
  congrArg F.par (h.isIsoVia.dartEquiv.symm_apply_apply d)

theorem frame_loop (F : Knot.Frame X.toCode) (l : Fin X.arcs.loops) :
    ((h.frame F).loop (π l)).1 = (F.loop l).1 :=
  congrArg (fun z => (F.loop z).1) (π.symm_apply_apply l)

/-- If a record shows the plane diagram of a frame, a relabelled record shows that of the moved
frame. -/
theorem isPlaneRecord_frame {F : Knot.Frame X.toCode} (hF : X.IsPlaneRecord F) :
    Y.IsPlaneRecord (h.frame F) := by
  obtain ⟨C, hinj, hcomp, hcov, hbase, hside, hloop⟩ := hF
  obtain ⟨eR, hreg, hb, hs, hl⟩ := h.2.2.2
  refine ⟨C ∘ eR.symm, hinj.comp eR.symm.injective, fun a => hcomp (eR.symm a),
    hcov.trans (iUnion_subset fun a => subset_iUnion_of_subset (eR a) ?_), ?_, fun c p => ?_,
    fun l t => ?_⟩
  · rw [comp_apply, eR.symm_apply_apply]
  · rw [hb, comp_apply, eR.symm_apply_apply]
    exact hbase
  · obtain ⟨d, hd⟩ := h.mapDart_surjective (c, p)
    rw [← hd, h.frame_comp, h.frame_par, h.out_mapDart]
    have hr : Y.region (Sum.inr ⟨c, p⟩) = eR (X.region (Sum.inr ⟨d.1, d.2⟩)) := by
      have hx := hreg (Sum.inr ⟨d.1, d.2⟩)
      rw [← inr_dartOf (TangleDiagram.relabel e r (Sum.inr ⟨d.1, d.2⟩)), ← h.mapDart_eq_dartOf,
        hd] at hx
      exact hx
    rw [hr, comp_apply, eR.symm_apply_apply]
    exact hside d.1 d.2
  · obtain ⟨l, rfl⟩ := π.surjective l
    rw [h.frame_loop, hl, comp_apply, eR.symm_apply_apply]
    obtain ⟨h1, a, ha, hsa, hcl⟩ := hloop l t
    refine ⟨h1, eR a, fun e => ha (eR.injective e), ?_, ?_⟩
    · rw [hs, hsa, Sym2.map_mk]
    · rw [comp_apply, eR.symm_apply_apply]
      exact hcl

end IsRelabelling

end BarNatan.OrientedTangleDiagram

end
