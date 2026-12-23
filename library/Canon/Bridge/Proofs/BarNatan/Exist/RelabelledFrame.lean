/-
The product cobordisms that realise relabellings of records.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.IsotopyStep
import Canon.Bridge.Proofs.BarNatan.RelabelStep
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.RelabelledFrame

/-!
# Frames along relabellings

A frame of a record is, with the darts renamed, a frame of every relabelling of the record, and
the product over its link is the elementary cobordism of the relabelling.

## Main results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.isRealizedBy_frame`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Diagram

namespace BarNatan.OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

namespace IsRelabelling

variable (h : X.IsRelabelling Y e r π)

theorem frame_dartPoint (F : Knot.Frame X.toCode) (d : X.toCode.1.Dart) :
    (h.frame F).dartPoint (h.mapDart d) = F.dartPoint d := by
  unfold Knot.Frame.dartPoint
  rw [h.frame_comp, h.frame_par]
  rfl

theorem frame_dartDir (F : Knot.Frame X.toCode) (d : X.toCode.1.Dart) :
    (h.frame F).dartDir (h.mapDart d) = F.dartDir d := by
  unfold Knot.Frame.dartDir
  rw [h.frame_comp, h.frame_par, h.out_mapDart]
  rfl

theorem frame_strand (F : Knot.Frame X.toCode) (d : X.toCode.1.Dart) :
    (h.frame F).strand (h.mapDart d) = F.strand d := by
  unfold Knot.Frame.strand
  rw [h.frame_comp, h.frame_par, h.out_mapDart]
  rfl

/-- Two frames on one link, matched along a relabelling, are joined by the product cobordism,
which is the elementary cobordism of the relabelling. -/
theorem isRealizedBy_cylinder {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} {hp : D.IsProjectionOf L}
    {compX : X.toCode.1.Dart → Fin n} {parX : X.toCode.1.Dart → ℝ}
    {hX : X.toCode.1.IsMarking X.toCode.2 D compX parX}
    {loopX : Fin X.toCode.1.loops ≃ {i : Fin n // ∀ θ, D i θ ∉ D.crossings}}
    {compY : Y.toCode.1.Dart → Fin n} {parY : Y.toCode.1.Dart → ℝ}
    {hY : Y.toCode.1.IsMarking Y.toCode.2 D compY parY}
    {loopY : Fin Y.toCode.1.loops ≃ {i : Fin n // ∀ θ, D i θ ∉ D.crossings}}
    (hc : ∀ d, compY (h.mapDart d) = compX d) (hpar : ∀ d, parY (h.mapDart d) = parX d)
    (hl : ∀ l, (loopY (π l) : Fin n) = loopX l) :
    (MovieStep.relabel e r π h).toKnot.IsRealizedBy
      (⟨n, L, D, hp, compX, parX, hX, loopX⟩ : Knot.Frame X.toCode)
      (⟨n, L, D, hp, compY, parY, hY, loopY⟩ : Knot.Frame Y.toCode)
      (Knot.LinkCobordism.cylinder L) := by
  let F : Knot.Frame X.toCode := ⟨n, L, D, hp, compX, parX, hX, loopX⟩
  let G : Knot.Frame Y.toCode := ⟨n, L, D, hp, compY, parY, hY, loopY⟩
  let s₀ : Knot.MovieStep X.toCode Y.toCode :=
    (.isotopy, fun d d' => Knot.CarriesDart F G (fun _ => L) (Equiv.refl _) d d',
      fun j j' => (G.loop j' : Fin n) = F.loop j, fun j d' => G.comp d' = F.loop j,
      fun d j' => (G.loop j' : Fin n) = F.comp d)
  have hs : Knot.IsIsotopyStep F G (Knot.LinkCobordism.cylinder L) s₀ :=
    ⟨fun _ => L, Equiv.refl _,
      ⟨fun i => (L.contDiff i).comp contDiff_snd, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩,
      fun _ _ => ⟨D, hp⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl⟩
  suffices he : (MovieStep.relabel e r π h).toKnot = s₀ by
    rw [he]
    exact hs
  -- the darts carried by the constant family
  obtain ⟨e', r', π', h', he'⟩ := exists_relabel_of_isIsotopyStep (X := X) (Y := Y) rfl hs
  have hfun : ∀ d d', Knot.CarriesDart F G (fun _ => L) (Equiv.refl _) d d' →
      d' = dartOf (TangleDiagram.relabel e' r' (Sum.inr ⟨d.1, d.2⟩)) := fun d d' hd => by
    have hd' : s₀.dart d d' := hd
    rw [← he'] at hd'
    exact hd'
  have hcarry : ∀ d, Knot.CarriesDart F G (fun _ => L) (Equiv.refl _) d (h.mapDart d) :=
      fun d => by
    refine ⟨hc d, (congrArg compY (h.mapDart_rot d).symm).trans (hc _), h.out_mapDart d,
      fun _ => parX d, fun _ => parX (X.toCode.1.rot d), continuousOn_const, continuousOn_const,
      rfl, rfl, congrArg _ (hpar d).symm, ?_,
      fun t _ => ⟨?_, Knot.Frame.not_sameParam_par_rot F d⟩⟩
    · show _ = ((parY (Y.toCode.1.rot (h.mapDart d)) : ℝ) : Real.Angle)
      rw [← h.mapDart_rot, hpar]
    · show vertProj (L (compX d) (parX d)) =
        vertProj (L (compX (X.toCode.1.rot d)) (parX (X.toCode.1.rot d)))
      rw [← hp.1, ← hp.1]
      exact (hX.apply_dart d.1 d.2).trans (hX.apply_dart d.1 _).symm
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext d d'
    refine propext ⟨fun hd => (hd : d' = h.mapDart d) ▸ hcarry d, fun hd => ?_⟩
    exact (hfun d d' hd).trans (hfun d _ (hcarry d)).symm
  · funext j j'
    refine propext ⟨fun hj => (hj : π j = j') ▸ hl j, fun hj => ?_⟩
    exact loopY.injective (Subtype.ext ((hl j).trans (hj : (loopY j' : Fin n) = loopX j).symm))
  · funext j d'
    refine propext ⟨False.elim, fun hj => ?_⟩
    exact (G.toDrawing.freeCircle
      (π j : Fin (Y.toCode.1.toLinkDiagram Y.toCode.2).numFreeCircles)).2
      (d'.1, Y.toCode.1.isOver d')
      ((G.strand_fst d').trans ((hj : compY d' = loopX j).trans (hl j).symm))
  · funext d j'
    refine propext ⟨False.elim, fun hj => ?_⟩
    exact (G.toDrawing.freeCircle (j' : Fin (Y.toCode.1.toLinkDiagram Y.toCode.2).numFreeCircles)).2
      ((h.mapDart d).1, Y.toCode.1.isOver (h.mapDart d))
      ((G.strand_fst (h.mapDart d)).trans ((hc d).trans (hj : (loopY j' : Fin n) = compX d).symm))

/-- The product cobordism of a frame realises the relabelling, towards the moved frame. -/
theorem isRealizedBy_frame (F : Knot.Frame X.toCode) :
    (MovieStep.relabel e r π h).toKnot.IsRealizedBy F (h.frame F)
      (Knot.LinkCobordism.cylinder F.link) :=
  h.isRealizedBy_cylinder (h.frame_comp F) (h.frame_par F) (h.frame_loop F)

end IsRelabelling

end BarNatan.OrientedTangleDiagram

end
