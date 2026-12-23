/-
Elementary cobordisms of second Reidemeister moves are presented by movies of records of frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.BigonPicture
import Canon.Bridge.Proofs.BarNatan.Exist.BigonRecord
import Canon.Bridge.Proofs.BarNatan.Exist.MovedStep
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# Second moves and movies of records

A second Reidemeister move between frames is a relabelling to the diagram cut open around the
bigon, the second move in the hole and a relabelling back, in one order or the other.  So its
elementary cobordism is presented by a movie of records.

## Main results

* `BarNatan.IsPresentedByRecords.of_isReidemeisterStep_bigon`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace BarNatan

namespace OrientedTangleDiagram

open ArcDiagram
open TangleDiagram (relabel)

namespace Subtangle

variable {s₀ : List Bool} {U : OrientedTangleDiagram []} {L : OrientedTangleDiagram s₀}
  (S : Subtangle U L) (hL : IsCutShape L)

/-- The relabelling of a cut diagram put together again sends a dart to the dart at its place. -/
theorem mapDart_record (x : (S.record hL).toCode.1.Dart) :
    (S.isRelabelling_record hL).mapDart x =
      S.liftDart hL (ArcDiagram.dartPoint (pieces L S.restPieces) x) := by
  obtain ⟨c, p⟩ := x
  obtain ⟨⟨i, e⟩, rfl⟩ := (S.recordSplit hL).symm.surjective c
  rw [IsRelabelling.mapDart_eq_dartOf]
  refine (congrArg dartOf (S.relabel_recordEnd hL i ⟨e, p⟩)).trans ?_
  show dartOf (S.place i ⟨e, p⟩) = dartOf (S.place
    (finSigmaFinEquiv.symm ((S.recordSplit hL).symm ⟨i, e⟩)).1
    ⟨(finSigmaFinEquiv.symm ((S.recordSplit hL).symm ⟨i, e⟩)).2, p⟩)
  have hw : finSigmaFinEquiv.symm ((S.recordSplit hL).symm ⟨i, e⟩) = ⟨i, e⟩ :=
    Equiv.symm_apply_apply finSigmaFinEquiv _
  rw [hw]

/-- A closed arc outside is a closed arc of the diagram put together again. -/
theorem recordLoop_eq (l : Fin U.arcs.loops) :
    S.recordLoop hL l =
      (S.code hL).arcLoopNumber S.fill (S.fillRegion hL) (S.fillOrder hL)
        (S.isRegionGluing_fillRegion hL) l :=
  ((S.code hL).loopKind S.fill (S.fillOrder hL)).injective
    ((S.loopKind_recordLoop hL l).trans
      ((S.code hL).loopKind_arcLoopNumber S.fill (S.fillRegion hL) (S.fillOrder hL) _ l).symm)

end Subtangle

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X.toCode Y.toCode}

/-- **The removal of a bigon in a hole.**  A step between frames that removes two crossings is,
between the moved frames, the second move in the hole of the bigon. -/
theorem exists_isReidemeisterStep_r2 (hs : Knot.IsReidemeisterStep F G E s)
    (hn : Y.numCrossings + 2 = X.numCrossings) :
    ∃ (a c : Bool) (S : Subtangle (X.ofFrame F) (bigon a c)) (m : ℕ)
      (J : (S.code (isCutShape_bigon a c)).PieceRegion (withActive (parallel a c) S.restPieces) →
        Fin m)
      (ν : Fin (Fintype.card ((S.code (isCutShape_bigon a c)).SeamLoop
          (withActive (parallel a c) S.restPieces))) ≃
        (S.code (isCutShape_bigon a c)).SeamLoop (withActive (parallel a c) S.restPieces))
      (hJ : (S.code (isCutShape_bigon a c)).IsRegionGluing
        (withActive (parallel a c) S.restPieces) J)
      (e : Fin (∑ i, (withActive (parallel a c) S.restPieces i).numCrossings) ≃
        Fin (Y.ofFrame G).numCrossings)
      (r : Fin (∑ i, (withActive (parallel a c) S.restPieces i).numCrossings) → Fin 4)
      (π : Fin ((S.code (isCutShape_bigon a c)).composite
          (withActive (parallel a c) S.restPieces) J ν hJ).arcs.loops ≃
        Fin (Y.ofFrame G).arcs.loops)
      (k : ((S.code (isCutShape_bigon a c)).composite
        (withActive (parallel a c) S.restPieces) J ν hJ).IsRelabelling (Y.ofFrame G) e r π),
      Knot.IsReidemeisterStep
        ((S.isRelabelling_record (isCutShape_bigon a c)).symm.frame (X.frameOfFrame F))
        (k.symm.frame (Y.frameOfFrame G)) E
        (MovieStep.act (S.code (isCutShape_bigon a c)) (LocalStep.r2 a c) S.restPieces
          (S.fillRegion (isCutShape_bigon a c)) (S.fillOrder (isCutShape_bigon a c))
          (S.isRegionGluing_fillRegion (isCutShape_bigon a c)) J ν hJ).toKnot := by
  classical
  obtain ⟨W, hover, hdart, hisOver, hex, hsurj, hloop, hloopDart, hdartLoop⟩ :=
    exists_bigonChange_of_isReidemeisterStep hs hn
  have hcorr : ∀ d d', s.dart d d' ↔ W.Corr d d' := fun d d' => by
    refine (hdart d d').trans (and_congr Iff.rfl (and_congr (Iff.of_eq ?_) Iff.rfl))
    rw [F.complexDrawing_comp, G.complexDrawing_comp, F.complexDrawing_par, G.complexDrawing_par]
  obtain ⟨m, J, ν, hJ, e, r, π, k, hμ, hπl, hπs⟩ := exists_isRelabelling_parallel W hover
    (fun d hd => (hex d hd).imp fun d' h => (hcorr d d').1 h)
    (fun d' => (hsurj d').imp fun d h => (hcorr d d').1 h)
    fun d d' h => hisOver d d' ((hcorr d d').2 h)
  refine ⟨_, _, bigonPart W hover, m, J, ν, hJ, e, r, π, k, ?_⟩
  let S := bigonPart W hover
  let hL : IsCutShape (bigon (X.toCode.2.out W.corner)
      (X.toCode.2.out (X.toCode.1.rot W.corner))) := isCutShape_bigon _ _
  let hB := S.isRelabelling_record hL
  let hR := bigonRetraction (X.toCode.2.out W.corner) (X.toCode.2.out (X.toCode.1.rot W.corner))
  let D := S.code hL
  refine IsRelabelling.isReidemeisterStep_frame
    hB.symm k.symm (F := X.frameOfFrame F) (G := Y.frameOfFrame G) hs _ (fun d d' => ?_)
    (fun l l' => ?_) (fun l d' => ?_) fun d l' => ?_
  · obtain ⟨x, rfl⟩ := hB.mapDart_surjective d
    obtain ⟨⟨c, p⟩, rfl⟩ := k.mapDart_surjective d'
    obtain ⟨j, rfl⟩ := (flatCrossing W hover).surjective c
    rw [hB.mapDart_symm, k.mapDart_symm]
    refine (D.actDart_hole_back_iff hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) x _).trans ?_
    have hx : hB.mapDart (finSigmaFinEquiv
        (⟨j.succ, (0 : Fin 1)⟩ : Σ i, Fin (S.fill i).numCrossings), p) =
        outDart W hover j p := by
      rw [S.mapDart_record hL]
      unfold ArcDiagram.dartPoint
      erw [Equiv.symm_apply_apply]
      rfl
    have hC : W.Corr (outDart W hover j p) (k.mapDart (flatDart W hover j p)) := hμ j p
    rw [show D.crossIncl hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) ((flatCrossing W hover j, p) :
        Fin (∑ i, (flatFill W hover i).numCrossings) × ZMod 4).1 = _ from
      D.crossIncl_succ hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
        (S.isRegionGluing_fillRegion hL) j (0 : Fin 1)]
    refine Iff.trans ?_ (hcorr _ _).symm
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨xc, xp⟩ := x
      obtain rfl : xc = _ := h1
      obtain rfl : p = xp := h2
      exact hx.symm ▸ hC
    · intro h
      have e' : x = _ := (hB.mapDart_symm x).symm.trans
        ((congrArg hB.symm.mapDart ((h.eq_left hC).trans hx.symm)).trans (hB.mapDart_symm _))
      exact ⟨congrArg Prod.fst e', (congrArg Prod.snd e').symm⟩
  · obtain ⟨n, rfl⟩ := π.surjective l'
    erw [π.symm_apply_apply]
    refine (D.actLoop_hole_back_iff hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) _ n).trans ?_
    rw [show (S.recordLoop hL).symm.symm l = _ from S.recordLoop_eq hL l]
    erw [D.circleIncl_arcLoopNumber hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) l]
    refine Iff.trans ?_ (hloop l (π n)).symm
    refine ⟨fun h => h ▸ hπl l, fun h => π.injective (G.loop.injective (Subtype.ext ?_))⟩
    exact h.trans (hπl l).symm
  · obtain ⟨y, rfl⟩ := k.mapDart_surjective d'
    rw [k.mapDart_symm]
    refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨x, rfl⟩ := ((toPD (D.composite (flatFill W hover) J ν hJ)).slotDart
        (toOrientation (D.composite (flatFill W hover) J ν hJ))).surjective y
      exact D.not_loopOnStrand_hole_back hR S.restPieces J ν hJ (S.fillRegion hL) (S.fillOrder hL)
        (S.isRegionGluing_fillRegion hL) _ x h
    · obtain ⟨d, hd⟩ := hsurj (k.mapDart y)
      have h1 := ((hdart d _).1 hd).2.1.1.symm.trans ((hloopDart l _).1 h)
      exact F.partData.comp_ne_free d l
        (by rw [F.complexDrawing_comp]; exact W.component.injective h1)
  · obtain ⟨x, rfl⟩ := hB.mapDart_surjective d
    obtain ⟨n, rfl⟩ := π.surjective l'
    rw [hB.mapDart_symm]
    erw [π.symm_apply_apply]
    refine Iff.trans ?_ (hdartLoop _ (π n)).symm
    have hlift : S.liftDart hL (ArcDiagram.dartPoint (pieces _ S.restPieces) x) = hB.mapDart x :=
      (S.mapDart_record hL x).symm
    constructor
    · rintro ⟨q, z, hn', hz, hstrand⟩
      rw [D.val_seamNumber S.restPieces J ν hJ q hn']
      refine (hπs (ν q) (Sum.inl z) hz).trans (congrArg W.component ?_)
      have h := (placeRel_univ_iff_comp W hover _ _).1
          ((D.onStrand_iff_placeRel S.fill _ _).1 hstrand)
      exact h.trans (congrArg F.comp hlift)
    · intro h
      rcases D.exists_loop_cases (flatFill W hover) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
      · exact absurd (W.component.injective ((hπl l).symm.trans h))
          fun h' => F.partData.comp_ne_free (hB.mapDart x) l
            (by rw [F.complexDrawing_comp]; exact h'.symm)
      · cases i using Fin.cases with
        | zero => exact Fin.elim0 l
        | succ j => exact Fin.elim0 l
      · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram
          (fun i => (flatFill W hover i).arcs) γ
        refine ⟨ν.symm γ, z, rfl, hz.trans (by rw [Equiv.apply_symm_apply]), ?_⟩
        refine (D.onStrand_iff_placeRel S.fill _ _).2 ((placeRel_univ_iff_comp W hover _ _).2 ?_)
        exact (W.component.injective ((hπs γ (Sum.inl z) hz).symm.trans h)).trans
          (congrArg F.comp hlift).symm

/-- The creation of a bigon in a hole is its removal, seen backwards. -/
theorem reverse_toKnot_act_r2 {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a c) T))) ≃
      D.SeamLoop (withActive (parallel a c) T))
    (hJ : D.IsRegionGluing (withActive (parallel a c) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a c) T))) ≃
      D.SeamLoop (withActive (bigon a c) T))
    (hJ' : D.IsRegionGluing (withActive (bigon a c) T) J') :
    (MovieStep.act D (LocalStep.r2 a c) T J' ν' hJ' J ν hJ).toKnot.reverse =
      (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ').toKnot := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext x y
    exact propext ((D.actDart_hole_back_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' y x).trans
      ((and_congr Iff.rfl eq_comm).trans
        (D.actDart_hole_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' x y).symm))
  · funext n n'
    exact propext ((D.actLoop_hole_back_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' n' n).trans
      (D.actLoop_hole_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' n n').symm)

/-- **A second move is a movie of records.** -/
theorem exists_movie_of_isReidemeisterStep_bigon (hs : Knot.IsReidemeisterStep F G E s)
    (hn : Y.numCrossings + 2 = X.numCrossings ∨ X.numCrossings + 2 = Y.numCrossings) :
    ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (X.frameOfFrame F) J (Y.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ m.IsDeathFree := by
  rcases hn with hn | hn
  · obtain ⟨a, c, S, m, J, ν, hJ, e, r, π, k, hmid⟩ := exists_isReidemeisterStep_r2 hs hn
    refine Exists.imp (fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2 fun h => nomatch h⟩)
      (exists_movie_of_three (S.isRelabelling_record (isCutShape_bigon a c)) k
      (MovieStep.act (S.code (isCutShape_bigon a c)) (LocalStep.r2 a c) S.restPieces
        (S.fillRegion (isCutShape_bigon a c)) (S.fillOrder (isCutShape_bigon a c))
        (S.isRegionGluing_fillRegion (isCutShape_bigon a c)) J ν hJ) hmid)
  · obtain ⟨a, c, S, m, J, ν, hJ, e, r, π, k, hmid⟩ :=
      exists_isReidemeisterStep_r2 hs.reverse hn
    refine Exists.imp (fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2 fun h => nomatch h⟩)
      (exists_movie_of_three k (S.isRelabelling_record (isCutShape_bigon a c))
      (MovieStep.act (S.code (isCutShape_bigon a c)) (LocalStep.r2Inv a c) S.restPieces J ν hJ
        (S.fillRegion (isCutShape_bigon a c)) (S.fillOrder (isCutShape_bigon a c))
        (S.isRegionGluing_fillRegion (isCutShape_bigon a c))) ?_)
    have h := hmid.reverse
    rw [reverse_toKnot_act_r2] at h
    erw [Knot.LinkCobordism.reverse_reverse] at h
    exact h

end OrientedTangleDiagram

namespace IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {deaths : Prop}

/-- An elementary cobordism of a Reidemeister step that changes the number of crossings by two
is presented. -/
theorem of_isReidemeisterStep_bigon {s : Knot.MovieStep X Y}
    (h : Knot.IsReidemeisterStep F G E s)
    (hn : Y.1.numCrossings + 2 = X.1.numCrossings ∨ X.1.numCrossings + 2 = Y.1.numCrossings) :
    IsPresentedByRecords F G E deaths := by
  intro T U hT hU
  have key : ∀ {A B : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : U.toCode = B)
      (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep A B), Knot.IsReidemeisterStep F₁ G₁ S t →
      (B.1.numCrossings + 2 = A.1.numCrossings ∨ A.1.numCrossings + 2 = B.1.numCrossings) →
      ∃ (m : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (b ▸ G₁)))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b m.toKnot)
          F₁ J G₁ S ∧
          m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree) := by
    intro A B a b F₁ G₁ S t ht hn
    subst a b
    obtain ⟨m, J, hm, hp, hd⟩ :=
      OrientedTangleDiagram.exists_movie_of_isReidemeisterStep_bigon ht hn
    exact ⟨m, J, hm, hp, Or.inr hd⟩
  exact key hT hU (normFrame F) (normFrame G) E s h hn

end IsPresentedByRecords

end BarNatan

end
