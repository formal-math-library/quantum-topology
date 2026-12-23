/-
The record of a frame after a second Reidemeister move, as a composite with parallel strands.
-/
import Canon.Bridge.Proofs.BarNatan.BigonData
import Canon.Bridge.Proofs.BarNatan.Exist.KinkFrames
import Canon.Bridge.Proofs.BarNatan.SubtangleStrands
import Canon.Lemmas.BarNatan.BigonCut
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.Diagram.Raw.Drawing.BigonStretch
import Canon.Lemmas.Diagram.Raw.Drawing.EnclosedFace
import Canon.Lemmas.Diagram.Raw.Drawing.FreeSides

/-!
# The records of the two frames of a second move

When the diagram of a second frame is that of a first with a bigon removed in a disc, the record
of the first frame contains the bigon, and the record of the second is, up to a relabelling, the
composite of the diagram outside the bigon with two parallel strands.

## Main results

* `BarNatan.OrientedTangleDiagram.isBigonAt_corner`: the bigon in the record of the first frame;
* `BarNatan.OrientedTangleDiagram.exists_isRelabelling_parallel`: the record of the second.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram Diagram.RawPD.ComplexDrawing
open TangleDiagram (relabel)

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (W : F.complexDrawing.BigonChange G.complexDrawing)

/-- **The bigon in the record of the frame.** -/
theorem isBigonAt_corner (hover : X.toCode.1.isOver W.corner = true ∧
    X.toCode.1.isOver (X.toCode.1.edge W.corner) = true) :
    (X.ofFrame F).IsBigonAt W.corner := by
  let P := X.toCode.1.toRaw
  let A := F.complexDrawing
  let M := F.partData
  let x : P.Dart := W.corner
  have hpiece : M.piece (P.edge x).1 = M.piece x.1 := M.isPieceMap.edge x
  let face : P.Dart → Prop := fun e => e = P.rot x ∨ e = P.edge x
  have hstep : ∀ e e' : P.Dart, P.rot (P.edge e) = P.rot (P.edge e') → e = e' := fun e e' h => by
    have h1 : P.edge e = P.edge e' :=
      Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h :))
    simpa only [P.edge_edge] using congrArg P.edge h1
  have hrx : P.rot (P.edge (P.edge x)) = P.rot x := by rw [P.edge_edge]
  have hface : ∀ e, face (P.rot (P.edge e)) ↔ face e := fun e => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact .inr (hstep _ _ (h.trans hrx.symm))
      · exact .inl (hstep _ _ (h.trans W.face.symm))
    · rcases h with rfl | rfl
      exacts [.inr W.face, .inl hrx]
  have hcorner : (P.edge (P.rot x)).1 = (P.edge x).1 := (congrArg Prod.fst W.face :)
  have hopp : ∃ θ ∈ Ioo 0 (A.len (P.opp x)), A.arcPoint (P.opp x) θ ∉ W.K := by
    have hne := W.crossing_ne
    refine W.exists_arcPoint_notMem _ (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_
    · exact (by decide : ∀ p : ZMod 4, p + 2 ≠ p) x.2 (congrArg Prod.snd h)
    · exact (by decide : ∀ p : ZMod 4, p + 2 ≠ p + 1) x.2 (congrArg Prod.snd h)
    · exact hne (congrArg Prod.fst h).symm
    · exact hne (hcorner.symm.trans (congrArg Prod.fst h).symm)
  obtain ⟨θ, hθ, hout⟩ := hopp
  have hrot : P.rot (P.rot x) = P.opp x :=
    Prod.ext rfl ((by decide : ∀ p : ZMod 4, p + 1 + 1 = p + 2) x.2)
  rw [← hrot] at hθ hout
  obtain ⟨h0, hside, hfree⟩ := M.sideValue_ne_of_enclosed W.isCompact W.isPreconnected_compl face
    hface (fun e e' he he' => by
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      exacts [rfl, hpiece.symm, hpiece, rfl])
    (fun e he => by
      rcases he with rfl | rfl
      exacts [W.edgeSet_rot_corner, (edgeSet_edge_subset (A := A) x).trans W.edgeSet_corner])
    (d := P.rot x) (.inl rfl) (fun h => by
      rcases h with h | h
      · exact P.edge_ne _ h
      · refine (by decide : ∀ p : ZMod 4, p + 1 ≠ p) x.2 (congrArg Prod.snd (?_ : P.rot x = x))
        exact (P.edge_edge _).symm.trans ((congrArg P.edge h).trans (P.edge_edge x)))
    hθ hout
  have hreg : ∀ {v w} (hv : v ∈ M.values) (hw : w ∈ M.values),
      X.frameRegion F hv = X.frameRegion F hw → v = w := fun hv hw e =>
    congrArg Subtype.val ((X.frameRegionEquiv F).injective e)
  refine ⟨W.crossing_ne, W.face, hover.1, hover.2, fun d h1 h2 h3 h4 e => ?_, fun e => ?_,
    fun l e => ?_⟩
  · exact hside d (W.exists_arcPoint_notMem d h1 h2 h3 h4) (hreg _ _ e)
  · exact h0 (hreg _ _ e).symm
  · obtain ⟨h1, h2⟩ := hfree l (W.exists_notMem _)
    rcases Sym2.mem_iff.1 e with e | e
    · exact h1 (hreg _ _ e).symm
    · exact h2 (hreg _ _ e).symm

variable (hover : X.toCode.1.isOver W.corner = true ∧
  X.toCode.1.isOver (X.toCode.1.edge W.corner) = true)

/-- The bigon of the move in the record of the frame. -/
abbrev bigonPart : Subtangle (X.ofFrame F)
    (bigon (X.toCode.2.out W.corner) (X.toCode.2.out (X.toCode.1.rot W.corner))) :=
  (isBigonAt_corner W hover).subtangle

/-- The diagram outside the bigon of the move. -/
abbrev bigonCode : OrientedPlanarArcCode (Fin ((bigonPart W hover).restCount + 1))
    (bigonPart W hover).strings [] :=
  (bigonPart W hover).code (isCutShape_bigon _ _)

/-- Two parallel strands for the bigon and the crossings outside it. -/
abbrev flatFill : ∀ i, OrientedTangleDiagram ((bigonPart W hover).strings i) :=
  withActive (parallel (X.toCode.2.out W.corner) (X.toCode.2.out (X.toCode.1.rot W.corner)))
    (bigonPart W hover).restPieces

/-- A dart at a crossing outside the bigon. -/
abbrev outDart (j : Fin (bigonPart W hover).restCount) (p : ZMod 4) : X.toCode.1.Dart :=
  (((bigonPart W hover).restCrossing j).1, p)

/-- The same dart of the composite with parallel strands. -/
abbrev flatDart (j : Fin (bigonPart W hover).restCount) (p : ZMod 4) :
    Fin (∑ i, (flatFill W hover i).numCrossings) × ZMod 4 :=
  (finSigmaFinEquiv (⟨j.succ, (0 : Fin 1)⟩ : Σ i, Fin (flatFill W hover i).numCrossings), p)

theorem point_outDart_notMem (j : Fin (bigonPart W hover).restCount) (p : ZMod 4) :
    F.complexDrawing.point (outDart W hover j p) ∉ W.K := fun hm => by
  refine ((bigonPart W hover).restCrossing j).2 ?_
  rcases W.fst_eq_of_point_mem _ hm with e | e
  exacts [⟨(0 : Fin 2), e.symm⟩, ⟨(1 : Fin 2), e.symm⟩]

theorem exists_outDart_eq {d : X.toCode.1.Dart} (hd : F.complexDrawing.point d ∉ W.K) :
    ∃ j p, d = outDart W hover j p := by
  have hc : d.1 ∉ Set.range (bigonPart W hover).crossing := by
    rintro ⟨i, hi⟩
    refine hd (W.point_mem_of_fst_eq ?_)
    change Fin 2 at i
    fin_cases i
    exacts [.inl hi.symm, .inr hi.symm]
  obtain ⟨j, hj⟩ := (bigonPart W hover).restCrossing.surjective ⟨d.1, hc⟩
  exact ⟨j, d.2, Prod.ext (congrArg Subtype.val hj).symm rfl⟩

/-- The crossings of the composite with parallel strands are those outside the bigon. -/
def flatCrossing :
    Fin (bigonPart W hover).restCount ≃ Fin (∑ i, (flatFill W hover i).numCrossings) :=
  Equiv.ofBijective (fun j => (flatDart W hover j 0).1) <| by
    refine ⟨fun j j' h => ?_, fun n => ?_⟩
    · exact Fin.succ_injective _ (congrArg Sigma.fst (finSigmaFinEquiv.injective h))
    · obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective n
      cases i using Fin.cases with
      | zero => exact Fin.elim0 c
      | succ j => exact ⟨j, by rw [show c = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]⟩

variable (hex : ∀ d, F.complexDrawing.point d ∉ W.K → ∃ d', W.Corr d d')
  (hsurj : ∀ d', ∃ d, W.Corr d d')

include hex hsurj in
/-- The darts outside become the darts after the move. -/
theorem exists_corr_turns :
    ∃ (e : Fin (∑ i, (flatFill W hover i).numCrossings) ≃ Fin Y.numCrossings)
      (r : Fin (∑ i, (flatFill W hover i).numCrossings) → Fin 4),
      ∀ j p, W.Corr (outDart W hover j p)
        (e (flatDart W hover j p).1, ((show Fin 4 from p) + r (flatDart W hover j p).1 :
            Fin 4)) := by
  choose μ hμ using fun j => hex _ (point_outDart_notMem W hover j 0)
  have h0 : ∀ j p, W.Corr (outDart W hover j p) ((μ j).1, p + (μ j).2) := by
    intro j p
    have hs : ∀ q, W.Corr (outDart W hover j q) ((μ j).1, q + (μ j).2) →
        W.Corr (outDart W hover j (q + 1)) ((μ j).1, q + 1 + (μ j).2) := fun q h => by
      have h' := h.rot
      rw [show ((μ j).1, q + 1 + (μ j).2) = Y.toCode.1.toRaw.rot ((μ j).1, q + (μ j).2) from
        Prod.ext rfl (add_right_comm q 1 (μ j).2)]
      exact h'
    have b0 : W.Corr (outDart W hover j 0) ((μ j).1, 0 + (μ j).2) := by
      rw [zero_add]; exact hμ j
    have b1 := hs _ b0
    have b2 := hs _ b1
    have b3 := hs _ b2
    rcases (by decide : ∀ p : ZMod 4, p = 0 ∨ p = 0 + 1 ∨ p = 0 + 1 + 1 ∨ p = 0 + 1 + 1 + 1) p
      with rfl | rfl | rfl | rfl
    exacts [b0, b1, b2, b3]
  let f : Fin (bigonPart W hover).restCount ≃ Fin Y.numCrossings :=
    Equiv.ofBijective (fun j => (μ j).1) <| by
      refine ⟨fun j j' e => ?_, fun c => ?_⟩
      · have h := h0 j ((μ j').2 - (μ j).2)
        rw [sub_add_cancel, show ((μ j).1, (μ j').2) = μ j' from Prod.ext e rfl] at h
        exact (bigonPart W hover).restCrossing.injective
          (Subtype.ext (congrArg Prod.fst (h.eq_left (hμ j')) :))
      · obtain ⟨d, hd⟩ := hsurj (c, 0)
        obtain ⟨j, p, rfl⟩ := exists_outDart_eq W hover hd.1
        exact ⟨j, congrArg Prod.fst ((h0 j p).eq_right hd)⟩
  refine ⟨(flatCrossing W hover).symm.trans f,
    fun n => (μ ((flatCrossing W hover).symm n)).2, fun j p => ?_⟩
  have hj : (flatCrossing W hover).symm (flatDart W hover j p).1 = j :=
    (flatCrossing W hover).symm_apply_apply j
  simp only [Equiv.trans_apply, hj]
  exact h0 j p

variable {m : ℕ} (J : (bigonCode W hover).PieceRegion (flatFill W hover) → Fin m)
  (ν : Fin (Fintype.card ((bigonCode W hover).SeamLoop (flatFill W hover))) ≃
    (bigonCode W hover).SeamLoop (flatFill W hover))
  (hJ : (bigonCode W hover).IsRegionGluing (flatFill W hover) J)

/-- Strands straight through the bigon are chains of steps of the move. -/
theorem eqvGen_step_of_placeRel {u v : OrientedPlanarArcCode.Place (flatFill W hover)}
    (h : (bigonCode W hover).PlaceRel (flatFill W hover) {0} u v) :
    Relation.EqvGen W.Step
      ((bigonPart W hover).liftDart (isCutShape_bigon _ _)
        (OrientedPlanarArcCode.holeIncl (bigonRetraction _ _) (bigonPart W hover).restPieces u))
      ((bigonPart W hover).liftDart (isCutShape_bigon _ _)
        (OrientedPlanarArcCode.holeIncl (bigonRetraction _ _)
            (bigonPart W hover).restPieces v)) := by
  refine (bigonPart W hover).placeRel_liftDart (isCutShape_bigon _ _) (fun d => .inl rfl)
    (fun i hi c p => .inr ⟨?_, rfl⟩)
    ((bigonCode W hover).placeRel_holeIncl _ _ (Finset.mem_singleton_self _) h)
  obtain rfl := Finset.mem_singleton.1 hi
  refine W.point_mem_of_fst_eq ?_
  change Fin 2 at c
  fin_cases c
  exacts [.inl rfl, .inr rfl]

/-- **The arcs.**  An arc of the composite with parallel strands is an arc after the move. -/
theorem pair_relabel_of_corr
    {e : Fin (∑ i, (flatFill W hover i).numCrossings) ≃ Fin Y.numCrossings}
    {r : Fin (∑ i, (flatFill W hover i).numCrossings) → Fin 4}
    (hμ : ∀ j p, W.Corr (outDart W hover j p)
      (e (flatDart W hover j p).1, ((show Fin 4 from p) + r (flatDart W hover j p).1 : Fin 4)))
    (x : ArcEnd (Fin (∑ i, (flatFill W hover i).numCrossings)) (fun _ => 4) 0) :
    Y.arcs.pair (relabel e r x) =
      relabel e r (((bigonCode W hover).composite (flatFill W hover) J ν hJ).arcs.pair x) := by
  have hrep : ∀ x : ArcEnd (Fin (∑ i, (flatFill W hover i).numCrossings)) (fun _ => 4) 0,
      ∃ (j : Fin (bigonPart W hover).restCount) (p : Fin 4),
        x = Sum.inr ⟨(flatDart W hover j p).1, p⟩ := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨j, rfl⟩ := (flatCrossing W hover).surjective c
      exact ⟨j, p, rfl⟩
  obtain ⟨j, p, rfl⟩ := hrep x
  set flat := (bigonCode W hover).composite (flatFill W hover) J ν hJ
  obtain ⟨j', p', hy⟩ := hrep (flat.arcs.pair (Sum.inr ⟨(flatDart W hover j p).1, p⟩))
  refine Eq.trans ?_ (congrArg (relabel e r) hy).symm
  have hlink := eqvGen_step_of_placeRel W hover ((bigonCode W hover).placeRel_of_curve
    (OrientedPlanarArcCode.curve_of_pair _ _ J ν hJ hy))
  have hne : outDart W hover j p ≠ outDart W hover j' p' := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : j = j' := (bigonPart W hover).restCrossing.injective (Subtype.ext h1)
    obtain rfl : p = p' := h2
    exact flat.arcs.pair_ne _ hy
  have h := Diagram.RawPD.ComplexDrawing.BigonChange.edge_eq_of_link (hμ j p) (hμ j' p') hlink hne
  exact (inr_dartOf _).symm.trans (congrArg (fun d : Y.toCode.1.Dart =>
    (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0)) h)

/-- The heights and directions of the composite with parallel strands, outside the bigon. -/
theorem oddOver_start_flat (j : Fin (bigonPart W hover).restCount) (p : Fin 4) :
    ((bigonCode W hover).composite (flatFill W hover) J ν hJ).oddOver (flatDart W hover j p).1 =
        (X.ofFrame F).oddOver ((bigonPart W hover).restCrossing j).1 ∧
      ((bigonCode W hover).composite (flatFill W hover) J ν hJ).start
          (Sum.inr ⟨(flatDart W hover j p).1, p⟩) =
        X.start (Sum.inr ⟨((bigonPart W hover).restCrossing j).1, p⟩) := by
  let w : Σ i, Fin (flatFill W hover i).numCrossings := ⟨j.succ, (0 : Fin 1)⟩
  constructor
  · show (flatFill W hover (finSigmaFinEquiv.symm (finSigmaFinEquiv w)).1).oddOver
      (finSigmaFinEquiv.symm (finSigmaFinEquiv w)).2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show (flatFill W hover (finSigmaFinEquiv.symm (finSigmaFinEquiv w)).1).start
      (Sum.inr ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv w)).2, p⟩) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- **Heights and directions.**  Those of the composite with parallel strands are those after the
move, when corresponding darts are alike in height. -/
theorem oddOver_start_relabel_of_corr
    (hisOver : ∀ d d', W.Corr d d' → Y.toCode.1.isOver d' = X.toCode.1.isOver d)
    {e : Fin (∑ i, (flatFill W hover i).numCrossings) ≃ Fin Y.numCrossings}
    {r : Fin (∑ i, (flatFill W hover i).numCrossings) → Fin 4}
    (hμ : ∀ j p, W.Corr (outDart W hover j p)
      (e (flatDart W hover j p).1, ((show Fin 4 from p) + r (flatDart W hover j p).1 : Fin 4))) :
    (∀ c, Y.oddOver (e c) = (((bigonCode W hover).composite (flatFill W hover) J ν hJ).oddOver c !=
        decide (r c = 1 ∨ r c = 3))) ∧
      ∀ x, Y.start (relabel e r x) =
        ((bigonCode W hover).composite (flatFill W hover) J ν hJ).start x := by
  constructor
  · intro c
    obtain ⟨j, rfl⟩ := (flatCrossing W hover).surjective c
    have h := hisOver _ _ (hμ j 0)
    change (decide ((0 : Fin 4) + r _ = 1 ∨ (0 : Fin 4) + r _ = 3) ==
        Y.oddOver (e (flatDart W hover j 0).1)) =
      (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) ==
        X.oddOver ((bigonPart W hover).restCrossing j).1) at h
    have key : ∀ (a b : Bool) (u : Fin 4),
        (decide ((0 : Fin 4) + u = 1 ∨ (0 : Fin 4) + u = 3) == b) =
          (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) == a) →
        b = (a != decide (u = 1 ∨ u = 3)) := by decide
    exact (key _ _ _ h).trans (congrArg (fun b => b != _)
      (oddOver_start_flat W hover J ν hJ j 0).1.symm)
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨j, rfl⟩ := (flatCrossing W hover).surjective c
      exact (hμ j p).2.2.trans (oddOver_start_flat W hover J ν hJ j p).2.symm

/-- The marked point outside at an end of the hole of the bigon. -/
abbrev bigonEnd (q : Fin 4) : (bigonPart W hover).CutEnd := Sum.inr ⟨0, q⟩

/-- **The regions.**  A map of the regions of the first diagram that agrees on the two sides of
the middle strip of the bigon factors through the regions of the composite with parallel
strands. -/
theorem exists_isRegionGluing_factor {β : Type*} (ρ : Fin (X.ofFrame F).regions → β)
    (hρ : ρ ((X.ofFrame F).region ((bigonPart W hover).up (isCutShape_bigon _ _)
          (bigonEnd W hover 1))) =
      ρ ((X.ofFrame F).region ((bigonPart W hover).up (isCutShape_bigon _ _)
          (bigonEnd W hover 3)))) :
    ∃ (m : ℕ) (J : (bigonCode W hover).PieceRegion (flatFill W hover) → Fin m)
      (gR : Fin m → β), (bigonCode W hover).IsRegionGluing (flatFill W hover) J ∧
        (∀ a, gR (J (Sum.inl a)) = ρ ((bigonPart W hover).oldRegion a)) ∧
        ∀ (j : Fin (bigonPart W hover).restCount) (ℓ : Fin 4), gR (J (Sum.inr ⟨j.succ, ℓ⟩)) =
          ρ ((bigonPart W hover).fillRegion (isCutShape_bigon _ _) (Sum.inr ⟨j.succ, ℓ⟩)) := by
  classical
  set S := bigonPart W hover
  obtain ⟨m, J, hJ⟩ :=
    OrientedPlanarArcCode.exists_isRegionGluing (bigonCode W hover) (flatFill W hover)
  let side : Fin 3 → Fin 4 := ![1, 2, 0]
  let Φ : (bigonCode W hover).PieceRegion (flatFill W hover) → β :=
    Sum.elim (fun a => ρ (S.oldRegion a)) fun y =>
      Fin.cases (motive := fun i => Fin (flatFill W hover i).regions → β)
        (fun ℓ => ρ ((X.ofFrame F).region (S.up (isCutShape_bigon _ _)
            (bigonEnd W hover (side ℓ)))))
        (fun j ℓ => ρ (S.fillRegion (isCutShape_bigon _ _) (Sum.inr ⟨j.succ, ℓ⟩))) y.1 y.2
  have hgl := S.isRegionGluing_fillRegion (isCutShape_bigon _ _)
  have key : ∀ a b, J a = J b → Φ a = Φ b := by
    intro a b hab
    have h := hJ.2.2.2 (fun z => decide (Φ z = Φ b)) (fun i p => ?_) (fun i => ?_) a b hab
    · simpa using h
    · refine decide_eq_decide.2 (Iff.of_eq (congrArg (· = Φ b) ?_))
      cases i using Fin.cases with
      | succ j => exact congrArg ρ (hgl.2.1 j.succ p)
      | zero =>
        change Fin 4 at p
        refine (congrArg ρ (S.oldRegion_endRegion (isCutShape_bigon _ _)
            (bigonEnd W hover p))).trans ?_
        show _ = ρ ((X.ofFrame F).region (S.up (isCutShape_bigon _ _) (bigonEnd W hover
          (side (TangleDiagram.parallel.region (Sum.inl ((finRotate 4).symm p)))))))
        have hside : ∀ p : Fin 4,
            side (TangleDiagram.parallel.region (Sum.inl ((finRotate 4).symm p))) =
              if p = 3 then 1 else p := by decide +kernel
        rw [hside p]
        by_cases h3 : p = 3
        · rw [if_pos h3, h3]
          exact hρ.symm
        · rw [if_neg h3]
    · refine decide_eq_decide.2 (Iff.of_eq (congrArg (· = Φ b) ?_))
      cases i using Fin.cases with
      | succ j => exact congrArg ρ (hgl.2.2.1 j.succ)
      | zero =>
        refine (congrArg ρ (S.oldRegion_endRegion (isCutShape_bigon _ _)
            (bigonEnd W hover 0))).trans ?_
        rfl
  refine ⟨m, J, fun r => Φ (Function.surjInv hJ.1 r), hJ, fun a => ?_, fun j ℓ => ?_⟩
  · exact key _ _ (Function.surjInv_eq hJ.1 _)
  · exact key _ _ (Function.surjInv_eq hJ.1 _)

/-- A dart as a marked point. -/
abbrev dartEnd {R : OrientedTangleDiagram []} (d : R.toCode.1.Dart) :
    ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨d.1, d.2⟩

/-- Every component of a frame carries a dart or is free, in the drawing of the frame. -/
theorem complexDrawing_cover {R : OrientedTangleDiagram []} (H : Knot.Frame R.toCode)
    (i : Fin H.n) : (∃ d, H.complexDrawing.comp d = i) ∨ ∃ j, H.partData.free j = i := by
  rw [H.complexDrawing_comp]
  exact H.exists_dart_or_loop i

/-- The map of the regions of the two frames, with what it does next to darts, to free curves and
to curves that lose their crossings, and at the middle strip of the bigon. -/
theorem exists_movedRegion :
    ∃ ρ : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions,
      ρ ((X.ofFrame F).base none) = (Y.ofFrame G).base none ∧
      (∀ d d', W.Corr d d' → ρ ((X.ofFrame F).region (dartEnd (R := X) d)) =
        (Y.ofFrame G).region (dartEnd (R := Y) d')) ∧
      (∀ (l : Fin X.arcs.loops) (l' : Fin Y.arcs.loops),
        (G.loop l' : Fin G.n) = W.component (F.loop l) →
        (Y.ofFrame G).sides l' = ((X.ofFrame F).sides l).map ρ ∧
          (Y.ofFrame G).left l' = ρ ((X.ofFrame F).left l)) ∧
      (∀ d (l' : Fin Y.arcs.loops),
        (G.loop l' : Fin G.n) = W.component (F.comp d) → X.toCode.2.out d = true →
        (∃ θ ∈ Ioo 0 (F.complexDrawing.len d), F.complexDrawing.arcPoint d θ ∉ W.K) →
        (Y.ofFrame G).sides l' = s(ρ ((X.ofFrame F).region (dartEnd (R := X) d)),
            ρ ((X.ofFrame F).region (dartEnd (R := X) (X.toCode.1.edge d)))) ∧
          (Y.ofFrame G).left l' =
            ρ ((X.ofFrame F).region (dartEnd (R := X) (X.toCode.1.edge d)))) ∧
      ρ ((X.ofFrame F).region (dartEnd (R := X) (X.toCode.1.opp (X.toCode.1.rot W.corner)))) =
        ρ ((X.ofFrame F).region
            (dartEnd (R := X) (X.toCode.1.opp (X.toCode.1.edge W.corner)))) := by
  classical
  let P := X.toCode.1.toRaw
  let A := F.complexDrawing
  let M := F.partData
  let M' := G.partData
  have hcov := complexDrawing_cover F
  have hinter : (⋃ p, M.partSet p) ∩ W.K = A.support ∩ W.K := by
    refine congrArg (· ∩ W.K) (subset_antisymm (iUnion_subset fun p =>
        M.partSet_subset_support p) ?_)
    rintro q ⟨i, t, rfl⟩
    exact mem_iUnion.2 (M.curve_mem_partSet hcov i t)
  obtain ⟨g, hg0, hg, hgd, hgf⟩ := M.exists_regionMap_of_agree M' W.isCompact
    W.isPreconnected_compl (hinter ▸ W.isPreconnected_inter) hcov W.component W.agree
  let gV : (_ → (P.Dart → ℤ) → ℤ) → Fin (Y.ofFrame G).regions := fun v =>
    if h : g v ∈ M'.values then Y.frameRegion G h else Y.frameRegion G (Set.mem_insert _ _)
  let ρ : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions := fun a =>
    gV ((X.frameRegionEquiv F).symm a).1
  have hρ : ∀ {v} (hv : v ∈ M.values), ρ (X.frameRegion F hv) = gV v := fun {v} hv => by
    simp only [ρ, frameRegion, Equiv.symm_apply_apply]
  have hgV : ∀ {v v'} (hv' : v' ∈ M'.values), g v = v' → gV v = Y.frameRegion G hv' :=
    fun {v v'} hv' e => by
    subst e
    exact dif_pos hv'
  refine ⟨ρ, (hρ _).trans (hgV _ hg0), fun d d' h => ?_, fun l l' hl => ?_,
    fun d l' hl hd hesc => ?_, ?_⟩
  · show ρ (X.frameRegion F _) = Y.frameRegion G _
    refine (hρ _).trans (hgV _ ?_)
    exact hgd d d' h.1 h.2.1 h.2.2
  · have hne : ∀ d, A.comp d ≠ M.free l := fun d => M.comp_ne_free d l
    obtain ⟨hi, ho, hset, hcur, hvel⟩ := hgf l l' hl (W.notMem_of_forall_ne _ hne)
    have hI : ρ (X.frameRegion F (M.innerValue_mem l)) = Y.frameRegion G (M'.innerValue_mem l') :=
      (hρ _).trans (hgV _ hi)
    have hO : ρ (X.frameRegion F (M.outerValue_mem l)) = Y.frameRegion G (M'.outerValue_mem l') :=
      (hρ _).trans (hgV _ ho)
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ (Sym2.map_mk ρ _ _).symm
      exact congrArg₂ (fun a b => s(a, b)) hI.symm hO.symm
    · have hiff : (∀ᶠ ε : ℝ in 𝓝[>] 0, G.complexDrawing.curve (M'.free l') 0 +
            ε * (G.complexDrawing.velocity (M'.free l') 0 * Complex.I) ∈
              Jordan.inside (M'.loopSet l')) ↔
          ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (M.free l) 0 + ε * (A.velocity (M.free l) 0 * Complex.I) ∈
            Jordan.inside (M.loopSet l) := Iff.of_eq (by rw [hset, hcur, hvel])
      simp only [ofFrame]
      split_ifs with h1 h2 h2
      exacts [hI.symm, absurd (hiff.1 h1) h2, absurd (hiff.2 h2) h1, hO.symm]
  · obtain ⟨hs, hlft⟩ := W.regionMap_free_sides M M' (complexDrawing_cover G) hg
      (j := l') (d := d) (hl.trans (congrArg W.component (congrFun F.complexDrawing_comp d).symm))
      hd hesc
    have h1 : ρ ((X.ofFrame F).region (dartEnd (R := X) d)) = gV (M.sideValue d) := hρ _
    have h2 : ρ ((X.ofFrame F).region (dartEnd (R := X) (X.toCode.1.edge d))) =
        gV (M.sideValue (P.edge d)) := hρ _
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · show s(Y.frameRegion G _, Y.frameRegion G _) = _
      rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hgV (M'.innerValue_mem l') e1, hgV (M'.outerValue_mem l') e2]
        rfl
      · rw [hgV (M'.outerValue_mem l') e1, hgV (M'.innerValue_mem l') e2, Sym2.eq_swap]
        rfl
    · simp only [ofFrame]
      split_ifs with hc
      · exact (hgV _ (hlft.trans (if_pos hc))).symm
      · exact (hgV _ (hlft.trans (if_neg hc))).symm
  · show ρ (X.frameRegion F _) = ρ (X.frameRegion F _)
    rw [hρ, hρ]
    refine congrArg (fun v => if h : v ∈ M'.values then Y.frameRegion G h
      else Y.frameRegion G (Set.mem_insert _ _)) ?_
    set x : P.Dart := W.corner with hx
    have hne := W.crossing_ne
    have hcorner : (P.edge (P.rot x)).1 = (P.edge x).1 := (congrArg Prod.fst W.face :)
    have h2 : ∀ p : ZMod 4, p + 2 ≠ p ∧ p + 2 ≠ p + 1 := by decide
    obtain ⟨θ₀, hθ₀, hout₀⟩ := W.exists_arcPoint_notMem (P.opp x)
      (fun h => (h2 x.2).1 (congrArg Prod.snd h)) (fun h => (h2 x.2).2 (congrArg Prod.snd h))
      (fun h => hne (congrArg Prod.fst h).symm)
      fun h => hne (hcorner.symm.trans (congrArg Prod.fst h).symm)
    obtain ⟨θ₁, hθ₁, hout₁⟩ := W.exists_arcPoint_notMem (P.opp (P.edge x))
      (fun h => hne (congrArg Prod.fst h :)) (fun h => hne (congrArg Prod.fst h :))
      (fun h => (h2 (P.edge x).2).1 (congrArg Prod.snd h :)) (fun h => by
        have e1 : (P.edge x).2 + 2 = (P.edge (P.rot x)).2 := (congrArg Prod.snd h :)
        have e2 : (P.edge (P.rot x)).2 + 1 = (P.edge x).2 := (congrArg Prod.snd W.face :)
        rw [← e1] at e2
        exact (by decide : ∀ p : ZMod 4, p + 2 + 1 ≠ p) _ e2)
    have hstraight := M.regionMap_eq_of_straight M' W.isCompact.isClosed hg W.component W.agree
      W.isSimple (x := x) W.point_corner W.point_edge_corner hθ₀ hout₀ hθ₁ hout₁
    refine Eq.trans (congrArg g ?_) hstraight
    refine Eq.trans ?_ (M.sideValue_rot_edge (P.edge (P.opp x)))
    refine congrArg M.sideValue ?_
    show P.opp (P.rot x) = P.rot (P.edge (P.edge (P.opp x)))
    rw [P.edge_edge]
    exact Prod.ext rfl (add_right_comm x.2 1 2)

/-- The component of the first diagram on which a place of the composite with parallel strands
lies. -/
abbrev placeComp (u : OrientedPlanarArcCode.Place (flatFill W hover)) : Fin F.n :=
  F.comp ((bigonPart W hover).liftDart (isCutShape_bigon _ _)
    (OrientedPlanarArcCode.holeIncl (bigonRetraction _ _) (bigonPart W hover).restPieces u))

/-- Places of the first composite are on one strand exactly when they are on one component. -/
theorem placeRel_univ_iff_comp (u v : OrientedPlanarArcCode.Place (bigonPart W hover).fill) :
    (bigonCode W hover).PlaceRel (bigonPart W hover).fill Finset.univ u v ↔
      F.comp ((bigonPart W hover).liftDart (isCutShape_bigon _ _) u) =
        F.comp ((bigonPart W hover).liftDart (isCutShape_bigon _ _) v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := comp_eq_of_eqvGen (A := F.complexDrawing) ((bigonPart W hover).placeRel_liftDart
      (isCutShape_bigon _ _) (r := fun a b : X.toCode.1.Dart =>
        b = X.toCode.1.edge a ∨ b = X.toCode.1.opp a) (fun d => .inl rfl)
      (fun i _ c p => .inr rfl) h)
    rwa [F.complexDrawing_comp] at h'
  · refine (bigonPart W hover).placeRel_univ_of_eqvGen (isCutShape_bigon _ _)
      (eqvGen_of_comp_eq (A := F.complexDrawing) ?_)
    rw [F.complexDrawing_comp]
    exact h

/-- Places on one strand of the composite with parallel strands are on one component. -/
theorem placeComp_eq_iff (u v : OrientedPlanarArcCode.Place (flatFill W hover)) :
    placeComp W hover u = placeComp W hover v ↔
      (bigonCode W hover).PlaceRel (flatFill W hover) Finset.univ u v :=
  (placeRel_univ_iff_comp W hover _ _).symm.trans
    ((bigonCode W hover).placeRel_holeIncl_iff _ _ (Finset.mem_univ _) u v)

theorem placeComp_eq_of_mk {u v : OrientedPlanarArcCode.Place (flatFill W hover)}
    {γ : (bigonCode W hover).SeamLoop (flatFill W hover)} (hu : Quotient.mk _ u = γ.1)
    (hv : Quotient.mk _ v = γ.1) : placeComp W hover u = placeComp W hover v :=
  (placeComp_eq_iff W hover u v).2
    ((bigonCode W hover).placeRel_of_curve (Quotient.exact (hu.trans hv.symm)))

include hex hsurj in
/-- **The free curves.**  The closed curves of the composite with parallel strands are the curves
without crossings after the move: the free curves before it and the curves that lose all their
crossings. -/
theorem exists_loopEquiv :
    ∃ π : Fin ((bigonCode W hover).composite (flatFill W hover) J ν hJ).arcs.loops ≃
        Fin Y.arcs.loops,
      (∀ l, (G.loop (π ((bigonCode W hover).arcLoopNumber (flatFill W hover) J ν hJ l)) : Fin G.n) =
        W.component (F.loop l)) ∧
      ∀ γ u, Quotient.mk _ u = γ.1 →
        (G.loop (π ((bigonCode W hover).seamNumber (flatFill W hover) J ν hJ γ)) : Fin G.n) =
          W.component (placeComp W hover u) := by
  classical
  let D := bigonCode W hover
  let flat := D.composite (flatFill W hover) J ν hJ
  have hF : F.complexDrawing.comp = F.comp := F.complexDrawing_comp
  have hfreeF : ∀ (d : X.toCode.1.Dart) l, F.comp d ≠ (F.loop l).1 := fun d l h =>
    F.partData.comp_ne_free d l (by rw [hF]; exact h)
  have hfreeG : ∀ (d : Y.toCode.1.Dart) l, G.comp d ≠ (G.loop l).1 := fun d l h =>
    G.partData.comp_ne_free d l (by rw [G.complexDrawing_comp]; exact h)
  have hcorr : ∀ {d d'}, W.Corr d d' → G.comp d' = W.component (F.comp d) := fun {d d'} h => by
    have h' := h.2.1.1
    rw [G.complexDrawing_comp, hF] at h'
    exact h'
  -- the component of a closed curve
  let img : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop (flatFill W hover) → Fin F.n :=
    Sum.elim (fun l => (F.loop l).1) fun γ => placeComp W hover γ.1.out
  let num : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop (flatFill W hover) →
      Fin flat.arcs.loops :=
    Sum.elim (fun l => D.arcLoopNumber (flatFill W hover) J ν hJ l)
      fun γ => D.seamNumber (flatFill W hover) J ν hJ γ
  have himg : ∀ γ u, Quotient.mk _ u = γ.1 → img (.inr γ) = placeComp W hover u := fun γ u hu =>
    placeComp_eq_of_mk W hover (Quotient.out_eq γ.1) hu
  have hnum : Bijective num := by
    have hk : ∀ z, D.loopKind (flatFill W hover) ν (num z) = Sum.map Sum.inl id z := by
      rintro (l | γ)
      exacts [D.loopKind_arcLoopNumber _ J ν hJ l, D.loopKind_seamNumber _ J ν hJ γ]
    refine ⟨fun z z' h => (Sum.inl_injective.sumMap injective_id)
      ((hk z).symm.trans ((congrArg (D.loopKind (flatFill W hover) ν) h).trans (hk z'))),
      fun n => ?_⟩
    rcases D.exists_loop_cases (flatFill W hover) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · exact ⟨.inl l, rfl⟩
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 l
      | succ j => exact Fin.elim0 l
    · exact ⟨.inr γ, rfl⟩
  -- no dart after the move is on one of these components
  have hnodart : ∀ z (d' : Y.toCode.1.Dart), G.comp d' ≠ W.component (img z) := by
    intro z d' h
    obtain ⟨d, hd⟩ := hsurj d'
    have hc := W.component.injective ((hcorr hd).symm.trans h)
    rcases z with l | γ
    · exact hfreeF d l hc
    · obtain ⟨j, p, rfl⟩ := exists_outDart_eq W hover hd.1
      obtain ⟨u, hu⟩ := Quotient.exists_rep γ.1
      rw [himg γ u hu] at hc
      have hrel : D.PlaceRel (flatFill W hover) Finset.univ
          (Sum.inr ⟨j.succ, Sum.inr ⟨(0 : Fin 1), p⟩⟩) u := (placeComp_eq_iff W hover _ _).1 hc
      exact γ.2 _ ((D.mk_eq_of_placeRel _ γ hrel).2 hu) rfl
  have hex' : ∀ z, ∃ l', (G.loop l').1 = W.component (img z) := fun z =>
    (G.exists_dart_or_loop _).resolve_left fun ⟨d', hd'⟩ => hnodart z d' hd'
  choose π₀ hπ₀ using hex'
  have hπinj : Injective π₀ := by
    intro z z' h
    have he : img z = img z' :=
      W.component.injective
          ((hπ₀ z).symm.trans ((congrArg (fun l => (G.loop l).1) h).trans (hπ₀ z')))
    rcases z with l | γ <;> rcases z' with l' | γ'
    · exact congrArg Sum.inl (F.loop.injective (Subtype.ext he))
    · exact absurd he.symm (hfreeF _ l)
    · exact absurd he (hfreeF _ l')
    · obtain ⟨u, hu⟩ := Quotient.exists_rep γ.1
      obtain ⟨u', hu'⟩ := Quotient.exists_rep γ'.1
      rw [himg γ u hu, himg γ' u' hu', placeComp_eq_iff] at he
      exact congrArg Sum.inr (Subtype.ext (((D.mk_eq_of_placeRel _ γ he).1 hu).symm.trans hu'))
  have hπsurj : Surjective π₀ := by
    intro l'
    suffices ∃ z, img z = W.component.symm (G.loop l').1 by
      obtain ⟨z, hz⟩ := this
      refine ⟨z, G.loop.injective (Subtype.ext ((hπ₀ z).trans ?_))⟩
      rw [hz, Equiv.apply_symm_apply]
    rcases F.exists_dart_or_loop (W.component.symm (G.loop l').1) with ⟨d, hd⟩ | ⟨l, hl⟩
    swap
    · exact ⟨.inl l, hl⟩
    obtain ⟨i, y, hy⟩ := (bigonPart W hover).exists_place_eq (isCutShape_bigon _ _) d
    set w : OrientedPlanarArcCode.Place (bigonPart W hover).fill := Sum.inr ⟨i, Sum.inr y⟩
    let u := OrientedPlanarArcCode.holeBack (bigonRetraction _ _) (bigonPart W hover).restPieces w
    have hu : placeComp W hover u = F.comp d := by
      rw [← hy]
      exact ((placeRel_univ_iff_comp W hover _ _).1
        (D.placeRel_holeIncl_holeBack (bigonRetraction _ _) _ (Finset.mem_univ _) w)).symm
    have hnofix : ∀ v, Quotient.mk _ v = (Quotient.mk _ u :
        Quotient (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
          fun i => (flatFill W hover i).arcs) substSeam_involutive)) → substSeam v ≠ v := by
      intro v hv hfix
      have hvu : placeComp W hover v = F.comp d :=
        ((placeComp_eq_iff W hover v u).2 (D.placeRel_of_curve (Quotient.exact hv))).trans hu
      rcases v with (q | ⟨j, q⟩) | ⟨j, q | ⟨c, q⟩⟩
      · exact q.elim0
      · exact Sum.inr_ne_inl hfix
      · exact Sum.inl_ne_inr hfix
      cases j using Fin.cases with
      | zero => exact Fin.elim0 c
      | succ j =>
        obtain ⟨d', hd'⟩ := hex _ (point_outDart_notMem W hover j q)
        refine hfreeG d' l' ((hcorr hd').trans ?_)
        rw [show F.comp (outDart W hover j q) = W.component.symm (G.loop l').1 from hvu.trans hd,
          Equiv.apply_symm_apply]
    exact ⟨.inr ⟨_, hnofix⟩, (himg ⟨_, hnofix⟩ u rfl).trans (hu.trans hd)⟩
  refine ⟨(Equiv.ofBijective num hnum).symm.trans (Equiv.ofBijective π₀ ⟨hπinj, hπsurj⟩),
    fun l => ?_, fun γ u hu => ?_⟩
  · have h : (Equiv.ofBijective num hnum).symm (num (.inl l)) = .inl l :=
      Equiv.ofBijective_symm_apply_apply num hnum _
    show (G.loop (π₀ ((Equiv.ofBijective num hnum).symm (num (.inl l))))).1 = _
    rw [h]
    exact hπ₀ _
  · have h : (Equiv.ofBijective num hnum).symm (num (.inr γ)) = .inr γ :=
      Equiv.ofBijective_symm_apply_apply num hnum _
    show (G.loop (π₀ ((Equiv.ofBijective num hnum).symm (num (.inr γ))))).1 = _
    rw [h, hπ₀, himg γ u hu]

theorem out_eq_start_up (z : (bigonPart W hover).CutEnd) :
    X.toCode.2.out (dartOf ((bigonPart W hover).up (isCutShape_bigon _ _) z)) =
      isStart (bigonPart W hover).strings [] z :=
  (congrArg X.start (inr_dartOf _)).trans
    ((bigonPart W hover).isStart_up (isCutShape_bigon _ _) z).symm

/-- The arcs outside the bigon leave the set of the move. -/
theorem exists_notMem_up (z : (bigonPart W hover).CutEnd) :
    ∃ θ ∈ Ioo 0 (F.complexDrawing.len (dartOf ((bigonPart W hover).up (isCutShape_bigon _ _) z))),
      F.complexDrawing.arcPoint (dartOf ((bigonPart W hover).up (isCutShape_bigon _ _) z)) θ ∉
        W.K := by
  set h := isBigonAt_corner W hover
  have hne : ∀ y y' : (_ : Fin 2) × Fin 4,
      @Eq (ArcEnd (Fin 2) (fun _ => 4) 4) (TangleDiagram.bigon.arcs.pair (Sum.inr y)) (Sum.inr y') →
      dartOf ((bigonPart W hover).up (isCutShape_bigon _ _) z) ≠ h.place y := by
    intro y y' hy e
    refine (bigonPart W hover).not_inner_up (isCutShape_bigon _ _) z ⟨y, y', hy, ?_⟩
    exact (inr_dartOf _).symm.trans ((congrArg (fun d : X.toCode.1.Dart =>
      (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0)) e))
  refine W.exists_arcPoint_notMem _ ?_ ?_ ?_ ?_
  · exact fun e => hne ⟨0, 2⟩ ⟨1, 1⟩ rfl (e.trans h.place_zero_two.symm)
  · exact fun e => hne ⟨0, 3⟩ ⟨1, 0⟩ rfl (e.trans h.place_zero_three.symm)
  · exact fun e => hne ⟨1, 1⟩ ⟨0, 2⟩ rfl (e.trans h.place_one_one.symm)
  · exact fun e => hne ⟨1, 0⟩ ⟨0, 3⟩ rfl (e.trans h.place_one_zero.symm)

include hex hsurj in
/-- **The record of the second frame.**  It is, up to a relabelling that follows the darts and
the curves outside the bigon, the composite with two parallel strands. -/
theorem exists_isRelabelling_parallel
    (hisOver : ∀ d d', W.Corr d d' → Y.toCode.1.isOver d' = X.toCode.1.isOver d) :
    ∃ (m : ℕ) (J : (bigonCode W hover).PieceRegion (flatFill W hover) → Fin m)
      (ν : Fin (Fintype.card ((bigonCode W hover).SeamLoop (flatFill W hover))) ≃
        (bigonCode W hover).SeamLoop (flatFill W hover))
      (hJ : (bigonCode W hover).IsRegionGluing (flatFill W hover) J)
      (e : Fin (∑ i, (flatFill W hover i).numCrossings) ≃ Fin Y.numCrossings)
      (r : Fin (∑ i, (flatFill W hover i).numCrossings) → Fin 4)
      (π : Fin ((bigonCode W hover).composite (flatFill W hover) J ν hJ).arcs.loops ≃
        Fin Y.arcs.loops),
      ((bigonCode W hover).composite (flatFill W hover) J ν hJ).IsRelabelling (Y.ofFrame G) e r π ∧
      (∀ j p, W.Corr (outDart W hover j p)
        (e (flatDart W hover j p).1, ((show Fin 4 from p) + r (flatDart W hover j p).1 : Fin 4))) ∧
      (∀ l, (G.loop (π ((bigonCode W hover).arcLoopNumber (flatFill W hover) J ν hJ l)) : Fin G.n) =
        W.component (F.loop l)) ∧
      ∀ γ u, Quotient.mk _ u = γ.1 →
        (G.loop (π ((bigonCode W hover).seamNumber (flatFill W hover) J ν hJ γ)) : Fin G.n) =
          W.component (placeComp W hover u) := by
  classical
  obtain ⟨ρ, hρ0, hρd, hρl, hρs, hρmid⟩ := exists_movedRegion W
  set h := isBigonAt_corner W hover with hh
  have hup : ∀ (q : Fin 4) (d : X.toCode.1.Dart),
      h.place ((![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩] : Fin 4 → (_ : Fin 2) × Fin 4) q) = d →
      (bigonPart W hover).up (isCutShape_bigon _ _) (bigonEnd W hover q) = dartEnd (R := X) d := by
    intro q d e
    refine (congrArg (bigonPart W hover).dart (endDart_bigon _ _ q)).trans
      ((inr_dartOf _).symm.trans ?_)
    exact congrArg (fun d : X.toCode.1.Dart =>
      (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0)) e
  have h1 : h.place ⟨0, 1⟩ = X.toCode.1.opp (X.toCode.1.rot W.corner) :=
    (h.place_opp ⟨0, 3⟩).trans (congrArg X.toCode.1.opp h.place_zero_three)
  have h3 : h.place ⟨1, 3⟩ = X.toCode.1.opp (X.toCode.1.edge W.corner) :=
    (h.place_opp ⟨1, 1⟩).trans (congrArg X.toCode.1.opp h.place_one_one)
  obtain ⟨m, J, gR, hJ, hgl, hgr⟩ := exists_isRegionGluing_factor W hover ρ (by
    rw [hup 1 _ h1, hup 3 _ h3]
    exact hρmid)
  let ν : Fin (Fintype.card ((bigonCode W hover).SeamLoop (flatFill W hover))) ≃
      (bigonCode W hover).SeamLoop (flatFill W hover) := (Fintype.equivFin _).symm
  obtain ⟨e, r, hμ⟩ := exists_corr_turns W hover hex hsurj
  obtain ⟨π, hπl, hπs⟩ := exists_loopEquiv W hover hex hsurj J ν hJ
  refine ⟨m, J, ν, hJ, e, r, π, ?_, hμ, hπl, hπs⟩
  obtain ⟨hov, hst⟩ := oddOver_start_relabel_of_corr W hover J ν hJ hisOver hμ
  let D := bigonCode W hover
  have hgl' : ∀ z, gR (J (Sum.inl (D.toPlanarArcCode.region z))) = ρ ((X.ofFrame F).region
      (dartEnd (R := X) (dartOf ((bigonPart W hover).up (isCutShape_bigon _ _) z)))) := fun z => by
    rw [hgl]
    refine congrArg ρ (((bigonPart W hover).oldRegion_endRegion (isCutShape_bigon _ _) z).trans ?_)
    exact congrArg (X.ofFrame F).region (inr_dartOf _).symm
  have hsides : ∀ γ, ∃ d, X.toCode.2.out d = true ∧
      (∃ θ ∈ Ioo 0 (F.complexDrawing.len d), F.complexDrawing.arcPoint d θ ∉ W.K) ∧
      (∀ u, Quotient.mk _ u = γ.1 → placeComp W hover u = F.comp d) ∧
      gR (OrientedPlanarArcCode.seamCrossing hJ γ).1 =
        ρ ((X.ofFrame F).region (dartEnd (R := X) d)) ∧
      gR (OrientedPlanarArcCode.seamCrossing hJ γ).2 =
        ρ ((X.ofFrame F).region (dartEnd (R := X) (X.toCode.1.edge d))) := by
    intro γ
    obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram
      (fun i => (flatFill W hover i).arcs) γ
    let S := bigonPart W hover
    let z' := (S.arcs (isCutShape_bigon _ _)).pair z
    have hz' : dartOf (S.up (isCutShape_bigon _ _) z') =
        X.toCode.1.edge (dartOf (S.up (isCutShape_bigon _ _) z)) :=
      (congrArg dartOf (S.up_pair _ z)).trans (Subtangle.edge_dartOf _).symm
    have hsc : OrientedPlanarArcCode.seamCrossing hJ γ =
        D.arcSides (flatFill W hover) J (Sum.inl z) := by
      unfold OrientedPlanarArcCode.seamCrossing
      rw [← hz]
      rfl
    have harc : D.arcSides (flatFill W hover) J (Sum.inl z) =
        if isStart S.strings [] z = true then
          (J (Sum.inl (D.toPlanarArcCode.region z)), J (Sum.inl (D.toPlanarArcCode.region z')))
        else (J (Sum.inl (D.toPlanarArcCode.region z')),
            J (Sum.inl (D.toPlanarArcCode.region z))) :=
      rfl
    have hcomp : ∀ u, Quotient.mk _ u = γ.1 →
        placeComp W hover u = F.comp (dartOf (S.up (isCutShape_bigon _ _) z)) := fun u hu =>
      placeComp_eq_of_mk W hover hu hz
    rw [hsc, harc]
    by_cases hs : isStart S.strings [] z = true
    · refine ⟨dartOf (S.up (isCutShape_bigon _ _) z), (out_eq_start_up W hover z).trans hs,
        exists_notMem_up W hover z, hcomp, ?_, ?_⟩ <;> rw [if_pos hs, hgl']
      exact congrArg (fun d => ρ ((X.ofFrame F).region (dartEnd (R := X) d))) hz'
    · refine ⟨dartOf (S.up (isCutShape_bigon _ _) z'), ?_, exists_notMem_up W hover z',
        fun u hu => (hcomp u hu).trans ?_, ?_, ?_⟩
      · refine ((congrArg X.toCode.2.out hz').trans (X.toCode.2.out_edge _)).trans ?_
        exact (congrArg (!·) (out_eq_start_up W hover z)).trans (by simpa using hs)
      · have hc := comp_edge (A := F.complexDrawing) (dartOf (S.up (isCutShape_bigon _ _) z))
        rw [F.complexDrawing_comp] at hc
        exact hc.symm.trans (congrArg F.comp hz'.symm)
      all_goals rw [if_neg hs, hgl']
      exact congrArg (fun d => ρ ((X.ofFrame F).region (dartEnd (R := X) d)))
        ((congrArg X.toCode.1.edge hz').trans (X.toCode.1.edge_edge _)).symm
  refine isRelabelling_of_map (pair_relabel_of_corr W hover J ν hJ hμ) hov hst gR (fun x => ?_)
    ?_ (fun n => ?_) fun n => ?_
  · rcases x with q | ⟨c, p⟩
    · exact q.elim0
    obtain ⟨j, rfl⟩ := (flatCrossing W hover).surjective c
    let w : Σ i, Fin (flatFill W hover i).numCrossings := ⟨j.succ, (0 : Fin 1)⟩
    show _ = gR (J (Sum.inr ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv w)).1,
      (flatFill W hover (finSigmaFinEquiv.symm (finSigmaFinEquiv w)).1).region
        (Sum.inr ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv w)).2, p⟩)⟩))
    rw [Equiv.symm_apply_apply]
    let ℓ : Fin 4 := ((bigonPart W hover).restPieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
    refine Eq.trans ?_ (hgr j ℓ).symm
    refine (hρd _ _ (hμ j p)).symm.trans (congrArg ρ ?_)
    show _ = (X.ofFrame F).region (Sum.inr ⟨((bigonPart W hover).restCrossing j).1, ℓ + 1⟩)
    refine congrArg (fun a : Fin 4 => (X.ofFrame F).region
      (Sum.inr ⟨((bigonPart W hover).restCrossing j).1, a⟩)) ?_
    dsimp only [ℓ, Subtangle.restPieces]
    rw [(crossingPiece_region _ _ _ p).2, sub_add_cancel]
  · refine Eq.trans ?_ (hgl _).symm
    exact hρ0.symm.trans (congrArg ρ ((bigonPart W hover).oldRegion_cutRegion
      ⟨(X.ofFrame F).base none, (bigonPart W hover).base_ne⟩).symm)
  · show _ = (OrientedPlanarArcCode.compositeSides hJ ν n).map gR
    rcases D.exists_loop_cases (flatFill W hover) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · unfold OrientedPlanarArcCode.compositeSides
      rw [D.loopKind_arcLoopNumber]
      refine (hρl l _ (hπl l)).1.trans ?_
      show _ = Sym2.map gR (((bigonPart W hover).cutSides l).map fun a => J (Sum.inl a))
      refine (congrArg (Sym2.map ρ) ((bigonPart W hover).map_oldRegion_cutSides l).symm).trans ?_
      refine Eq.trans (Sym2.map_map ..) (Eq.trans ?_ (Eq.symm (Sym2.map_map ..)))
      exact congrArg (fun f => Sym2.map f _) (funext fun a => (hgl a).symm)
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 l
      | succ j => exact Fin.elim0 l
    · obtain ⟨d, hd, hesc, hcomp, h1, h2⟩ := hsides γ
      obtain ⟨u, hu⟩ := Quotient.exists_rep γ.1
      unfold OrientedPlanarArcCode.compositeSides
      rw [D.loopKind_seamNumber]
      refine (hρs d _ ((hπs γ u hu).trans (congrArg W.component (hcomp u hu))) hd hesc).1.trans ?_
      show _ = Sym2.map gR s(_, _)
      rw [Sym2.map_mk, h1, h2]
  · show _ = gR (OrientedPlanarArcCode.compositeLeft hJ ν n)
    rcases D.exists_loop_cases (flatFill W hover) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · unfold OrientedPlanarArcCode.compositeLeft
      rw [D.loopKind_arcLoopNumber]
      refine (hρl l _ (hπl l)).2.trans ((congrArg ρ ?_).trans (hgl _).symm)
      exact ((bigonPart W hover).oldRegion_cutRegion ⟨(X.ofFrame F).left l, fun hl =>
        (bigonPart W hover).sides_ne l (show (bigonPart W hover).innerRegion ∈ (X.ofFrame F).sides l
          from hl ▸ (X.ofFrame F).left_mem l)⟩).symm
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 l
      | succ j => exact Fin.elim0 l
    · obtain ⟨d, hd, hesc, hcomp, h1, h2⟩ := hsides γ
      obtain ⟨u, hu⟩ := Quotient.exists_rep γ.1
      unfold OrientedPlanarArcCode.compositeLeft
      rw [D.loopKind_seamNumber]
      exact (hρs d _ ((hπs γ u hu).trans (congrArg W.component (hcomp u hu))) hd hesc).2.trans
        h2.symm

end BarNatan.OrientedTangleDiagram

end
