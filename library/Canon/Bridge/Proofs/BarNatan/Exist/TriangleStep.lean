/-
Elementary cobordisms of third Reidemeister moves are presented by movies of records of frames,
given the picture of the move.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.KinkFrames
import Canon.Bridge.Proofs.BarNatan.Exist.MovedStep
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.BarNatan.Exist.SlidSubtangle
import Canon.Lemmas.Diagram.Raw.Drawing.TriangleRegions

/-!
# Third moves and movies of records

When the drawings of two frames differ by a triangle change, the records of the frames are those
of a slid triangle.  So a third move between frames is a relabelling to the record cut open around
the triangle, the third move in the hole and a relabelling back, and its elementary cobordism is
presented by a movie of records.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_isSlide`;
* `BarNatan.OrientedTangleDiagram.exists_movie_of_triangleChange`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram Diagram.RawPD Diagram.RawPD.ComplexDrawing
open TangleDiagram (relabel)

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (W : F.complexDrawing.TriangleChange G.complexDrawing)

/-- The dart of the second record at a dart of the first after the slide, on all darts. -/
def slidAll (d : X.toCode.1.Dart) : Y.toCode.1.Dart :=
  open Classical in
  if OnSide W.corner d then W.move (X.toCode.1.opp (X.toCode.1.edge d)) else W.slid d

theorem slidAll_onSide {d : X.toCode.1.Dart} (h : OnSide W.corner d) :
    slidAll W d = W.move (X.toCode.1.opp (X.toCode.1.edge d)) := if_pos h

theorem slidAll_opp {d : X.toCode.1.Dart} {i : Fin 3} (hd : d.1 = (W.corner i).1)
    (h : ¬ OnSide W.corner d) :
    slidAll W d = W.move (X.toCode.1.edge (X.toCode.1.opp d)) :=
  (if_neg h).trans (if_pos ⟨i, hd⟩)

/-- The arcs of the second record are those of the first after the slide. -/
theorem edge_slidAll (d : X.toCode.1.Dart) :
    Y.toCode.1.edge (slidAll W d) = slidAll W (X.toCode.1.edge d) := by
  by_cases h : OnSide W.corner d
  · have h' : OnSide W.corner (X.toCode.1.edge d) := W.onSide_edge h
    rw [slidAll_onSide W h, slidAll_onSide W h', X.toCode.1.edge_edge]
    obtain ⟨i, rfl | rfl⟩ := h
    · have e : X.toCode.1.edge (W.corner i) = X.toCode.1.rot (W.corner (i - 1)) := W.edge_corner i
      have hm := W.edge_move (i - 1)
      rw [sub_add_cancel] at hm
      rw [e]
      exact hm
    · have e : X.toCode.1.edge (X.toCode.1.rot (W.corner i)) = W.corner (i + 1) := W.side i
      erw [e]
      have hm := congrArg Y.toCode.1.edge (W.edge_move i)
      exact hm.symm.trans (Y.toCode.1.edge_edge _)
  · have h' : ¬ OnSide W.corner (X.toCode.1.edge d) := fun e =>
      h (X.toCode.1.edge_edge d ▸ W.onSide_edge e)
    exact (congrArg Y.toCode.1.edge (if_neg h)).trans ((W.edge_slid h).trans (if_neg h').symm)

variable (hover : ∀ d, Y.toCode.1.isOver (W.move d) = X.toCode.1.isOver d)

/-- The crossing after the move of a crossing. -/
def movedCrossing : Fin X.numCrossings ≃ Fin Y.numCrossings :=
  Equiv.ofBijective (fun c => (W.move (c, 0)).1) <| by
    have hk : ∀ c (p : ZMod 4), W.move (c, p) = ((W.move (c, 0)).1, p + (W.move (c, 0)).2) := by
      intro c p
      have hs : ∀ q : ZMod 4, W.move (c, q) = ((W.move (c, 0)).1, q + (W.move (c, 0)).2) →
          W.move (c, q + 1) = ((W.move (c, 0)).1, q + 1 + (W.move (c, 0)).2) := fun q h =>
        (W.move_rot (c, q)).trans ((congrArg Y.toCode.1.toRaw.rot h).trans
          (Prod.ext rfl (add_right_comm q _ 1)))
      have b0 : W.move (c, 0) = ((W.move (c, 0)).1, 0 + (W.move (c, 0)).2) :=
        Prod.ext rfl (zero_add _).symm
      rcases (by decide : ∀ p : ZMod 4, p = 0 ∨ p = 0 + 1 ∨ p = 0 + 1 + 1 ∨ p = 0 + 1 + 1 + 1) p
        with rfl | rfl | rfl | rfl
      exacts [b0, hs _ b0, hs _ (hs _ b0), hs _ (hs _ (hs _ b0))]
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · have h' := hk c ((W.move (c', 0)).2 - (W.move (c, 0)).2)
      rw [sub_add_cancel, show (W.move (c, 0)).1 = (W.move (c', 0)).1 from h] at h'
      exact congrArg Prod.fst (W.move.injective h')
    · obtain ⟨⟨a, p⟩, hap⟩ := W.move.surjective (c, 0)
      exact ⟨a, (congrArg Prod.fst (hk a p)).symm.trans (congrArg Prod.fst hap)⟩

/-- The turn of the darts at a crossing in the move. -/
def movedTurn (c : Fin X.numCrossings) : Fin 4 := (W.move (c, 0)).2

theorem move_eq (d : X.toCode.1.Dart) :
    W.move d = (movedCrossing W d.1, ((show Fin 4 from d.2) + movedTurn W d.1 : Fin 4)) := by
  obtain ⟨c, p⟩ := d
  have hs : ∀ q : ZMod 4,
      W.move (c, q) = (movedCrossing W c, ((show Fin 4 from q) + movedTurn W c : Fin 4)) →
      W.move (c, q + 1) =
        (movedCrossing W c, ((show Fin 4 from (q + 1 : ZMod 4)) + movedTurn W c : Fin
            4)) := fun q h =>
    (W.move_rot (c, q)).trans ((congrArg Y.toCode.1.toRaw.rot h).trans
      (Prod.ext rfl (add_right_comm (show Fin 4 from q) _ 1)))
  have b0 : W.move (c, 0) = (movedCrossing W c, ((0 : Fin 4) + movedTurn W c : Fin 4)) :=
    Prod.ext rfl (zero_add _).symm
  rcases (by decide : ∀ p : ZMod 4, p = 0 ∨ p = 0 + 1 ∨ p = 0 + 1 + 1 ∨ p = 0 + 1 + 1 + 1) p
    with rfl | rfl | rfl | rfl
  exacts [b0, hs _ b0, hs _ (hs _ b0), hs _ (hs _ (hs _ b0))]

theorem relabel_eq_move (d : X.toCode.1.Dart) :
    relabel (movedCrossing W) (movedTurn W) (Sum.inr ⟨d.1, d.2⟩) =
      (Sum.inr ⟨(W.move d).1, (W.move d).2⟩ : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0) := by
  rw [move_eq]
  rfl

/-- Every free curve stays free. -/
theorem exists_movedLoop : ∃ π : Fin X.arcs.loops ≃ Fin Y.arcs.loops,
    ∀ l, (G.loop (π l) : Fin G.n) = W.component (F.loop l) := by
  have hd : ∀ d, G.comp (W.move d) = W.component (F.comp d) := fun d => by
    have h := W.comp_move d
    rwa [G.complexDrawing_comp, F.complexDrawing_comp] at h
  have hex : ∀ l, ∃ l', (G.loop l' : Fin G.n) = W.component (F.loop l) := fun l =>
    (G.exists_dart_or_loop _).resolve_left fun ⟨d', h⟩ => by
      obtain ⟨d, rfl⟩ := W.move.surjective d'
      exact F.partData.comp_ne_free d l (by
        rw [F.complexDrawing_comp]
        exact W.component.injective ((hd d).symm.trans h))
  choose π hπ using hex
  refine ⟨Equiv.ofBijective π ⟨fun l l' e => ?_, fun l' => ?_⟩, hπ⟩
  · exact F.loop.injective (Subtype.ext (W.component.injective
      ((hπ l).symm.trans ((congrArg (fun j => (G.loop j).1) e).trans (hπ l')))))
  · rcases F.exists_dart_or_loop (W.component.symm (G.loop l').1) with ⟨d, h⟩ | ⟨l, h⟩
    · refine absurd ?_ (G.partData.comp_ne_free (W.move d) l')
      rw [G.complexDrawing_comp]
      exact (hd d).trans ((congrArg W.component h).trans (W.component.apply_symm_apply _))
    · refine ⟨l, G.loop.injective (Subtype.ext ((hπ l).trans ?_))⟩
      exact (congrArg W.component h).trans (W.component.apply_symm_apply _)

/-- A dart as a marked point. -/
abbrev dartMark {R : OrientedTangleDiagram []} (d : R.toCode.1.Dart) :
    ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨d.1, d.2⟩

/-- The map of the regions of the two frames. -/
theorem exists_slidRegion (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hπ : ∀ l, (G.loop (π l) : Fin G.n) = W.component (F.loop l)) :
    ∃ ρ : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions,
      (Y.ofFrame G).base none = ρ ((X.ofFrame F).base none) ∧
      (∀ d, ¬ OnSide W.corner d → (Y.ofFrame G).region (dartMark (R := Y) (W.slid d)) =
        ρ ((X.ofFrame F).region (dartMark (R := X) d))) ∧
      ∀ l, (Y.ofFrame G).sides (π l) = ((X.ofFrame F).sides l).map ρ ∧
        (Y.ofFrame G).left (π l) = ρ ((X.ofFrame F).left l) := by
  classical
  let A := F.complexDrawing
  let M := F.partData
  let M' := G.partData
  have hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, M.free j = i := fun i => by
    rw [F.complexDrawing_comp]; exact F.exists_dart_or_loop i
  have hinter : (⋃ p, M.partSet p) ∩ W.K = A.support ∩ W.K := by
    refine congrArg (· ∩ W.K) (subset_antisymm (iUnion_subset fun p =>
        M.partSet_subset_support p) ?_)
    rintro q ⟨i, t, rfl⟩
    exact mem_iUnion.2 (M.curve_mem_partSet hcov i t)
  obtain ⟨g, hg0, hg, -, hgf⟩ := M.exists_regionMap_of_agree M' W.isCompact
    W.isPreconnected_compl (hinter ▸ W.isPreconnected_inter) hcov W.component W.agree
  let gV : (_ → (X.toCode.1.toRaw.Dart → ℤ) → ℤ) → Fin (Y.ofFrame G).regions := fun v =>
    if h : g v ∈ M'.values then Y.frameRegion G h else Y.frameRegion G (Set.mem_insert _ _)
  let ρ : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions := fun a =>
    gV ((X.frameRegionEquiv F).symm a).1
  have hρ : ∀ {v} (hv : v ∈ M.values), ρ (X.frameRegion F hv) = gV v := fun {v} hv => by
    simp only [ρ, frameRegion, Equiv.symm_apply_apply]
  have hgV : ∀ {v v'} (hv' : v' ∈ M'.values), g v = v' → gV v = Y.frameRegion G hv' :=
    fun {v v'} hv' e => by
    subst e
    exact dif_pos hv'
  refine ⟨ρ, ((hρ _).trans (hgV _ hg0)).symm, fun d hd => ?_, fun l => ?_⟩
  · exact ((hρ _).trans (hgV (M'.sideValue_mem _) (W.regionMap_slid M M' hg hd))).symm
  · obtain ⟨hi, ho, hset, hcur, hvel⟩ :=
      hgf l (π l) (hπ l) (W.notMem_of_forall_ne _ fun d => M.comp_ne_free d l)
    have hI : ρ (X.frameRegion F (M.innerValue_mem l)) = Y.frameRegion G (M'.innerValue_mem _) :=
      (hρ _).trans (hgV _ hi)
    have hO : ρ (X.frameRegion F (M.outerValue_mem l)) = Y.frameRegion G (M'.outerValue_mem _) :=
      (hρ _).trans (hgV _ ho)
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ (Sym2.map_mk ρ _ _).symm
      exact congrArg₂ (fun a b => s(a, b)) hI.symm hO.symm
    · have hiff : (∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), G.complexDrawing.curve (M'.free (π l)) 0 +
            ε * (G.complexDrawing.velocity (M'.free (π l)) 0 * Complex.I) ∈
              Jordan.inside (M'.loopSet (π l))) ↔
          ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), A.curve (M.free l) 0 +
            ε * (A.velocity (M.free l) 0 * Complex.I) ∈ Jordan.inside (M.loopSet l) :=
        Iff.of_eq (by rw [hset, hcur, hvel])
      simp only [ofFrame]
      split_ifs with h1 h2 h2
      exacts [hI.symm, absurd (hiff.1 h1) h2, absurd (hiff.2 h2) h1, hO.symm]

include hover in
/-- **The records of the frames of a third move are those of a slid triangle.** -/
theorem exists_isSlide (hmix : ∃ i, X.toCode.1.isOver (W.corner i) ≠
      X.toCode.1.isOver (W.corner 0))
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hπ : ∀ l, (G.loop (π l) : Fin G.n) = W.component (F.loop l)) :
    ∃ g, IsSlide (X.ofFrame F) (Y.ofFrame G)
      (fun j => ⟨(X.toCode.1.rot (W.corner j)).1, (X.toCode.1.rot (W.corner j)).2⟩)
      (movedCrossing W) (movedTurn W) π
      (fun x => dartMark (R := Y) (slidAll W (dartOf x))) g := by
  obtain ⟨g, hbase, hg, hloop⟩ := exists_slidRegion W π hπ
  obtain ⟨hv0, hvface, hvfree⟩ := W.face_value F.partData
  let P := X.toCode.1
  have hend : ∀ j, (Sum.inr ⟨(P.rot (W.corner j)).1, (show Fin 4 from (P.rot (W.corner j)).2) - 1⟩ :
      ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) = dartMark (R := X) (W.corner j) := fun j =>
    congrArg (fun q : Fin 4 => (Sum.inr ⟨(W.corner j).1, q⟩ :
      ArcEnd (Fin X.numCrossings) (fun _ => 4) 0))
      (add_sub_cancel_right (show Fin 4 from (W.corner j).2) 1)
  have hmove : ∀ d, dartMark (R := Y) (W.move d) =
      relabel (movedCrossing W) (movedTurn W) (dartMark (R := X) d) := fun d =>
    (relabel_eq_move W d).symm
  have hside : ∀ j, P.edge (P.rot (W.corner j)) = W.corner (j + 1) := W.side
  have hedge : ∀ j, P.edge (W.corner (j + 1)) = P.rot (W.corner j) := fun j => by
    rw [← hside j, P.edge_edge]
  have hplus : ∀ j,
      (Sum.inr ⟨(P.rot (W.corner j)).1, (show Fin 4 from (P.rot (W.corner j)).2) + 1⟩ :
      ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) = dartMark (R := X) (P.opp (W.corner j)) :=
    fun j => congrArg (fun q : Fin 4 => (Sum.inr ⟨(W.corner j).1, q⟩ :
      ArcEnd (Fin X.numCrossings) (fun _ => 4) 0))
      ((by decide : ∀ p : Fin 4, p + 1 + 1 = p + 2) (W.corner j).2)
  refine ⟨g, ?_, fun j => ?_, ?_, fun x hx => ?_, ?_, fun l => ?_, fun x => ?_, fun c => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun c p hc => ?_, fun x => ?_,
    fun x hx => ?_, hbase, fun l => (hloop l).1, fun l => (hloop l).2⟩
  · exact W.crossing_injective
  · exact (inr_dartOf _).symm.trans
      ((congrArg (dartMark (R := X)) (hside j)).trans (hend (j + 1)).symm)
  · obtain ⟨j, h1, h2⟩ : ∃ j, (!X.toCode.1.isOver (W.corner j)) = true ∧
        X.toCode.1.isOver (W.corner (j + 1)) = true :=
      (by decide : ∀ f : Fin 3 → Bool, (∃ i, f i ≠ f 0) →
        ∃ j, (!f j) = true ∧ f (j + 1) = true) (fun i => X.toCode.1.isOver (W.corner i)) hmix
    have k : ∀ (p : Fin 4) (b : Bool), (decide (p + 1 = 1 ∨ p + 1 = 3) == b) =
        !(decide (p = 1 ∨ p = 3) == b) := by decide
    exact ⟨j, (k (W.corner j).2 (X.oddOver (W.corner j).1)).trans h1,
      ((by decide : ∀ (p : Fin 4) (b : Bool), (decide (p + 1 - 1 = 1 ∨ p + 1 - 1 = 3) == b) =
        (decide (p = 1 ∨ p = 3) == b)) (W.corner (j + 1)).2
          (X.oddOver (W.corner (j + 1)).1)).trans h2⟩
  · have hv : F.partData.sideValue (dartOf x) = F.partData.sideValue (P.rot (W.corner 0)) :=
      congrArg Subtype.val ((X.frameRegionEquiv F).injective hx)
    obtain ⟨j, hj⟩ := hvface _ hv
    exact ⟨j, (inr_dartOf x).symm.trans (congrArg (dartMark (R := X)) hj)⟩
  · intro e
    exact hv0 (congrArg Subtype.val ((X.frameRegionEquiv F).injective e)).symm
  · intro e
    rcases Sym2.mem_iff.1 e with e | e
    · exact (hvfree l).1 (congrArg Subtype.val ((X.frameRegionEquiv F).injective e)).symm
    · exact (hvfree l).2 (congrArg Subtype.val ((X.frameRegionEquiv F).injective e)).symm
  · rcases x with q | ⟨c, p⟩
    · exact q.elim0
    · exact (congrArg Y.toCode.2.out (move_eq W (c, p))).symm.trans (W.out_move (c, p))
  · have h := (congrArg Y.toCode.1.isOver (move_eq W (c, 0))).symm.trans (hover (c, 0))
    change (decide ((0 : Fin 4) + movedTurn W c = 1 ∨ (0 : Fin 4) + movedTurn W c = 3) ==
        Y.oddOver (movedCrossing W c)) =
      (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) == X.oddOver c) at h
    have key : ∀ (a b : Bool) (u : Fin 4),
        (decide ((0 : Fin 4) + u = 1 ∨ (0 : Fin 4) + u = 3) == b) =
          (decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) == a) →
        b = (a != decide (u = 1 ∨ u = 3)) := by decide
    exact key _ _ _ h
  · exact (congrArg (dartMark (R := Y)) ((slidAll_onSide W (d := P.rot (W.corner j))
      ⟨j, .inr rfl⟩).trans (congrArg (fun e => W.move (P.opp e)) (hside j)))).trans
      ((hmove _).trans (congrArg (relabel (movedCrossing W) (movedTurn W)) (hplus (j + 1)).symm))
  · refine (congrArg (fun z => dartMark (R := Y) (slidAll W (dartOf z))) (hend (j + 1))).trans ?_
    exact (congrArg (dartMark (R := Y)) ((slidAll_onSide W (d := W.corner (j + 1))
      ⟨j + 1, .inl rfl⟩).trans (congrArg (fun e => W.move (P.opp e)) (hedge j)))).trans (hmove _)
  · exact (congrArg (dartMark (R := Y)) ((slidAll_opp W (i := j)
      (d := P.opp (P.rot (W.corner j))) rfl (W.not_onSide_opp_rot j)).trans
      (congrArg W.move ((congrArg P.edge (P.opp_opp _)).trans (hside j))))).trans
      ((hmove _).trans (congrArg (relabel (movedCrossing W) (movedTurn W)) (hend (j + 1)).symm))
  · refine (congrArg (fun z => dartMark (R := Y) (slidAll W (dartOf z))) (hplus (j + 1))).trans ?_
    exact (congrArg (dartMark (R := Y)) ((slidAll_opp W (i := j + 1)
      (d := P.opp (W.corner (j + 1))) rfl (W.not_onSide_opp (j + 1))).trans
      (congrArg W.move ((congrArg P.edge (P.opp_opp _)).trans (hedge j))))).trans (hmove _)
  · have hoff : ¬ ∃ i, ((c, (p : ZMod 4)) : X.toCode.1.Dart).1 = (W.corner i).1 :=
      fun ⟨i, hi⟩ => hc i hi
    have hns : ¬ OnSide W.corner ((c, (p : ZMod 4)) : X.toCode.1.Dart) := fun ⟨i, hi⟩ =>
      hc i (by rcases hi with e | e <;> exact congrArg Prod.fst e)
    show dartMark (R := Y) (slidAll W (c, p)) = _
    rw [show slidAll W (c, p) = W.move (c, p) from (if_neg hns).trans (if_neg hoff)]
    exact hmove _
  · exact (inr_dartOf _).symm.trans ((congrArg (dartMark (R := Y))
      (edge_slidAll W (dartOf x))).trans
      (congrArg (fun d => dartMark (R := Y) (slidAll W d))
        (congrArg (fun z => dartOf (X.arcs.pair z)) (inr_dartOf x))))
  · have hns : ¬ OnSide W.corner (dartOf x) := by
      rintro ⟨i, e | e⟩
      · refine (hx (i - 1)).2 ((inr_dartOf x).symm.trans
          ((congrArg (dartMark (R := X)) e).trans ?_))
        exact (congrArg (fun l => dartMark (R := X) (W.corner l)) (sub_add_cancel i 1).symm).trans
          (hend (i - 1 + 1)).symm
      · exact (hx i).1 ((inr_dartOf x).symm.trans (congrArg (dartMark (R := X)) e))
    show (Y.ofFrame G).region (dartMark (R := Y) (slidAll W (dartOf x))) = _
    rw [show slidAll W (dartOf x) = W.slid (dartOf x) from if_neg hns, hg _ hns]
    exact congrArg (fun z => g ((X.ofFrame F).region z)) (inr_dartOf x)

variable {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X.toCode Y.toCode}

include hover in
/-- **A third move is a movie of records.** -/
theorem exists_movie_of_triangleChange (hs : Knot.IsReidemeisterStep F G E s)
    (hmix : ∃ i, X.toCode.1.isOver (W.corner i) ≠ X.toCode.1.isOver (W.corner 0))
    (hdart : ∀ d d', s.dart d d' ↔ d' = W.move d)
    (hloop : ∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = W.component (F.loop j))
    (hloopDart : ∀ j d', s.loopDart j d' ↔ G.comp d' = W.component (F.loop j))
    (hdartLoop : ∀ d j', s.dartLoop d j' ↔ (G.loop j' : Fin G.n) = W.component (F.comp d)) :
    ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (X.frameOfFrame F) J (Y.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ m.IsDeathFree := by
  obtain ⟨π, hπ⟩ := exists_movedLoop W
  obtain ⟨g, H⟩ := exists_isSlide W hover hmix π hπ
  obtain ⟨Z, Z', e, r, π₁, h₁, e', r', π₂, h₂, t, hkind, hd, hl, hld, hdl⟩ := H.exists_act
  refine Exists.imp (fun _ => Exists.imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2 (by rw [hkind]; exact fun h => nomatch h)⟩)
    (exists_movie_of_three h₁ h₂ t ?_)
  unfold Knot.MovieStep.IsRealizedBy
  rw [hkind]
  have hcomp : ∀ d, G.comp (W.move d) = W.component (F.comp d) := fun d => by
    have h := W.comp_move d
    rwa [G.complexDrawing_comp, F.complexDrawing_comp] at h
  refine IsRelabelling.isReidemeisterStep_frame h₁.symm h₂.symm (F := X.frameOfFrame F)
    (G := Y.frameOfFrame G) hs _ (fun d d' => ?_) (fun l l' => ?_) (fun l d' => ?_) fun d l' => ?_
  · obtain ⟨x, rfl⟩ := h₁.mapDart_surjective d
    obtain ⟨y, rfl⟩ := h₂.mapDart_surjective d'
    rw [h₁.mapDart_symm, h₂.mapDart_symm]
    refine (hd x y).trans (Iff.trans ?_ (hdart _ _).symm)
    erw [relabel_eq_move W (h₁.mapDart x)]
    exact eq_comm
  · obtain ⟨n, rfl⟩ := π₁.surjective l
    obtain ⟨n', rfl⟩ := π₂.surjective l'
    rw [π₁.symm_apply_apply, π₂.symm_apply_apply]
    refine (hl n n').trans (Iff.trans ?_ (hloop _ _).symm)
    refine ⟨fun h => h ▸ hπ _, fun h => ?_⟩
    exact G.loop.injective (Subtype.ext ((hπ _).trans h.symm))
  · refine iff_of_false (hld _ _) fun h => ?_
    obtain ⟨d, rfl⟩ := W.move.surjective d'
    exact F.partData.comp_ne_free d l (by
      rw [F.complexDrawing_comp]
      exact W.component.injective ((hcomp d).symm.trans ((hloopDart l _).1 h)))
  · refine iff_of_false (hdl _ _) fun h => ?_
    refine G.partData.comp_ne_free (W.move d) l' ?_
    rw [G.complexDrawing_comp]
    exact (hcomp d).trans ((hdartLoop d l').1 h).symm

end BarNatan.OrientedTangleDiagram

end
