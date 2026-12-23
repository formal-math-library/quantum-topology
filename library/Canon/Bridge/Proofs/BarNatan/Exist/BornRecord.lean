/-
The record of a frame after a birth is the record before it with a circle in a hole.
-/
import Canon.Bridge.Proofs.Knot.Movie.BornPlane
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.BarNatan.HoleCut
import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap
import Canon.Lemmas.Jordan.Eilenberg

/-!
# The records of the two frames of a birth

At a birth between frames the record with the regions of the second frame is, up to a
relabelling, the record with the regions of the first frame with one circle put in a hole in the
region where the circle is born.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_hole_of_isBirthStep`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Function

namespace BarNatan.OrientedTangleDiagram

open TangleDiagram (relabel)

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {E : Knot.LinkCobordism F.link G.link}

/-- A record carried onto another but for one free curve on a circle around a point away from
the drawing gives it, with one circle put in a hole in the region of that point. -/
private theorem exists_hole_of_isCarriedBy {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ⊕ Fin 1 ≃ Fin Y.arcs.loops}
    (hpair : ∀ x, Y.arcs.pair (relabel e r x) = relabel e r (X.arcs.pair x))
    (hover : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hstart : ∀ x, Y.start (relabel e r x) = X.start x)
    {μ : (toPD X).Dart → (toPD Y).Dart} (hμ : ∀ x, dartOf (relabel e r x) = μ (dartOf x))
    {eC : Fin F.n → Fin G.n} {j₀ : Fin G.n} {φ φ' : Fin F.n → ℝ → ℝ}
    (H : F.complexDrawing.IsCarriedBy G.complexDrawing (Homeomorph.refl ℂ) eC φ φ' μ)
    (hfree : ∀ l, (G.loop (π (Sum.inl l))).1 = eC (F.loop l).1)
    (hnew : (G.loop (π (Sum.inr 0))).1 = j₀) (hall : ∀ j, j = j₀ ∨ j ∈ range eC)
    {c' : ℂ} {R rr : ℝ} (hR : 0 < R) (hRr : R < rr)
    (hA : ∀ i t, rr < ‖F.complexDrawing.curve i t - c'‖)
    (hB : range (G.complexDrawing.curve j₀) = Metric.sphere c' R) :
    ∃ (r₀ : Fin (X.ofFrame F).regions) (b : Bool),
      ((X.ofFrame F).holeRecord r₀ 1 fun _ => b).IsRelabelling (Y.ofFrame G)
        (((X.ofFrame F).holeCrossing r₀ 1 fun _ => b).symm.trans e)
        (fun c => r (((X.ofFrame F).holeCrossing r₀ 1 fun _ => b).symm c))
        (((X.ofFrame F).holeLoop r₀ 1 fun _ => b).symm.trans π) := by
  classical
  set j' := π (Sum.inr 0) with hj'
  let K := Metric.closedBall c' R
  let B := G.complexDrawing
  have hAfar : ∀ {x : ℂ} i, x ∈ F.partData.partSet i → rr < ‖x - c'‖ := fun {x} i hx => by
    obtain ⟨k, t, rfl⟩ := F.partData.partSet_subset_support i hx
    exact hA k t
  have hcircle : ∀ t, ‖B.curve j₀ t - c'‖ = R := fun t =>
    mem_sphere_iff_norm.1 (hB.subset (mem_range_self t))
  have hBfar : ∀ {x : ℂ} i, x ∈ G.partData.partSet i → ‖x - c'‖ = R ∨ rr < ‖x - c'‖ :=
    fun {x} i hx => by
    obtain ⟨k, t, rfl⟩ := G.partData.partSet_subset_support i hx
    rcases hall k with rfl | ⟨k, rfl⟩
    · exact .inl (hcircle t)
    · obtain ⟨u, rfl⟩ := H.surjective k t
      rw [← H.curve]
      exact .inr (hA k u)
  have hmaps : ∀ x, (∀ i, x ∉ F.partData.partSet i) → x ∉ K →
      ∀ i, (Homeomorph.refl ℂ) x ∉ G.partData.partSet i := fun x hx hxK i hi => by
    by_cases hij : i = .inr j'
    · subst hij
      obtain ⟨t, ht⟩ : x ∈ range (B.curve (G.loop j').1) := hi
      refine hxK (mem_closedBall_iff_norm.2 ?_)
      rw [← ht, hnew, hcircle]
    · obtain ⟨i', hi'⟩ := H.mem_partSet_of_range (M := F.partData) (M' := G.partData)
        (π := fun l => π (Sum.inl l)) hfree (fun j hj => by
          subst hj
          rcases hπ : π.symm j with l | z
          · exact ⟨l, π.eq_symm_apply.1 hπ.symm⟩
          · refine absurd ?_ hij
            rw [hj', ← Subsingleton.elim z (0 : Fin 1)]
            exact congrArg Sum.inr (π.eq_symm_apply.1 hπ.symm).symm) hi
      exact hx i' hi'
  obtain ⟨g, hg, hg0, hgd, hgs, hgl⟩ := H.exists_regionMap_of_maps (M := F.partData)
    (M' := G.partData) (π := fun l => π (Sum.inl l)) hfree (K := K)
    (isCompact_closedBall _ _) (Jordan.isPreconnected_compl_closedBall _ _)
    (fun i => disjoint_left.2 fun x hx hxK =>
      (hAfar i hx).not_ge ((mem_closedBall_iff_norm.1 hxK).trans hRr.le)) hmaps
  have hmem : ∀ v ∈ F.partData.values, g v ∈ G.partData.values := by
    rintro v (rfl | (⟨d, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [hg0]; exact .inl rfl
    · rw [hgd]; exact G.partData.sideValue_mem _
    all_goals
      rcases Sym2.eq_iff.1 (hgs j) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | (rw [h1]; first | exact G.partData.innerValue_mem _ | exact G.partData.outerValue_mem _)
        | (rw [h2]; first | exact G.partData.innerValue_mem _ | exact G.partData.outerValue_mem _)
  let gR : Fin (X.ofFrame F).regions → Fin (Y.ofFrame G).regions := fun a =>
    Y.frameRegion G (hmem _ ((X.frameRegionEquiv F).symm a).2)
  have hgR : ∀ {v} (hv : v ∈ F.partData.values) {v'} (hv' : v' ∈ G.partData.values), g v = v' →
      gR (X.frameRegion F hv) = Y.frameRegion G hv' := fun {v} hv {v'} hv' he => by
    simp only [gR, frameRegion, Equiv.symm_apply_apply]
    exact congrArg (Y.frameRegionEquiv G) (Subtype.ext he)
  -- the region of the circle
  have hr : 0 < rr := hR.trans hRr
  have hball : ∀ x ∈ Metric.closedBall c' rr, ∀ i, x ∉ F.partData.partSet i := fun x hx i hi =>
    (hAfar i hi).not_ge (mem_closedBall_iff_norm.1 hx)
  set v := fun i => F.partData.partWinding i c'
  have hv_mem : v ∈ F.partData.values :=
    F.partData.partWinding_mem_values (hball c' (Metric.mem_closedBall_self hr.le))
  obtain ⟨w, hw, hsides'⟩ : ∃ w, ∃ hw : w ∈ G.partData.values,
      s(G.partData.innerValue j', G.partData.outerValue j') = s(g v, w) := by
    have hnear : ∀ q, ‖q - c'‖ < rr → R < ‖q - c'‖ →
        (fun i => G.partData.partWinding i q) = g v := fun q hq hqR => by
      have hq' : q ∈ Metric.closedBall c' rr := mem_closedBall_iff_norm.2 hq.le
      refine (hg q (hball q hq') fun h => hqR.not_ge (mem_closedBall_iff_norm.1 h)).symm.trans
        (congrArg g ?_)
      exact F.partData.partWinding_eq_of_isPreconnected (convex_closedBall c' rr).isPreconnected
        (fun i => disjoint_left.2 fun x hx => hball x hx i) hq' (Metric.mem_closedBall_self hr.le)
    have hloop : ∀ q, ‖q - B.curve (G.partData.free j') 0‖ < rr - R → ‖q - c'‖ < rr := by
      intro q hq
      have h1 := norm_sub_le_norm_sub_add_norm_sub q (B.curve (G.partData.free j') 0) c'
      rw [show G.partData.free j' = j₀ from hnew] at hq h1
      linarith [hcircle 0]
    obtain ⟨p, hp, -, hpoff, hpv⟩ :=
      G.partData.exists_dist_lt_partWinding_eq_innerValue j' 0 (sub_pos.2 hRr)
    obtain ⟨q, hq, -, hqoff, hqv⟩ :=
      G.partData.exists_dist_lt_partWinding_eq_outerValue j' 0 (sub_pos.2 hRr)
    rw [dist_eq_norm] at hp hq
    have hoffR : ∀ {z}, (∀ i, z ∉ G.partData.partSet i) →
        ‖z - B.curve (G.partData.free j') 0‖ < rr - R → R < ‖z - c'‖ ∨ z ∈ Metric.ball c' R := by
      intro z hz hzd
      rcases lt_trichotomy ‖z - c'‖ R with h | h | h
      · exact .inr (mem_ball_iff_norm.2 h)
      · refine absurd ?_ (hz (.inr j'))
        show z ∈ range (B.curve (G.loop j').1)
        rw [hnew]
        exact hB.symm.subset (mem_sphere_iff_norm.2 h)
      · exact .inl h
    rcases hoffR hqoff hq with hqR | hqR
    · exact ⟨_, G.partData.innerValue_mem j', by
        rw [← hnear q (hloop q hq) hqR, funext hqv, Sym2.eq_swap]⟩
    rcases hoffR hpoff hp with hpR | hpR
    · exact ⟨_, G.partData.outerValue_mem j', by rw [← hnear p (hloop p hp) hpR, funext hpv]⟩
    refine absurd ((funext hpv).symm.trans ((G.partData.partWinding_eq_of_isPreconnected
      (convex_ball c' R).isPreconnected (fun i => disjoint_left.2 fun x hx hxi => ?_) hpR hqR).trans
      (funext hqv))) (G.partData.innerValue_ne_outerValue j')
    rcases hBfar i hxi with h | h <;> linarith [mem_ball_iff_norm.1 hx]
  let r₀ : Fin (X.ofFrame F).regions := X.frameRegion F hv_mem
  let new : Fin (Y.ofFrame G).regions := Y.frameRegion G hw
  let b : Bool := decide ((Y.ofFrame G).left j' = new)
  have hnewSides : (Y.ofFrame G).sides j' = s(gR r₀, new) := by
    show s(Y.frameRegion G (G.partData.innerValue_mem j'),
      Y.frameRegion G (G.partData.outerValue_mem j')) = _
    rw [hgR hv_mem (hmem v hv_mem) rfl]
    have hfr : ∀ {u u'} (hu : u ∈ G.partData.values) (hu' : u' ∈ G.partData.values), u = u' →
        Y.frameRegion G hu = Y.frameRegion G hu' := fun _ _ h =>
      congrArg (Y.frameRegionEquiv G) (Subtype.ext h)
    rcases Sym2.eq_iff.1 hsides' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg₂ (fun a b => s(a, b)) (hfr _ _ h1) (hfr _ hw h2)
    · exact (congrArg₂ (fun a b => s(a, b)) (hfr _ hw h1) (hfr _ _ h2)).trans Sym2.eq_swap
  have hw0 : ∀ (n : ℕ) (P₀ : Diagram.RawPD) (o₀ : P₀.Orientation) (C : P₀.ComplexDrawing o₀ n)
      (i : Fin n), 0 < ComplexCurve.cross (C.velocity i 0) (C.velocity i 0 * Complex.I) :=
    fun n P₀ o₀ C i => by
    rw [ComplexCurve.cross_mul_self_left, Complex.I_im, mul_one]
    exact Complex.normSq_pos.2 (C.velocity_ne_zero i 0)
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q] {a a' u u'}
      (ha : a ∈ F.partData.values) (ha' : a' ∈ F.partData.values) (hu : u ∈ G.partData.values)
      (hu' : u' ∈ G.partData.values), g (if p then a else a') = (if q then u else u') →
      (if q then Y.frameRegion G hu else Y.frameRegion G hu') =
        gR (if p then X.frameRegion F ha else X.frameRegion F ha') := by
    intro p q _ _ a a' u u' ha ha' hu hu' h
    by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, if_true, if_false] at h ⊢
    · exact (hgR ha hu h).symm
    · exact (hgR ha hu' h).symm
    · exact (hgR ha' hu h).symm
    · exact (hgR ha' hu' h).symm
  refine ⟨r₀, b, isRelabelling_holeRecord (R := X.ofFrame F) (U := Y.ofFrame G) r₀ 1 _
    e r π hpair hover hstart gR (fun _ => new) (fun x => ?_) (hgR _ _ hg0).symm (fun l => ?_)
    (fun l => ?_) (fun z => ?_) fun z => ?_⟩
  · exact (hgR _ _ ((hgd (dartOf x)).trans (congrArg G.partData.sideValue (hμ x).symm))).symm
  · show s(Y.frameRegion G (G.partData.innerValue_mem (π (Sum.inl l))),
      Y.frameRegion G (G.partData.outerValue_mem (π (Sum.inl l)))) = _
    refine Eq.trans ?_ (Sym2.map_mk gR _ _).symm
    rcases Sym2.eq_iff.1 (hgs l) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hgR _ (G.partData.innerValue_mem _) h1, hgR _ (G.partData.outerValue_mem _) h2]
      rfl
    · rw [hgR _ (G.partData.outerValue_mem _) h1, hgR _ (G.partData.innerValue_mem _) h2,
        Sym2.eq_swap]
      rfl
  · simp only [ofFrame]
    exact hite _ _ (F.partData.innerValue_mem l) (F.partData.outerValue_mem l)
      (G.partData.innerValue_mem _) (G.partData.outerValue_mem _)
      (hgl l _ _ (hw0 _ _ _ F.complexDrawing _) (hw0 _ _ _ B _))
  · rw [Subsingleton.elim z (0 : Fin 1)]
    exact hnewSides
  · rw [Subsingleton.elim z (0 : Fin 1)]
    show (Y.ofFrame G).left j' = if b then new else gR r₀
    by_cases hb : (Y.ofFrame G).left j' = new
    · simp [b, hb]
    · have hmemS := (Y.ofFrame G).left_mem j'
      rw [hnewSides, Sym2.mem_iff] at hmemS
      simpa [b, hb] using hmemS.resolve_right hb

/-- **The records of a birth.**  The record of the second frame relabels from the record of the
first frame with a circle in a hole, and the step relates what the relabelling does. -/
theorem exists_hole_of_isBirthStep {s : Knot.MovieStep X.toCode Y.toCode}
    (hs : Knot.IsBirthStep F G E s) :
    ∃ (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
      (π : Fin X.arcs.loops ⊕ Fin 1 ≃ Fin Y.arcs.loops) (r₀ : Fin (X.ofFrame F).regions)
      (b : Bool),
      ((X.ofFrame F).holeRecord r₀ 1 fun _ => b).IsRelabelling (Y.ofFrame G)
          (((X.ofFrame F).holeCrossing r₀ 1 fun _ => b).symm.trans e)
          (fun c => r (((X.ofFrame F).holeCrossing r₀ 1 fun _ => b).symm c))
          (((X.ofFrame F).holeLoop r₀ 1 fun _ => b).symm.trans π) ∧
        (∀ d d', s.dart d d' ↔ d' = dartOf (relabel e r (Sum.inr ⟨d.1, d.2⟩))) ∧
        (∀ l l', s.loop l l' ↔ π (Sum.inl l) = l') ∧ (∀ l d', ¬ s.loopDart l d') ∧
        ∀ d l', ¬ s.dartLoop d l' := by
  classical
  obtain ⟨_, _, _, _, M, -, -, -, -, -, -, hc, hl⟩ := hs.exists_movie
  obtain ⟨hsd, hsl, hsld, hsdl⟩ := hs.relations (fun k => M.crossing k) hc
    (fun k => M.circle
        (k.castSucc : Fin ((X.toCode.1.toLinkDiagram X.toCode.2).numFreeCircles + 1)))
    hl
  obtain ⟨c, R, rr, eC, j₀, φ, hR, hRr, hfar, heC, hφ, hlink, hall, hj₀⟩ := hs.exists_planeData
  set P := toPD X
  set P' := toPD Y
  let sl : Fin X.numCrossings × Fin 4 ≃ P.Dart := P.slotDart (toOrientation X)
  let sl' : Fin Y.numCrossings × Fin 4 ≃ P'.Dart := P'.slotDart (toOrientation Y)
  let e : Fin X.numCrossings ≃ Fin Y.numCrossings := M.crossing
  let π : Fin X.arcs.loops ⊕ Fin 1 ≃ Fin Y.arcs.loops :=
    (finSumFinEquiv (m := X.arcs.loops) (n := 1)).trans M.circle
  let μ : P.Dart → P'.Dart := fun d => sl' (Prod.map e id (sl.symm d))
  let r' : Fin X.numCrossings → ZMod 4 := fun c =>
    P'.underInPos (toOrientation Y) (e c) - P.underInPos (toOrientation X) c
  let r : Fin X.numCrossings → Fin 4 := r'
  have hμ' : ∀ (c : P.Crossing) (p : ZMod 4), μ (c, p) = (e c, p + r' c) := by
    intro c p
    refine Prod.ext rfl ?_
    show P'.underInPos (toOrientation Y) (e c) + (ZMod.finEquiv 4)
        ((ZMod.finEquiv 4).symm (p - P.underInPos (toOrientation X) c)) =
      p + (P'.underInPos (toOrientation Y) (e c) - P.underInPos (toOrientation X) c)
    rw [RingEquiv.apply_symm_apply]
    ring
  have hμ : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      dartOf (relabel e r x) = μ (dartOf x) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact (hμ' c p).symm
  have hout : ∀ d, (toOrientation Y).out (μ d) = (toOrientation X).out d := fun d => by
    conv_rhs => rw [← sl.apply_symm_apply d]
    show (toOrientation Y).out (P'.slotDart _ _) = (toOrientation X).out (P.slotDart _ _)
    refine (Diagram.PD.out_slotDart _ _ _).trans (Eq.trans ?_ (Diagram.PD.out_slotDart _ _ _).symm)
    have hpos : P'.isPositiveAt (toOrientation Y) (e (sl.symm d).1) =
      P.isPositiveAt (toOrientation X) (sl.symm d).1 := M.isPositive_eq (sl.symm d).1
    exact congrArg (fun b : Bool => ![false, b, true, !b] (sl.symm d).2) hpos
  have hedge : ∀ d, P'.edge (μ d) = μ (P.edge d) := fun d => by
    have h := M.edge_eq (sl.symm d)
    change Prod.map e id (sl.symm (P.edge (sl (sl.symm d)))) =
      sl'.symm (P'.edge (sl' (Prod.map e id (sl.symm d)))) at h
    rw [Equiv.apply_symm_apply] at h
    exact (sl'.apply_symm_apply _).symm.trans (congrArg sl' h.symm)
  have hsurj : Surjective μ := fun d' =>
    ⟨sl ((e.symm (sl'.symm d').1), (sl'.symm d').2), by
      show sl' (Prod.map e id (sl.symm (sl _))) = d'
      rw [Equiv.symm_apply_apply]
      simp only [Prod.map_apply, Equiv.apply_symm_apply, id_eq]
      exact sl'.apply_symm_apply d'⟩
  have hisOver : ∀ d, P'.isOver (μ d) = P.isOver d := fun d => by
    conv_rhs => rw [← sl.apply_symm_apply d]
    show P'.isOver (P'.slotDart _ _) = P.isOver (P.slotDart _ _)
    refine (Diagram.PD.isOver_slotDart _ _ _).trans
      (Eq.trans ?_ (Diagram.PD.isOver_slotDart _ _ _).symm)
    rfl
  have hpair : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      Y.arcs.pair (relabel e r x) = relabel e r (X.arcs.pair x) := fun x => by
    have h := hedge (dartOf x)
    rw [← hμ x] at h
    change dartOf (Y.arcs.pair (Sum.inr ⟨(dartOf (relabel e r x)).1, (dartOf (relabel e r x)).2⟩)) =
      μ (dartOf (X.arcs.pair (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩))) at h
    rw [inr_dartOf, inr_dartOf, ← hμ (X.arcs.pair x)] at h
    rw [← inr_dartOf (Y.arcs.pair (relabel e r x)), ← inr_dartOf (relabel e r (X.arcs.pair x)), h]
  have hover : ∀ c : Fin X.numCrossings,
      Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)) := fun c => by
    have h : P'.isOver (e c, (0 : ZMod 4) + r' c) = P.isOver (c, 0) :=
      (congrArg P'.isOver (hμ' c 0)).symm.trans (hisOver (c, 0))
    change Diagram.PD.overOfOdd Y.oddOver (e c, (0 : ZMod 4) + r' c) =
      Diagram.PD.overOfOdd X.oddOver (c, (0 : ZMod 4)) at h
    have key : ∀ (a b : Bool) (u : ZMod 4),
        (decide ((0 : ZMod 4) + u = 1 ∨ (0 : ZMod 4) + u = 3) == b) =
          (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == a) →
        b = (a != decide (u = 1 ∨ u = 3)) := by decide
    exact (key _ _ (r' c) h).trans (congrArg _ (decide_eq_decide.2 Iff.rfl))
  have hstart : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      Y.start (relabel e r x) = X.start x := fun x => by
    have h := hout (dartOf x)
    rw [← hμ x] at h
    change Y.start (Sum.inr ⟨(dartOf (relabel e r x)).1, (dartOf (relabel e r x)).2⟩) =
      X.start (Sum.inr ⟨(dartOf x).1, (dartOf x).2⟩) at h
    rwa [inr_dartOf, inr_dartOf] at h
  -- the two drawings
  let A := F.complexDrawing
  let B := G.complexDrawing
  have hdiag : ∀ i t, G.diagram (eC i) (φ i t) = F.diagram i t := fun i t => by
    rw [G.isProjectionOf.1, F.isProjectionOf.1, hlink]
  have H : A.IsCarriedBy B (Homeomorph.refl ℂ) eC φ (fun i => deriv (φ i)) μ := by
    refine ⟨fun p => ⟨ContinuousLinearMap.id ℝ ℂ, hasFDerivAt_id p, fun v w h => h⟩,
      fun i t => ?_, fun i t => ⟨((hφ i).1.differentiable (by simp) t).hasDerivAt, (hφ i).2.2 t⟩,
      fun i => (hφ i).surjective, fun d => ?_, hout, hedge, hsurj⟩
    · simp only [A, B, Knot.Frame.complexDrawing_curve, Homeomorph.refl_apply, id_eq, hdiag]
    · obtain ⟨x, rfl⟩ := sl.surjective d
      have hA : A.comp = F.comp ∧ A.par = F.par := ⟨F.complexDrawing_comp, F.complexDrawing_par⟩
      have hB : B.comp = G.comp ∧ B.par = G.par := ⟨G.complexDrawing_comp, G.complexDrawing_par⟩
      show Diagram.SameParam (B.comp (sl' (Prod.map e id (sl.symm (sl x))))) (eC (A.comp (sl x)))
        (B.par (sl' (Prod.map e id (sl.symm (sl x))))) (φ (A.comp (sl x)) (A.par (sl x)))
      rw [hA.1, hA.2, hB.1, hB.2, Equiv.symm_apply_apply]
      exact Knot.Frame.sameParam_slot_of_link_eq heC hφ hlink (hc x.1) x.2
  -- the free circles
  have hfree : ∀ l, (G.loop (π (Sum.inl l))).1 = eC (F.loop l).1 := fun l => by
    obtain ⟨t, ht⟩ : F.link (F.loop l).1 0 ∈
        range (G.link.toPeriodOne.curve (G.loop (π (Sum.inl l))).1) := by
      refine (hl l).symm.subset ⟨0, ?_⟩
      exact congrArg (F.link (F.loop l).1) (mul_zero _)
    exact (G.link.injective (ht.trans (hlink (F.loop l).1 0).symm)).1
  set j' := π (Sum.inr 0)
  have hnew : (G.loop j').1 = j₀ := by
    refine (hall _).resolve_right fun ⟨i, hi⟩ => ?_
    have hi' : ∀ θ, F.diagram i θ ∉ F.diagram.crossings := by
      rintro θ ⟨i₁, i₂, u, v, hu, hv, hne⟩
      obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = φ i θ := ⟨_, rfl⟩
      refine (G.loop j').2 θ' ⟨eC i₁, eC i₂, φ i₁ u, φ i₂ v, ?_, ?_, fun h =>
        hne ((Diagram.sameParam_reparam_iff hφ).1 ⟨heC h.1, h.2⟩)⟩ <;>
        rw [← hi, hθ', hdiag, hdiag] <;> assumption
    obtain ⟨l, hl'⟩ := F.loop.surjective ⟨i, hi'⟩
    have heq : j' = π (Sum.inl l) := G.loop.injective (Subtype.ext
      ((hi.symm.trans (congrArg eC (congrArg Subtype.val hl').symm)).trans (hfree l).symm))
    exact Sum.inr_ne_inl (π.injective heq)
  -- the disc
  set c' := Diagram.planeToComplex c with hc'
  have hnorm : ∀ v, ‖Diagram.planeToComplex v - c'‖ = ‖v - c‖ := fun v => by
    rw [hc', ← map_sub, Diagram.norm_planeToComplex]
  have hBc : range (B.curve j₀) = Metric.sphere c' R := by
    ext z
    have hz : Diagram.planeToComplex !₂[z.re, z.im] = z := by
      apply Complex.ext <;> simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im]
    rw [mem_sphere_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      rw [G.complexDrawing_curve, hnorm, ← mem_sphere_iff_norm]
      exact hj₀.subset (mem_range_self t)
    · intro h
      rw [← hz, hnorm, ← mem_sphere_iff_norm] at h
      obtain ⟨t, ht⟩ := hj₀.symm.subset h
      exact ⟨t, (G.complexDrawing_curve _ t).trans (by rw [ht, hz])⟩
  obtain ⟨r₀, b, hrel⟩ := exists_hole_of_isCarriedBy hpair hover hstart hμ H hfree hnew hall hR hRr
    (c' := c') (fun i t => by rw [F.complexDrawing_curve, hnorm]; exact hfar i t) hBc
  refine ⟨e, r, π, r₀, b, hrel, fun d d' => ?_, fun l l' => ?_, hsld, hsdl⟩
  · obtain ⟨x, rfl⟩ := sl.surjective d
    obtain ⟨y, rfl⟩ := sl'.surjective d'
    rw [hμ]
    refine (hsd x y).trans ?_
    show (y.1 = e x.1 ∧ y.2 = x.2) ↔ sl' y = sl' (Prod.map e id (sl.symm (sl x)))
    rw [sl.symm_apply_apply, sl'.injective.eq_iff, Prod.ext_iff]
    rfl
  · exact (hsl l l').trans eq_comm

end BarNatan.OrientedTangleDiagram

end
