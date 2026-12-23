/-
The plane picture of a third Reidemeister move between frames.
-/
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Lemmas.BarNatan.FrameDrawing
import Canon.Lemmas.Diagram.MarkingWindow
import Canon.Lemmas.Diagram.Raw.Drawing.TriangleChange
import Canon.Lemmas.Diagram.TriangleDarts
import Canon.Lemmas.Jordan.Eilenberg

/-!
# The picture of a third move

A Reidemeister step that keeps the number of crossings moves a strand across a crossing inside a
closed round disc.  The two diagrams, read in the complex plane, are then related by
`Diagram.RawPD.ComplexDrawing.TriangleChange`, the curves being matched as the trace matches the
components.  The step relates every dart only to the dart at the crossing of the same branches in
the same direction.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_triangleChange_of_isReidemeisterStep`.
-/

open Set Function Diagram
open scoped Manifold ContDiff Real

noncomputable section

namespace BarNatan.OrientedTangleDiagram

/-- The complex picture of a round disc. -/
private theorem planeToComplex_mem_closedBall {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    planeToComplex x ∈ Metric.closedBall (planeToComplex c) r ↔ x ∈ Metric.closedBall c r := by
  simp [dist_eq_norm, ← map_sub, norm_planeToComplex]

/-- Two opposite darts are two turns apart. -/
private theorem opp_eq_rot_rot (P : PD) (d : P.Dart) : P.opp d = P.rot (P.rot d) :=
  Prod.ext rfl (show d.2 + 2 = d.2 + 1 + 1 by ring)

/-- Four darts at a crossing. -/
private theorem eq_cases_of_fst_eq (P : PD) {d e : P.Dart} (h : d.1 = e.1) :
    d = e ∨ d = P.rot e ∨ d = P.opp e ∨ d = P.opp (P.rot e) := by
  have key : ∀ p q : ZMod 4, p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 1 + 2 := by decide
  rcases key d.2 e.2 with h2 | h2 | h2 | h2
  exacts [.inl (Prod.ext h h2), .inr (.inl (Prod.ext h h2)), .inr (.inr (.inl (Prod.ext h h2))),
    .inr (.inr (.inr (Prod.ext h h2)))]

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}

private theorem opp_opp (d : X.toCode.1.Dart) : X.toCode.1.opp (X.toCode.1.opp d) = d :=
  Prod.ext rfl ((add_assoc d.2 2 2).trans
    (by rw [show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]))

section Frame

variable {d e : X.toCode.1.toRaw.Dart} {l : Fin F.n} {w θ : ℝ}
  (hd : SameParam (F.comp d) l (F.par d) w)
include hd

/-- Along an arc from a dart the curve is that of the branch at its parameter. -/
private theorem sameParam_shift (θ : ℝ) :
    SameParam (F.complexDrawing.comp d) l
      (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) (w + X.toCode.2.toRaw.sgn d * θ) := by
  rw [F.complexDrawing_comp, F.complexDrawing_par]
  exact SameParam.add_right hd _

private theorem arcPoint_mem_iff {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    F.complexDrawing.arcPoint d θ ∈ Metric.closedBall (planeToComplex c) r ↔
      F.diagram l (w + X.toCode.2.toRaw.sgn d * θ) ∈ Metric.closedBall c r := by
  rw [RawPD.ComplexDrawing.arcPoint,
    F.complexDrawing.curve_eq_of_sameParam (sameParam_shift hd θ), F.complexDrawing_curve,
    planeToComplex_mem_closedBall]

/-- Inside an arc there is no crossing. -/
private theorem notMem_crossings_of_mem (hθ : θ ∈ Ioo 0 (F.complexDrawing.len d)) :
    F.diagram l (w + X.toCode.2.toRaw.sgn d * θ) ∉ F.diagram.crossings := fun hm =>
  F.mem_crossings_iff.1 hm
    ((F.complexDrawing.isSimple_arc d hθ).of_sameParam (sameParam_shift hd θ).symm)

/-- An arc is longer than a stretch without crossings. -/
private theorem lt_len
    (h : ∀ t ∈ Ioc 0 θ, F.diagram l (w + X.toCode.2.toRaw.sgn d * t) ∉ F.diagram.crossings) :
    θ < F.complexDrawing.len d := by
  by_contra hle
  have h1 := F.complexDrawing.sameParam_arc d (F.complexDrawing.len d)
  rw [sub_self, mul_zero, add_zero] at h1
  refine h _ ⟨F.complexDrawing.len_pos d, not_lt.1 hle⟩ (F.mem_crossings_iff.2 fun hs => ?_)
  exact F.complexDrawing.not_isSimple_par _ ((hs.of_sameParam
    (sameParam_shift hd _)).of_sameParam h1.symm)

/-- An arc ends at the first dart on its way. -/
private theorem len_le (he : SameParam (F.comp e) l (F.par e)
      (w + X.toCode.2.toRaw.sgn d * θ)) (hθ : 0 < θ) :
    F.complexDrawing.len d ≤ θ := by
  by_contra hlt
  refine notMem_crossings_of_mem hd ⟨hθ, not_le.1 hlt⟩ ?_
  rw [← F.diagram.apply_eq_of_sameParam he]
  exact F.isMarking.mem_crossings e

end Frame

/-- An arc that starts off a closed set has an inner point off the set. -/
private theorem exists_arcPoint_notMem_of_point {d : X.toCode.1.toRaw.Dart} {K : Set ℂ}
    (hK : IsClosed K) (h : F.complexDrawing.point d ∉ K) :
    ∃ θ ∈ Ioo 0 (F.complexDrawing.len d), F.complexDrawing.arcPoint d θ ∉ K := by
  set A := F.complexDrawing
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage (A.continuous_arcPoint d)) 0
    (show A.arcPoint d 0 ∈ Kᶜ by rw [A.arcPoint_zero]; exact h)
  have hl := A.len_pos d
  refine ⟨min (ε / 2) (A.len d / 2), ⟨lt_min (half_pos hε) (half_pos hl),
    (min_le_right _ _).trans_lt (half_lt_self hl)⟩, hb ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (lt_min (half_pos hε) (half_pos hl))]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- The renumbered last diagram chooses the same overcrossings. -/
private theorem isOver_iff_of_projection {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) F.n} {e : Fin F.n ≃ Fin G.n}
    (hΦ : ∀ i θ, Φ 1 i θ = G.link (e i) θ) {D : PlaneDiagram F.n} (hD : D.IsProjectionOf (Φ 1))
    (i : Fin F.n) (t : ℝ) : D.IsOver i t ↔ G.diagram.IsOver (e i) t := by
  have hDG : ∀ i t, D i t = G.diagram (e i) t := fun i t => by
    rw [hD.1, G.isProjectionOf.1, hΦ]
  have key : ∀ j s, D i t = D j s → ¬ SameParam i j t s →
      (D.IsOver i t ↔ G.diagram.IsOver (e i) t) := fun j s he hne => by
    rw [hD.2 i j t s he hne, G.isProjectionOf.2 (e i) (e j) t s (by rw [← hDG, ← hDG]; exact he)
      (fun h => hne ⟨e.injective h.1, h.2⟩), hΦ, hΦ]
  constructor
  · intro ho
    obtain ⟨j, s, he, hne⟩ := D.isOver_crossing' i t ho
    exact (key j s he hne).1 ho
  · intro ho
    obtain ⟨j', s, he, hne⟩ := G.diagram.isOver_crossing' (e i) t ho
    exact (key (e.symm j') s (by rw [hDG, hDG, e.apply_symm_apply]; exact he)
      (fun h => hne ⟨by rw [h.1, e.apply_symm_apply], h.2⟩)).2 ho

variable {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X.toCode Y.toCode}

/-- **The plane picture of a third move**: a step that keeps the number of crossings and relates
every dart moves a strand across a crossing in a round disc, and relates a dart exactly to the
dart at the crossing of the same branches in the same direction. -/
theorem exists_triangleChange_of_isReidemeisterStep (hs : Knot.IsReidemeisterStep F G E s)
    (hn : X.numCrossings = Y.numCrossings) (hall : ∀ d, ∃ d', s.dart d d') :
    ∃ W : F.complexDrawing.TriangleChange G.complexDrawing,
      (∃ i, X.toCode.1.isOver (W.corner i) ≠ X.toCode.1.isOver (W.corner 0)) ∧
      (∀ d, Y.toCode.1.isOver (W.move d) = X.toCode.1.isOver d) ∧
      (∀ d d', s.dart d d' ↔ d' = W.move d) ∧
      (∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = W.component (F.loop j)) ∧
      (∀ j d', s.loopDart j d' ↔ G.comp d' = W.component (F.loop j)) ∧
      ∀ d j', s.dartLoop d j' ↔ (G.loop j' : Fin G.n) = W.component (F.comp d) := by
  classical
  set P := X.toCode.1
  set o := X.toCode.2
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, -, -, -, hfix, hmove, hdart, hloop, hloopDart, hdartLoop⟩ :=
    hs
  have hDG : ∀ l t, D l t = G.diagram (e l) t := fun l t => by
    rw [hD.1, G.isProjectionOf.1, htr.2.2.1]
  have hm := F.isMarking
  have hm' := G.isMarking.pullback e hDG (isOver_iff_of_projection htr.2.2.1 hD)
  have hX : X.numCrossings = F.diagram.crossingNumber := hm.numCrossings_eq
  have hY : Y.numCrossings = D.crossingNumber := hm'.numCrossings_eq
  obtain ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ :
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z' := by
    rcases hmove with ⟨i, a, b, u, v, hk | hk⟩ | ⟨i, j, a, b, a', b', p, q, hb | hb⟩ | hk
    · have := hk.crossingNumber_eq; omega
    · have := hk.crossingNumber_eq; omega
    · have := hb.crossingNumber_eq; omega
    · have := hb.crossingNumber_eq; omega
    · exact hk
  obtain ⟨μ, hrot, hout, hov, hcomp, hoff, gX1, gX2, gY1, gY2, gZ1, gZ2⟩ :=
    hm.exists_slid_darts h hm'
  obtain ⟨U₁, U₂, W, ⟨hU₁, hU₁o, hV₁⟩, ⟨hU₂, hU₂o, hV₂⟩, ⟨hW, hWo, hV₃⟩, hturn⟩ :=
    h.exists_corners hm
  -- the sides, from either end
  let Side (d : P.Dart) : Prop := ∃ l α β p q p' q',
    PlaneDiagram.IsSlidArc F.diagram D c r l α β p q p' q' ∧
      SameParam (F.comp d) l (F.par d) p ∧ o.out d = decide (p < q) ∧
      SameParam (F.comp (P.edge d)) l (F.par (P.edge d)) q ∧
      SameParam (e.symm (G.comp (μ d))) l (G.par (μ d)) p' ∧
      SameParam (e.symm (G.comp (μ (P.edge d)))) l (G.par (μ (P.edge d))) q'
  have hSide₁ : Side U₁ := ⟨i, a, b, x.1, y.1, x'.1, y'.1, h.isSlidArc_top, hU₁, hU₁o, hV₁,
    gX1 _ hU₁, gY1 _ hV₁⟩
  have hSide₂ : Side U₂ := ⟨k, a'', b'', y.2, z.2, y'.2, z'.2, h.isSlidArc_bottom, hU₂, hU₂o, hV₂,
    gY2 _ hU₂, gZ2 _ hV₂⟩
  have hSide₃ : Side W := ⟨j, a', b', x.2, z.1, x'.2, z'.1, h.isSlidArc_middle, hW, hWo, hV₃,
    gX2 _ hW, gZ1 _ hV₃⟩
  have side_edge : ∀ {d}, Side d → Side (P.edge d) := by
    rintro d ⟨l, α, β, p, q, p', q', hA, h1, h2, h3, h4, h5⟩
    refine ⟨l, α, β, q, p, q', p', hA.symm, h3, ?_, by rwa [P.edge_edge], h5, by
      rwa [P.edge_edge]⟩
    rw [o.out_edge, h2]
    rcases lt_or_gt_of_ne hA.ne with hlt | hlt <;> simp [hlt, hlt.not_gt]
  -- the crossings of the corners
  have hx := h.2.1.mem_top_middle.2.2
  have hy := h.2.1.mem_top_bottom.2.2
  have hz := h.2.1.mem_middle_bottom.2.2
  have qX : F.dartPoint U₁ = F.diagram i x.1 := F.diagram.apply_eq_of_sameParam hU₁
  have qY : F.dartPoint U₂ = F.diagram i y.1 :=
    (F.diagram.apply_eq_of_sameParam hU₂).trans hy.symm
  have qZ : F.dartPoint (P.edge W) = F.diagram j z.1 := F.diagram.apply_eq_of_sameParam hV₃
  have hfst : ∀ d : P.Dart, F.dartPoint d ∈ Metric.closedBall c r →
      d.1 = U₁.1 ∨ d.1 = U₂.1 ∨ d.1 = (P.edge W).1 := fun d hd => by
    rcases h.2.1.eq_of_mem_crossings (hm.mem_crossings d) hd with q | q | q
    exacts [.inl (hm.fst_eq_of_apply_eq (q.trans qX.symm)),
      .inr (.inl (hm.fst_eq_of_apply_eq (q.trans qY.symm))),
      .inr (.inr (hm.fst_eq_of_apply_eq (q.trans qZ.symm)))]
  have ne12 : U₁.1 ≠ U₂.1 := fun e' => h.apply_top_ne
    (qX.symm.trans ((hm.apply_eq_of_fst_eq e').trans qY))
  have ne13 : U₁.1 ≠ (P.edge W).1 := fun e' => h.apply_middle_ne
    (qX.symm.trans ((hm.apply_eq_of_fst_eq e').trans qZ))
  have ne23 : U₂.1 ≠ (P.edge W).1 := fun e' => h.apply_bottom_ne
    (qY.symm.trans ((hm.apply_eq_of_fst_eq e').trans qZ))
  -- layers
  have hT := h.2.1.2.2.2.2.2.2.2
  have ovT : ∀ (d : P.Dart) {l : Fin F.n} {u : ℝ}, SameParam (F.comp d) l (F.par d) u →
      F.diagram.IsOver l u → P.isOver d = true := fun d l u hs ho =>
    (hm.isOver_iff d).2 ((F.diagram.over_iff_of_sameParam hs).2 ho)
  have ovF : ∀ (d : P.Dart) {l : Fin F.n} {u : ℝ}, SameParam (F.comp d) l (F.par d) u →
      ¬ F.diagram.IsOver l u → ¬ P.isOver d = true := fun d l u hs ho hd =>
    ho ((F.diagram.over_iff_of_sameParam hs).1 ((hm.isOver_iff d).1 hd))
  obtain ⟨corner, hedge, hSide, hinj, hcov, hnc⟩ : ∃ corner : Fin 3 → P.Dart,
      (∀ m, P.edge (P.rot (corner m)) = corner (m + 1)) ∧
      (∀ m, Side (P.rot (corner m))) ∧ Injective (fun m => (corner m).1) ∧
      (∀ d : P.Dart, (d.1 = U₁.1 ∨ d.1 = U₂.1 ∨ d.1 = (P.edge W).1) →
        ∃ m, d.1 = (corner m).1) ∧
      ∃ m, P.isOver (corner m) ≠ P.isOver (corner 0) := by
    rcases hturn with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · refine ⟨![U₁, P.edge W, U₂], fun m => ?_, fun m => ?_, ?_, fun d hd => ?_, 2, ?_⟩
      · fin_cases m
        · show P.edge (P.rot U₁) = P.edge W
          rw [← e1]
        · show P.edge (P.rot (P.edge W)) = U₂
          rw [← e3, P.edge_edge]
        · show P.edge (P.rot U₂) = U₁
          rw [← e2, P.edge_edge]
      · fin_cases m
        · show Side (P.rot U₁)
          rw [← e1]; exact hSide₃
        · show Side (P.rot (P.edge W))
          rw [← e3]; exact side_edge hSide₂
        · show Side (P.rot U₂)
          rw [← e2]; exact side_edge hSide₁
      · intro m m' hmm
        fin_cases m <;> fin_cases m' <;>
          simp [ne12, ne13, ne23, ne12.symm, ne13.symm, ne23.symm] at hmm ⊢
      · rcases hd with e' | e' | e'
        exacts [⟨0, e'⟩, ⟨2, e'⟩, ⟨1, e'⟩]
      · show P.isOver U₂ ≠ P.isOver U₁
        rw [ovT U₁ hU₁ hT.1]
        exact ovF U₂ hU₂ ((F.diagram.isOver_xor hy h.not_sameParam_top_bottom).1 hT.2.1)
    · have f1 : W.1 = U₁.1 := by rw [e1]; rfl
      have f2 : (P.edge U₁).1 = U₂.1 := by rw [e2]; rfl
      have f3 : (P.edge U₂).1 = (P.edge W).1 := by rw [e3]; rfl
      refine ⟨![W, P.edge U₁, P.edge U₂], fun m => ?_, fun m => ?_, ?_, fun d hd => ?_, 1, ?_⟩
      · fin_cases m
        · show P.edge (P.rot W) = P.edge U₁
          rw [← e1]
        · show P.edge (P.rot (P.edge U₁)) = P.edge U₂
          rw [← e2]
        · show P.edge (P.rot (P.edge U₂)) = W
          rw [← e3, P.edge_edge]
      · fin_cases m
        · show Side (P.rot W)
          rw [← e1]; exact hSide₁
        · show Side (P.rot (P.edge U₁))
          rw [← e2]; exact hSide₂
        · show Side (P.rot (P.edge U₂))
          rw [← e3]; exact side_edge hSide₃
      · intro m m' hmm
        fin_cases m <;> fin_cases m' <;>
          simp [f1, f2, f3, ne12, ne13, ne23, ne12.symm, ne13.symm, ne23.symm] at hmm ⊢
      · rcases hd with e' | e' | e'
        exacts [⟨0, e'.trans f1.symm⟩, ⟨1, e'.trans f2.symm⟩, ⟨2, e'.trans f3.symm⟩]
      · show P.isOver (P.edge U₁) ≠ P.isOver W
        rw [ovT _ hV₁ hT.2.1]
        exact fun e' => ovF W hW
          ((F.diagram.isOver_xor hx h.not_sameParam_top_middle).1 hT.1) e'.symm
  have side_of_onSide : ∀ {d : P.Dart}, RawPD.OnSide (P := P.toRaw) corner d → Side d := by
    rintro d ⟨m, rfl | rfl⟩
    · have := side_edge (hSide (m - 1))
      rwa [hedge, sub_add_cancel] at this
    · exact hSide m
  -- a dart at a corner that is on no side is opposite to one that is
  have side_opp : ∀ {d : P.Dart}, ¬ RawPD.OnSide (P := P.toRaw) corner d →
      (∃ m, d.1 = (corner m).1) → Side (P.opp d) := by
    rintro d hd ⟨m, hdm⟩
    rcases eq_cases_of_fst_eq P hdm with rfl | rfl | rfl | rfl
    · exact absurd ⟨m, .inl rfl⟩ hd
    · exact absurd ⟨m, .inr rfl⟩ hd
    · rw [opp_opp]; exact side_of_onSide ⟨m, .inl rfl⟩
    · rw [opp_opp]; exact side_of_onSide ⟨m, .inr rfl⟩
  -- the way out at a corner
  have hsgn : ∀ {d : P.Dart} {p q : ℝ}, o.out (P.opp d) = decide (p < q) → p ≠ q →
      q < p ∧ o.toRaw.sgn d = 1 ∨ p < q ∧ o.toRaw.sgn d = -1 := fun {d p q} hd hne => by
    rw [o.out_opp] at hd
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine .inr ⟨hlt, o.toRaw.sgn_of_not_out ?_⟩
      show ¬ o.out d = true
      simpa [hlt] using hd
    · refine .inl ⟨hlt, o.toRaw.sgn_of_out ?_⟩
      show o.out d = true
      simpa [hlt.not_gt] using hd
  have hpar : ∀ {d : P.Dart} {l : Fin F.n} {p : ℝ},
      SameParam (F.comp (P.opp d)) l (F.par (P.opp d)) p → SameParam (F.comp d) l (F.par d) p :=
    fun hp => by rwa [hm.comp_opp, hm.par_opp] at hp
  have hμopp : ∀ d, μ (P.opp d) = Y.toCode.1.opp (μ d) := fun d => by
    rw [opp_eq_rot_rot, hrot, hrot, opp_eq_rot_rot]
  have agreeD : ∀ {l : Fin F.n} {u : ℝ},
      F.diagram l u ∉ Metric.closedBall c r ∨ D l u ∉ Metric.closedBall c r →
        D l u = F.diagram l u := fun {l u} hl =>
    (h.changedInDisc.1 l u fun hO => hl.elim
      (fun e' => e' (Metric.ball_subset_closedBall ((h.2.1.1.2 l u).2 hO)))
      fun e' => e' (Metric.ball_subset_closedBall ((h.2.2.1.1.2 l u).2 hO))).1
  have hpoint : ∀ d, F.complexDrawing.point d ∈ Metric.closedBall (planeToComplex c) r ↔
      F.dartPoint d ∈ Metric.closedBall c r := fun d => by
    rw [show F.complexDrawing.point d = planeToComplex (F.dartPoint d) from
      (F.planeToComplex_dartPoint d).symm, planeToComplex_mem_closedBall]
  have hGcr : D.crossings = G.diagram.crossings := Set.ext fun p => by
    constructor
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      exact ⟨e i, e j, s, t, by rw [← hDG]; exact h1, by rw [← hDG]; exact h2,
        fun hs => hne ⟨e.injective hs.1, hs.2⟩⟩
    · rintro ⟨i, j, s, t, h1, h2, hne⟩
      exact ⟨e.symm i, e.symm j, s, t, by rw [hDG, e.apply_symm_apply]; exact h1,
        by rw [hDG, e.apply_symm_apply]; exact h2, fun hs => hne ⟨e.symm.injective hs.1, hs.2⟩⟩
  refine ⟨
    { K := Metric.closedBall (planeToComplex c) r
      isCompact := isCompact_closedBall _ _
      isPreconnected_compl := Jordan.isPreconnected_compl_closedBall _ _
      component := e
      agree := fun l t hl => by
        simp only [Knot.Frame.complexDrawing_curve, planeToComplex_mem_closedBall, ← hDG] at hl ⊢
        exact congrArg _ (agreeD hl)
      notMem_of_forall_ne := fun l hl u => ?_
      isPreconnected_inter := ?_
      corner := corner
      crossing_injective := hinj
      side := hedge
      edgeSet_side := fun m => ?_
      move := μ
      move_rot := hrot
      out_move := hout
      comp_move := fun d => ?_
      edge_move := fun m => ?_
      exists_arcPoint_notMem := fun d hd => ?_
      sameParam_slid := fun d hd θ hθ hout' => ?_ },
    hnc, hov, fun d d' => ?_, hloop, hloopDart, hdartLoop⟩
  · rw [F.complexDrawing_curve, planeToComplex_mem_closedBall]
    intro hu
    have hl' : ∀ {d : P.Dart} {m : Fin F.n} {w : ℝ}, SameParam (F.comp d) m (F.par d) w → l ≠ m :=
      fun {d m w} hd e' => hl d (by rw [F.complexDrawing_comp]; exact hd.1.trans e'.symm)
    rcases (h.2.1.1.1 l u).1 hu with e' | e' | e'
    exacts [hl' hU₁ e'.1, hl' hW e'.1, hl' hU₂ e'.1]
  · have e' : F.complexDrawing.support ∩ Metric.closedBall (planeToComplex c) r =
        F.complexDrawing.curve i '' Icc a b ∪ F.complexDrawing.curve j '' Icc a' b' ∪
          F.complexDrawing.curve k '' Icc a'' b'' := by
      ext p
      constructor
      · rintro ⟨⟨l, u, rfl⟩, hp⟩
        rw [F.complexDrawing_curve, planeToComplex_mem_closedBall] at hp
        rcases (h.2.1.1.1 l u).1 hp with e' | e' | e' <;>
          obtain ⟨v, hv, hs⟩ := e'.exists_sameParam
        exacts [.inl (.inl ⟨v, hv, (F.complexDrawing.curve_eq_of_sameParam hs).symm⟩),
          .inl (.inr ⟨v, hv, (F.complexDrawing.curve_eq_of_sameParam hs).symm⟩),
          .inr ⟨v, hv, (F.complexDrawing.curve_eq_of_sameParam hs).symm⟩]
      · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) <;>
          refine ⟨F.complexDrawing.curve_mem_support _ _, ?_⟩ <;>
          rw [F.complexDrawing_curve, planeToComplex_mem_closedBall]
        exacts [h.isSlidArc_top.mem_closedBall v hv, h.isSlidArc_middle.mem_closedBall v hv,
          h.isSlidArc_bottom.mem_closedBall v hv]
    rw [e']
    have hxm := h.2.1.mem_top_middle
    have hym := h.2.1.mem_top_bottom
    refine IsPreconnected.union _ (Or.inl (mem_image_of_mem _ hym.1)) ⟨y.2, hym.2.1, ?_⟩
      (IsPreconnected.union _ (mem_image_of_mem _ hxm.1) ⟨x.2, hxm.2.1, ?_⟩
        (isPreconnected_Icc.image _ (F.complexDrawing.continuous_curve i).continuousOn)
        (isPreconnected_Icc.image _ (F.complexDrawing.continuous_curve j).continuousOn))
      (isPreconnected_Icc.image _ (F.complexDrawing.continuous_curve k).continuousOn) <;>
    rw [F.complexDrawing_curve, F.complexDrawing_curve]
    exacts [congrArg _ hy.symm, congrArg _ hx.symm]
  · obtain ⟨l, α, β, p, q, p', q', hA', hp, hpo, hq, -⟩ := hSide m
    rintro _ ⟨θ, hθ, rfl⟩
    refine (arcPoint_mem_iff hp).2 ?_
    obtain ⟨⟨hpI, hqI⟩, -⟩ := hA'.mem
    rcases lt_or_gt_of_ne hA'.ne with hlt | hlt
    · have hs : o.toRaw.sgn (P.rot (corner m)) = 1 :=
        o.toRaw.sgn_of_out (hpo.trans (decide_eq_true hlt))
      have hle := len_le hp (θ := q - p) (by rw [hs, one_mul, add_sub_cancel]; exact hq)
        (sub_pos.2 hlt)
      rw [hs, one_mul]
      have hθ' : θ ≤ q - p := hθ.2.trans hle
      exact hA'.mem_closedBall _ ⟨by linarith [hpI.1, hθ.1], by linarith [hqI.2]⟩
    · have hs : o.toRaw.sgn (P.rot (corner m)) = -1 :=
        o.toRaw.sgn_of_not_out (show ¬ o.out _ = true by rw [hpo]; simpa using hlt.le)
      have hle := len_le hp (θ := p - q)
        (by rw [hs, neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel]; exact hq) (sub_pos.2 hlt)
      rw [hs, neg_one_mul, ← sub_eq_add_neg]
      have hθ' : θ ≤ p - q := hθ.2.trans hle
      exact hA'.mem_closedBall _ ⟨by linarith [hqI.1], by linarith [hpI.2, hθ.1]⟩
  · rw [G.complexDrawing_comp, F.complexDrawing_comp, ← hcomp d, e.apply_symm_apply]
    rfl
  · obtain ⟨l, α, β, p, q, p', q', hA', hp, hpo, hq, hp', hq'⟩ := hSide m
    show Y.toCode.1.edge (μ (P.opp (P.rot (corner m)))) = μ (P.opp (corner (m + 1)))
    rw [← hedge m]
    have hopp : ∀ {g : Y.toCode.1.Dart} {u : ℝ},
        SameParam (e.symm (G.comp g)) l (G.par g) u →
        SameParam (e.symm (G.comp (Y.toCode.1.opp g))) l (G.par (Y.toCode.1.opp g)) u :=
      fun hg => by rwa [G.isMarking.comp_opp, G.isMarking.par_opp]
    refine hm'.edge_eq_of_between (p := p') (q := q') (l := l) (hμopp _ ▸ hopp hp')
      (hμopp _ ▸ hopp hq') ?_ ?_ hA'.ne' fun t ht => hA'.notMem_crossings'_between ht
    · rw [hout, o.out_opp, hpo, ← decide_not, decide_eq_decide, hA'.lt_iff]
      exact ⟨fun hn => lt_of_le_of_ne (not_lt.1 hn) hA'.ne', fun hn => lt_asymm hn⟩
    · rw [hout, o.out_opp, o.out_edge, hpo, Bool.not_not, decide_eq_decide, hA'.lt_iff]
  · by_cases hin : F.dartPoint d ∈ Metric.closedBall c r
    · obtain ⟨l, α, β, p, q, p', q', hA', hp, hpo, -⟩ := side_opp hd (hcov d (hfst d hin))
      obtain ⟨θ, hθ, hfree, hoff'⟩ := hA'.exists_exit (hsgn hpo hA'.ne)
      exact ⟨θ, ⟨hθ, lt_len (hpar hp) hfree⟩, fun hm => hoff' ((arcPoint_mem_iff (hpar hp)).1 hm)⟩
    · exact exists_arcPoint_notMem_of_point Metric.isClosed_closedBall
        fun hm => hin ((hpoint d).1 hm)
  · rw [F.complexDrawing_comp, G.complexDrawing_comp, F.complexDrawing_par, G.complexDrawing_par]
    have hsd : SameParam (F.comp d) (F.comp d) (F.par d) (F.par d) := SameParam.refl _ _
    have hu : F.diagram (F.comp d) (F.par d + o.toRaw.sgn d * θ) ∉ Metric.closedBall c r :=
      fun hm => hout' ((arcPoint_mem_iff hsd).2 hm)
    -- a way out without crossings after the move lies on one arc
    have conclude : ∀ {g : Y.toCode.1.Dart} {l : Fin F.n} {w' θ' : ℝ},
        SameParam (e.symm (G.comp g)) l (G.par g) w' → Y.toCode.2.out g = o.out d →
        0 < θ' → (∀ t ∈ Ioc 0 θ', D l (w' + o.toRaw.sgn d * t) ∉ D.crossings) →
        SameParam l (F.comp d) (w' + o.toRaw.sgn d * θ') (F.par d + o.toRaw.sgn d * θ) →
        ∃ θ'' ∈ Ioo 0 (G.complexDrawing.len g), SameParam (G.comp g) (e (F.comp d))
          (G.par g + Y.toCode.2.toRaw.sgn g * θ'') (F.par d + o.toRaw.sgn d * θ) := by
      intro g l w' θ' hg hgo hθ' hfree hend
      have hg' : SameParam (G.comp g) (e l) (G.par g) w' :=
        ⟨by rw [← hg.1, e.apply_symm_apply], hg.2⟩
      have hsg : Y.toCode.2.toRaw.sgn g = o.toRaw.sgn d := by
        show (if Y.toCode.2.out g = true then (1 : ℝ) else -1) = if o.out d = true then 1 else -1
        rw [hgo]
      refine ⟨θ', ⟨hθ', lt_len hg' fun t ht => ?_⟩, ?_⟩
      · rw [hsg, ← hDG, ← hGcr]
        exact hfree t ht
      · rw [hsg]
        exact (SameParam.add_right hg' _).trans ⟨congrArg e hend.1, hend.2⟩
    by_cases hc : ∃ m, d.1 = (corner m).1
    · obtain ⟨l, α, β, p, q, p', q', hA', hp, hpo, -, -, hq'⟩ := side_opp hd hc
      have hσ := hsgn hpo hA'.ne
      have hdp := hpar hp
      rw [show RawPD.slideDart (P := P.toRaw) (P' := Y.toCode.1.toRaw) corner μ d =
        μ (P.edge (P.opp d)) from if_pos hc]
      have hfree : ∀ t ∈ Ioc 0 θ, F.diagram l (p + o.toRaw.sgn d * t) ∉ F.diagram.crossings :=
        fun t ht => notMem_crossings_of_mem hdp ⟨ht.1, ht.2.trans_lt hθ.2⟩
      have hu' : F.diagram l (p + o.toRaw.sgn d * θ) ∉ Metric.closedBall c r :=
        fun hm => hout' ((arcPoint_mem_iff hdp).2 hm)
      obtain ⟨hpos, hfree'⟩ := h.notMem_crossings_of_slid hA' hσ hθ.1 hfree hu'
      refine conclude hq' ?_ hpos hfree' ?_
      · rw [hout, o.out_edge]
        exact (congrArg (!·) (o.out_opp d)).trans (Bool.not_not _)
      · rw [← mul_assoc, o.toRaw.sgn_mul_self, one_mul, add_sub_cancel]
        exact (SameParam.add_right hdp _).symm
    · rw [show RawPD.slideDart (P := P.toRaw) (P' := Y.toCode.1.toRaw) corner μ d = μ d from
        if_neg hc]
      have hd' : F.dartPoint d ∉ Metric.closedBall c r := fun hm => hc (hcov d (hfst d hm))
      refine conclude (hoff d hd') (hout d) hθ.1 (fun t ht hm => ?_) (SameParam.refl _ _)
      have hfree : ∀ u ∈ Ioo 0 θ,
          F.diagram (F.comp d) (F.par d + o.toRaw.sgn d * u) ∉ F.diagram.crossings :=
        fun u hu => notMem_crossings_of_mem hsd ⟨hu.1, hu.2.trans hθ.2⟩
      have hnK : F.diagram (F.comp d) (F.par d + o.toRaw.sgn d * t) ∉ Metric.closedBall c r :=
        fun hin => by
          have := h.mem_closedBall_of_between (o.toRaw.sgn_eq_or d) hfree hu
            ⟨ht.1.le, ht.2⟩ hin (t := 0) ⟨le_rfl, ht.1.le⟩
          rw [mul_zero, add_zero] at this
          exact hd' this
      exact notMem_crossings_of_mem hsd ⟨ht.1, ht.2.trans_lt hθ.2⟩
        ((h.mem_crossings_iff_of_notMem hnK).1 hm)
  · -- the carried dart is the corresponding one
    have carried : ∀ {d : P.Dart} {d' : Y.toCode.1.Dart}, s.dart d d' → d' = μ d := by
      intro d d' hdd
      have hc := (hdart d d').1 hdd
      refine hm'.eq_of_apply_eq_of_out_eq ?_ (hc.2.2.1.trans (hout d).symm)
        ((htr.isOver_eq_of_carriesDart hc).trans (hov d).symm)
      have hgp : D (e.symm (G.comp d')) (G.par d') = G.dartPoint d' := by
        rw [hDG, e.apply_symm_apply]; rfl
      rw [hgp]
      by_cases hd : F.dartPoint d ∈ Metric.closedBall c r
      · obtain ⟨hi, hj, hk₃⟩ := h.not_onArc
        have harcs : ∀ (l : Fin F.n) u, F.diagram l u ∈ Metric.closedBall c r ↔
            ∃ m, PlaneDiagram.OnArc (![i, j, k] m) (![a, a', a''] m) (![b, b', b''] m) l u :=
          fun l u => (h.2.1.1.1 l u).trans (by simp [Fin.exists_fin_succ])
        obtain ⟨m, m', u₀, hu₀, v₀, hv₀, u₁, hu₁, v₁, hv₁, e₀, e₁⟩ :=
          htr.exists_arcs_of_carriesDart hfix Metric.isClosed_closedBall harcs
            (fun m m' hne l u hm hm' => by
              obtain ⟨v, hv, hs⟩ := hm.exists_sameParam
              obtain ⟨ho, N, hN⟩ := hm'
              obtain ⟨hoi, N', hN'⟩ := hs
              have hon : PlaneDiagram.OnArc (![i, j, k] m') (![a, a', a''] m') (![b, b', b''] m')
                  (![i, j, k] m) v := ⟨hoi.symm.trans ho, N + N', by
                push_cast
                rwa [show v + (N + N') * (2 * π) = u + N * (2 * π) by linarith]⟩
              fin_cases m <;> fin_cases m' <;> try exact hne rfl
              exacts [(hi v hv).1 hon, (hi v hv).2 hon, (hj v hv).1 hon, (hj v hv).2 hon,
                (hk₃ v hv).1 hon, (hk₃ v hv).2 hon]) hD hc hd
        obtain ⟨n, hn₀, hn₁⟩ := Knot.IsTrace.exists_corner_of_arcs h hu₀ hv₀ hu₁ hv₁ e₀ e₁
        rw [← hn₁]
        fin_cases n
        · rcases F.diagram.sameParam_or_sameParam hx hn₀.symm h.not_sameParam_top_middle with
            hs | hs
          exacts [(D.apply_eq_of_sameParam (gX1 d hs)).symm,
            h.2.2.1.mem_top_middle.2.2.trans (D.apply_eq_of_sameParam (gX2 d hs)).symm]
        · rcases F.diagram.sameParam_or_sameParam hy hn₀.symm h.not_sameParam_top_bottom with
            hs | hs
          exacts [(D.apply_eq_of_sameParam (gY1 d hs)).symm,
            h.2.2.1.mem_top_bottom.2.2.trans (D.apply_eq_of_sameParam (gY2 d hs)).symm]
        · rcases F.diagram.sameParam_or_sameParam hz hn₀.symm h.not_sameParam_middle_bottom with
            hs | hs
          exacts [(D.apply_eq_of_sameParam (gZ1 d hs)).symm,
            h.2.2.1.mem_middle_bottom.2.2.trans (D.apply_eq_of_sameParam (gZ2 d hs)).symm]
      · rw [htr.dartPoint_eq_of_carriesDart hfix Metric.isClosed_closedBall hc (.inl hd),
          D.apply_eq_of_sameParam (hoff d hd), agreeD (.inl hd)]
        rfl
    refine ⟨carried, ?_⟩
    rintro rfl
    obtain ⟨d'', hd''⟩ := hall d
    have := carried hd''
    subst this
    exact hd''

end BarNatan.OrientedTangleDiagram

end
