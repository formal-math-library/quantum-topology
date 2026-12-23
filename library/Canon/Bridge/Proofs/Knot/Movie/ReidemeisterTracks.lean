import Canon.Bridge.Proofs.Knot.Movie.MoveRelations
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Bridge.Proofs.Knot.Movie.StrandPoints
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Matched

/-!
# Reidemeister steps as dressed moves

The cobordism of a Reidemeister step between two frames is swept out by a Reidemeister move, or
the inverse of one, between drawings matched with those of the frames, and the relations of the
step are those of that dressed move.  Only at the triangle of a third move may the step relate
less: the moving crossings of a family need not have a limit at the time of the move, and then it
carries these darts nowhere.

## Main definitions

* `Canon.LinkHomology.MovieStep.IsTriangleCrossing`,
  `Canon.LinkHomology.DressedStep.UnderliesOffTriangle`.

## Main results

* `Knot.IsTrace.exists_dressedStep`, `Knot.IsReidemeisterStep.exists_dressedStep`;
* `Canon.LinkHomology.DressedStep.UnderliesOffTriangle.underlies`.
-/

noncomputable section

open scoped Manifold
open Set Function

namespace Canon.LinkHomology

variable {D D' : LinkDiagram}

/-- A crossing before the step that is one of the triangle of a third move. -/
def MovieStep.IsTriangleCrossing : MovieStep D D' → Fin D.numCrossings → Prop
  | .move m, c => c ∈ m.triangle
  | .unmove m, c => ∃ a ∈ m.triangle, m.stepRel.crossing a c
  | _, _ => False

namespace DressedStep

/-- The crossing relation of a dressed step is that of its step, read through the relabellings. -/
theorem stepRel_crossing_iff_symm (μ : DressedStep D D') (c : Fin D.numCrossings)
    (d : Fin D'.numCrossings) : μ.stepRel.crossing c d ↔
      μ.step.stepRel.crossing (μ.pre.crossing c) (μ.post.crossing.symm d) := by
  constructor
  · rintro ⟨b, ⟨a, rfl, hb⟩, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · exact fun h => ⟨_, ⟨_, rfl, h⟩, (μ.post.crossing.apply_symm_apply d).symm⟩

/-- The circle relation of a dressed step, read through the relabellings. -/
theorem stepRel_circle_iff_symm (μ : DressedStep D D') (k : Fin D.numFreeCircles)
    (l : Fin D'.numFreeCircles) : μ.stepRel.circle k l ↔
      μ.step.stepRel.circle (μ.pre.circle k) (μ.post.circle.symm l) := by
  constructor
  · rintro ⟨b, ⟨a, rfl, hb⟩, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · exact fun h => ⟨_, ⟨_, rfl, h⟩, (μ.post.circle.apply_symm_apply l).symm⟩

/-- The relation between circles and slots of a dressed step, read through the relabellings. -/
theorem stepRel_circleSlot_iff_symm (μ : DressedStep D D') (k : Fin D.numFreeCircles)
    (y : Fin D'.numCrossings × Fin 4) : μ.stepRel.circleSlot k y ↔
      μ.step.stepRel.circleSlot (μ.pre.circle k) (μ.post.crossing.symm y.1, y.2) := by
  constructor
  · rintro (⟨_, -, hf⟩ | ⟨b, ⟨a, rfl, hb⟩ | ⟨_, hf, -⟩, hy⟩)
    · exact hf.elim
    · rw [show y.1 = μ.post.crossing b from hy, Equiv.symm_apply_apply]
      exact hb
    · exact hf.elim
  · exact fun h => .inr ⟨_, .inl ⟨_, rfl, h⟩, (μ.post.crossing.apply_symm_apply y.1).symm⟩

/-- The relation between slots and circles of a dressed step, read through the relabellings. -/
theorem stepRel_slotCircle_iff_symm (μ : DressedStep D D') (x : Fin D.numCrossings × Fin 4)
    (l : Fin D'.numFreeCircles) : μ.stepRel.slotCircle x l ↔
      μ.step.stepRel.slotCircle (μ.pre.crossing x.1, x.2) (μ.post.circle.symm l) := by
  constructor
  · rintro (⟨b, ⟨_, hf, -⟩ | ⟨a, ha, hb⟩, rfl⟩ | ⟨_, -, hf⟩)
    · exact hf.elim
    · rw [Equiv.symm_apply_apply]
      exact (show a = μ.pre.crossing x.1 from ha) ▸ hb
    · exact hf.elim
  · exact fun h => .inl ⟨_, .inr ⟨_, rfl, h⟩, (μ.post.circle.apply_symm_apply l).symm⟩

variable {P Q : Σ P : Diagram.PD, P.Orientation}

/-- The dressed step has the kind and relations of the step between the codes, except that a dart
of the triangle of a third move may be related to nothing. -/
def UnderliesOffTriangle (μ : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2))
    (s : Knot.MovieStep P Q) : Prop :=
  μ.step.codeKind = s.kind ∧
  (∀ x y, s.dart (P.1.slotDart P.2 x) (Q.1.slotDart Q.2 y) →
    μ.stepRel.crossing x.1 y.1 ∧ y.2 = x.2) ∧
  (∀ x y, μ.stepRel.crossing x.1 y.1 → y.2 = x.2 →
    (¬ μ.step.IsTriangleCrossing (μ.pre.crossing x.1) ∨
      ∃ d', s.dart (P.1.slotDart P.2 x) d') →
    s.dart (P.1.slotDart P.2 x) (Q.1.slotDart Q.2 y)) ∧
  (∀ k l, s.loop k l ↔ μ.stepRel.circle k l) ∧
  (∀ k y, s.loopDart k (Q.1.slotDart Q.2 y) ↔ μ.stepRel.circleSlot k y) ∧
  ∀ x l, s.dartLoop (P.1.slotDart P.2 x) l ↔ μ.stepRel.slotCircle x l

/-- If every dart of the triangle has an image, the dressed step has all relations of the step. -/
theorem UnderliesOffTriangle.underlies
    {μ : DressedStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2)} {s : Knot.MovieStep P Q}
    (h : μ.UnderliesOffTriangle s)
    (htri : ∀ x, μ.step.IsTriangleCrossing (μ.pre.crossing x.1) →
      ∃ d', s.dart (P.1.slotDart P.2 x) d') : μ.Underlies s := by
  obtain ⟨hk, hsub, hsup, hloops⟩ := h
  refine ⟨hk, fun x y => ⟨hsub x y, fun hxy => hsup x y hxy.1 hxy.2 ?_⟩, hloops⟩
  by_cases ht : μ.step.IsTriangleCrossing (μ.pre.crossing x.1)
  exacts [.inr (htri x ht), .inl ht]

end DressedStep

end Canon.LinkHomology

namespace Knot

open Canon (openRoundDisc)
open Canon.LinkHomology (MovieStep DressedStep ReidemeisterMove)
open Canon.LinkDiagram.IsProjectionOf (component)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- The component of a dart is that of its slot in the drawing of the frame. -/
theorem Frame.comp_slotDart_eq_component (F : Frame X) (x : Fin X.1.numCrossings × Fin 4) :
    F.comp (X.1.slotDart X.2 x) = component F.toDrawing.strand x := by
  rw [F.comp_slotDart]
  refine congrArg (fun b => (F.toDrawing.strand (x.1, b)).1) ?_
  obtain ⟨c, t⟩ := x
  fin_cases t <;> rfl

/-- The cobordism of a smooth family of links that makes one Reidemeister move in a closed disc is
swept out by a dressed Reidemeister move whose relations are those of the step.  The move is drawn
over an open disc around the closed one, off which the links have the same points; a triangle that
slides has its corners before and after at the places in `T`. -/
theorem IsTrace.exists_dressedStep (htr : IsTrace F G E Φ e)
    (hk : s.kind = .reidemeister) {D₁ : Diagram.PlaneDiagram F.n}
    (hD₁ : D₁.IsProjectionOf (Φ 1)) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r)))
    (hmove : (∃ i a b u v,
        F.diagram.AddsKink D₁ c r i a b u v ∨ D₁.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D₁ c r i j a b a' b' p q ∨
        D₁.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hs : TracksFamily F G Φ e s) :
    ∃ (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
      (V : μ.source.Drawing F.link.toPeriodOne) (V' : μ.target.Drawing G.link.toPeriodOne)
      (r' : ℝ) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))),
      F.toDrawing.IsMatched V μ.pre.crossing μ.pre.circle ∧
      V'.IsMatched G.toDrawing μ.post.crossing μ.post.circle ∧
      μ.step.IsSweptOut E.toSlab 0 1 V V' ∧ μ.UnderliesOffTriangle s ∧
      Canon.roundDisc (Diagram.coordPairL c) r ⊆ openRoundDisc (Diagram.coordPairL c) r' ∧
      (∀ i t, F.link.toPeriodOne.shadow i t ∉ openRoundDisc (Diagram.coordPairL c) r' ∨
        G.link.toPeriodOne.shadow (e i) t ∉ openRoundDisc (Diagram.coordPairL c) r' →
        G.link.toPeriodOne.curve (e i) t = F.link.toPeriodOne.curve i t) ∧
      (T = ∅ ∨ ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D₁ c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          T = {(Diagram.coordPairL (F.diagram i x.1), Diagram.coordPairL (D₁ i x'.1)),
            (Diagram.coordPairL (F.diagram i y.1), Diagram.coordPairL (D₁ i y'.1)),
            (Diagram.coordPairL (F.diagram j z.1), Diagram.coordPairL (D₁ j z'.1))}) ∧
      ((∃ m, μ.step = .move m ∧ m.IsDrawnOver V V' (openRoundDisc (Diagram.coordPairL c) r') ∧
          m.PairsPlaces V V' T) ∨
        ∃ m, μ.step = .unmove m ∧ m.IsDrawnOver V' V (openRoundDisc (Diagram.coordPairL c) r') ∧
          m.PairsPlaces V' V ∅) := by
  obtain ⟨r', D, D', m, T, hrr, hcor, hTs, hpiece, hdrawn, hkeep, hsame, hcurve, hdart⟩ :=
    htr.exists_sweptOut hD₁ hfix hmove hs
  obtain ⟨-, hloop, hld, hdl⟩ := hs
  set U := openRoundDisc (Diagram.coordPairL c) r' with hU
  have hback : ∀ (j : Fin G.n) t, G.link.toPeriodOne.shadow j t ∉ U →
      F.link.toPeriodOne.curve (e.symm j) t = G.link.toPeriodOne.curve j t := fun j t ht => by
    have h := hcurve (e.symm j) t (.inr (by rwa [Equiv.apply_symm_apply]))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  -- one step between diagrams drawn on the two links, with the facts of its relations
  obtain ⟨S, S', step, V, V', hw, hkind, hover, huniq, hfacts, hinside, hcirc, hcs, hsc⟩ :
      ∃ (S S' : Canon.LinkDiagram) (step : Canon.LinkHomology.MovieStep S S')
        (V : S.Drawing F.link.toPeriodOne) (V' : S'.Drawing G.link.toPeriodOne),
        step.IsSweptOut E.toSlab 0 1 V V' ∧ step.codeKind = MoveKind.reidemeister ∧
        ((∃ m, step = .move m ∧ m.IsDrawnOver V V' U ∧ m.PairsPlaces V V' T) ∨
          ∃ m, step = .unmove m ∧ m.IsDrawnOver V' V U ∧ m.PairsPlaces V' V ∅) ∧
        (∀ c, V.crossingPoint c ∉ U → ∀ d,
          (step.stepRel.crossing c d ↔ V'.crossingPoint d = V.crossingPoint c)) ∧
        (∀ c d, step.stepRel.crossing c d → S'.isPositive d = S.isPositive c ∧
          (¬ step.IsTriangleCrossing c → V.crossingPoint c ∉ U) ∧
          ∀ d', step.stepRel.crossing c d' → d' = d) ∧
        (∀ c d, V.crossingPoint c ∈ U → ∀ z z', s.dart z z' →
          Diagram.coordPairL (F.dartPoint z) = V.crossingPoint c →
          Diagram.coordPairL (G.dartPoint z') = V'.crossingPoint d → step.stepRel.crossing c d) ∧
        (∀ k l, step.stepRel.circle k l ↔ (V'.freeCircle l).1 = e (V.freeCircle k).1) ∧
        (∀ k y, step.stepRel.circleSlot k y ↔ component V'.strand y = e (V.freeCircle k).1) ∧
        ∀ x l, step.stepRel.slotCircle x l ↔ (V'.freeCircle l).1 = e (component V.strand x) := by
    rcases hdrawn with ⟨V, V', hm, hpairs⟩ | ⟨V, V', hm, hpairs⟩
    · refine ⟨D, D', .move m, V, V', ⟨_, r', hpiece, hm⟩, rfl, .inl ⟨m, rfl, hm, hpairs⟩,
        fun c hc d => hm.crossing_iff_of_notMem hc d, fun c d hcd => ⟨(hm.crossing_facts hcd).1,
          fun ht hc => (hm.crossing_facts hcd).2.elim (fun h => h.2.1 (subset_closure hc))
            fun h => ht h.1,
          fun d' hd' => (m.existsUnique_stepRel_crossing c).unique hd' hcd⟩,
        fun c d hc z z' hz hzc hzd => ?_,
        fun k l => (hm.circle_facts e (fun i t ht => hcurve i t (.inl ht)) k).1 l,
        fun k y => (hm.circle_facts e (fun i t ht => hcurve i t (.inl ht)) k).2 y,
        fun x l => iff_of_false (by cases m <;> exact id)
          (hm.component_ne_freeCircle e (fun i t ht => hcurve i t (.inl ht)) x l)⟩
      obtain ⟨d₀, hd₀, -⟩ := m.existsUnique_stepRel_crossing c
      rcases (hm.crossing_facts hd₀).2 with ⟨-, hn, -⟩ | ⟨-, -, hT⟩
      · exact absurd (subset_closure hc) hn
      · have hd : d = d₀ := V'.crossingPoint_injective
          (hzd.symm.trans (hTs (hT _ hpairs) z z' hz hzc))
        exact hd ▸ hd₀
    · have hout : ∀ {a b}, m.stepRel.crossing a b →
          V'.crossingPoint a ∉ U ∧ V.crossingPoint b = V'.crossingPoint a := fun hab =>
        (hm.crossing_facts hab).2.elim (fun h => ⟨fun hc => h.2.1 (subset_closure hc), h.2.2⟩)
          fun h => (h.2.2 _ hpairs).elim
      refine ⟨D', D, .unmove m, V, V', ⟨_, r', hpiece, hm⟩, rfl, .inr ⟨m, rfl, hm, hpairs⟩,
        fun c hc d => ?_,
        fun c d hcd => ⟨(hm.crossing_facts hcd).1.symm,
          fun _ => (hout hcd).2 ▸ (hout hcd).1, fun d' hd' => ?_⟩,
        fun c d hc z z' hz hzc hzd => ?_, fun k l => ?_,
        fun k y => iff_of_false (by cases m <;> exact id) fun hy => ?_, fun x l => ?_⟩
      · exact ⟨fun h => (hout h).2.symm,
          fun h => (hm.crossing_iff_of_notMem (h.symm ▸ hc) c).2 h.symm⟩
      · exact V'.crossingPoint_injective ((hout hd').2.symm.trans (hout hcd).2)
      · obtain ⟨b, hb, -⟩ := m.existsUnique_stepRel_crossing d
        have hd := hkeep z z' hz (.inr (hzd ▸ (hout hb).1))
        exact absurd hc (by rw [← hzc, ← hd, hzd]; exact (hout hb).1)
      · exact ((hm.circle_facts e.symm hback l).1 k).trans
          ((Equiv.eq_symm_apply e).trans eq_comm)
      · exact hm.component_ne_freeCircle e.symm hback y k
          ((Equiv.eq_symm_apply e).2 hy.symm)
      · exact ((hm.circle_facts e.symm hback l).2 x).trans
          ((Equiv.eq_symm_apply e).trans eq_comm)
  obtain ⟨pre, hpre⟩ := F.toDrawing.exists_isMatched V
  obtain ⟨post, hpost⟩ := V'.exists_isMatched G.toDrawing
  refine ⟨⟨S, S', pre, step, post⟩, V, V', r', T, hpre, hpost, hw, ?_, hrr, hcurve, hcor, hover⟩
  have hcompF : ∀ x, component V.strand (pre.crossing x.1, x.2) = F.comp (X.1.slotDart X.2 x) :=
    fun x => (congrArg Prod.fst (hpre.1 x.1 _)).trans (F.comp_slotDart_eq_component x).symm
  have hstrandG : ∀ d b, G.toDrawing.strand (d, b) = V'.strand (post.crossing.symm d, b) :=
    fun d b => (congrArg (fun z => G.toDrawing.strand (z, b))
      (post.crossing.apply_symm_apply d)).symm.trans (hpost.1 _ b)
  have hcompG : ∀ y, component V'.strand (post.crossing.symm y.1, y.2) =
      G.comp (Y.1.slotDart Y.2 y) := fun y =>
    (congrArg Prod.fst (hstrandG y.1 _)).symm.trans (G.comp_slotDart_eq_component y).symm
  have hptF : ∀ x, Diagram.coordPairL (F.dartPoint (X.1.slotDart X.2 x)) =
      V.crossingPoint (pre.crossing x.1) := fun x => by
    rw [← F.crossingPoint_toDrawing, Diagram.PD.slotDart_fst]
    exact congrArg (fun p => F.link.toPeriodOne.shadow p.1 p.2) (hpre.1 x.1 true).symm
  have hptG : ∀ y, Diagram.coordPairL (G.dartPoint (Y.1.slotDart Y.2 y)) =
      V'.crossingPoint (post.crossing.symm y.1) := fun y => by
    rw [← G.crossingPoint_toDrawing, Diagram.PD.slotDart_fst]
    exact congrArg (fun p => G.link.toPeriodOne.shadow p.1 p.2) (hstrandG y.1 true)
  have hloopF : ∀ k, (V.freeCircle (pre.circle k)).1 = (F.loop k).1 := fun k =>
    (hpre.2 k).trans (F.toDrawing_freeCircle k)
  have hloopG : ∀ l, (V'.freeCircle (post.circle.symm l)).1 = (G.loop l).1 := fun l => by
    exact ((hpost.2 (post.circle.symm l)).symm.trans (congrArg
      (fun z => (G.toDrawing.freeCircle z).1) (post.circle.apply_symm_apply l))).trans
      (G.toDrawing_freeCircle l)
  have hpos : ∀ {c d}, step.stepRel.crossing (pre.crossing c) (post.crossing.symm d) →
      Y.1.isPositiveAt Y.2 d = X.1.isPositiveAt X.2 c := fun {c d} hcd => by
    have h₁ := pre.isPositive_eq c
    have h₂ := (congrArg (Y.1.toLinkDiagram Y.2).isPositive
      (post.crossing.apply_symm_apply d)).symm.trans (post.isPositive_eq (post.crossing.symm d))
    exact h₂.trans ((hfacts _ _ hcd).1.trans h₁)
  -- a related dart lies at a related crossing
  have hsub : ∀ x y, s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) →
      step.stepRel.crossing (pre.crossing x.1) (post.crossing.symm y.1) ∧ y.2 = x.2 := by
    intro x y hxy
    have hrel : step.stepRel.crossing (pre.crossing x.1) (post.crossing.symm y.1) := by
      by_cases hc : V.crossingPoint (pre.crossing x.1) ∈ U
      · exact hinside _ _ hc _ _ hxy (hptF x) (hptG y)
      · rw [huniq _ hc, ← hptF, ← hptG, hkeep _ _ hxy (.inl (hptF x ▸ hc))]
    obtain ⟨hout, hover⟩ := hsame _ _ hxy
    exact ⟨hrel, slot_eq_of_out_of_isOver (hpos hrel) hout hover⟩
  refine ⟨hkind.trans hk.symm, fun x y hxy => ?_, fun x y hrel hslot hx => ?_, fun k l => ?_,
    fun k y => ?_, fun x l => ?_⟩
  · exact ⟨(DressedStep.stepRel_crossing_iff_symm _ _ _).2 (hsub x y hxy).1, (hsub x y hxy).2⟩
  · replace hrel := (DressedStep.stepRel_crossing_iff_symm _ _ _).1 hrel
    obtain ⟨hsign, hoff, hfun⟩ := hfacts _ _ hrel
    rcases hx with hx | ⟨z, hz⟩
    · have hc := hoff hx
      refine ((hdart _ (hptF x ▸ hc)).2 _).2 ⟨?_, ?_, ?_⟩
      · refine Diagram.coordPairL_injective ?_
        rw [hptF, hptG]
        exact (huniq _ hc _).1 hrel
      · rw [Diagram.PD.out_slotDart, Diagram.PD.out_slotDart, hpos hrel, hslot]
      · rw [Diagram.PD.isOver_slotDart, Diagram.PD.isOver_slotDart, hslot]
    · obtain ⟨y', rfl⟩ := (Y.1.slotDart Y.2).surjective z
      obtain ⟨hrel', hslot'⟩ := hsub x y' hz
      have h₁ : y' = y := Prod.ext (post.crossing.symm.injective (hfun _ hrel'))
        (hslot'.trans hslot.symm)
      exact h₁ ▸ hz
  · refine (hloop k l).trans (Iff.trans ?_
      ((hcirc (pre.circle k) (post.circle.symm l)).symm.trans
        (DressedStep.stepRel_circle_iff_symm ⟨S, S', pre, step, post⟩ k l).symm))
    exact iff_of_eq (congrArg₂ Eq (hloopG l).symm (congrArg e (hloopF k).symm))
  · refine (hld k _).trans (Iff.trans ?_
      ((hcs (pre.circle k) (post.crossing.symm y.1, y.2)).symm.trans
        (DressedStep.stepRel_circleSlot_iff_symm ⟨S, S', pre, step, post⟩ k y).symm))
    exact iff_of_eq (congrArg₂ Eq (hcompG y).symm (congrArg e (hloopF k).symm))
  · refine (hdl _ l).trans (Iff.trans ?_
      ((hsc (pre.crossing x.1, x.2) (post.circle.symm l)).symm.trans
        (DressedStep.stepRel_slotCircle_iff_symm ⟨S, S', pre, step, post⟩ x l).symm))
    exact iff_of_eq (congrArg₂ Eq (hloopG l).symm (congrArg e (hcompF x).symm))

/-- The cobordism of a Reidemeister step is swept out by a dressed Reidemeister move whose
relations are those of the step. -/
theorem IsReidemeisterStep.exists_dressedStep (hk : s.kind = .reidemeister)
    (hs : IsReidemeisterStep F G E s) :
    ∃ (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
      (V : μ.source.Drawing F.link.toPeriodOne) (V' : μ.target.Drawing G.link.toPeriodOne),
      F.toDrawing.IsMatched V μ.pre.crossing μ.pre.circle ∧
      V'.IsMatched G.toDrawing μ.post.crossing μ.post.circle ∧
      μ.step.IsSweptOut E.toSlab 0 1 V V' ∧ μ.UnderliesOffTriangle s := by
  obtain ⟨Φ, e, D₁, c, r, -, htr, hD₁, -, -, -, hfix, hmove, hs⟩ := hs
  obtain ⟨μ, V, V', -, -, h₀, h₁, hw, hμ, -⟩ := htr.exists_dressedStep hk hD₁ hfix hmove hs
  exact ⟨μ, V, V', h₀, h₁, hw, hμ⟩

end Knot
