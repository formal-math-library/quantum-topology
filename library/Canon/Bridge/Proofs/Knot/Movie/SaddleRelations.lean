import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Bridge.Proofs.Knot.Movie.BandPlaces
import Canon.Bridge.Proofs.Knot.Movie.PlacesOver
import Canon.Bridge.Proofs.Knot.Movie.StrandPoints

/-!
# The relations of a saddle in slots

When two frames agree off a region over which exactly the ends of a band change to its sides, the
step that keeps what the frames have in common has the relations of the saddle along that band.

## Main results

* `Knot.TracksStatic.underlies_saddle`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Diagram Canon Canon.LinkHomology

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y} {s : MovieStep X Y}

/-- The plane points of a component in coordinates are those of its shadow. -/
theorem Frame.image_range_diagram (F : Frame X) (i : Fin F.n) :
    coordPairL '' range (F.diagram i) = range (F.link.toPeriodOne.shadow i) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact F.exists_shadow_eq hw
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨2 * π * t, rfl⟩, (F.shadow_eq i t).symm⟩

/-- Two components have the same plane points exactly when their shadows do. -/
theorem Frame.range_diagram_eq_iff (i : Fin F.n) (j : Fin G.n) :
    range (F.diagram i) = range (G.diagram j) ↔
      range (G.link.toPeriodOne.shadow j) = range (F.link.toPeriodOne.shadow i) := by
  rw [← F.image_range_diagram, ← G.image_range_diagram]
  exact ⟨fun e => (congrArg _ e).symm, fun e => coordPairL_injective.image_injective e.symm⟩

/-- A point of a free loop is at no crossing of a frame with the crossings at the same places. -/
theorem Frame.notMem_crossings_of_loop {Q : Set (ℝ × ℝ)}
    (hag : F.toDrawing.AgreesOff G.toDrawing Q) {k : Fin X.1.loops}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (F.diagram (F.loop k).1)) :
    z ∉ G.diagram.crossings := by
  rintro hc
  obtain ⟨t, ht⟩ := F.exists_shadow_eq hz
  obtain ⟨i, j, u, v, hu, hv, hne⟩ := hc
  have hd : G.link.toPeriodOne.IsDoublePoint (i, u / (2 * π)) := by
    refine (Diagram.isDoublePoint_toPeriodOne_iff G.isProjectionOf _ _).2 ?_
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
    exact ⟨i, j, u, v, rfl, hv.trans hu.symm, hne⟩
  obtain ⟨c', hc'⟩ := G.toDrawing.exists_crossingPoint_of_isDoublePoint hd
  obtain ⟨c, hc⟩ := hag.crossing c'
  refine F.toDrawing.shadow_freeCircle_ne_crossingPoint k t c (ht.trans ?_)
  rw [hc, hc', G.shadow_eq, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), hu]

/-- A free loop and a strand of agreeing frames with a common point both have a point over the
region. -/
theorem Frame.meetsOver_of_loop_strand {Q : Set (ℝ × ℝ)}
    (hag : F.toDrawing.AgreesOff G.toDrawing Q) {k : Fin X.1.loops}
    {y : Fin Y.1.numCrossings × Fin 4}
    (h : (range (F.diagram (F.loop k).1) ∩ G.strand (Y.1.slotDart Y.2 y)).Nonempty) :
    F.toDrawing.MeetsOver Q (.inr k) ∧ G.toDrawing.MeetsOver Q (.inl y) := by
  obtain ⟨z, hzk, hzy⟩ := h
  obtain ⟨q, hq, hqs⟩ :=
    G.exists_liesOn_of_mem_strand hzy (Frame.notMem_crossings_of_loop hag hzk)
  obtain ⟨t, ht⟩ := F.exists_shadow_eq hzk
  exact hag.meetsOver_of_shadow_eq hq (hqs.trans ht.symm)

/-- A free loop with a point off the region, the others over it being the ends of one edge, has a
point of the strand at either slot of that edge. -/
theorem Frame.loop_strand_nonempty {Q : Set (ℝ × ℝ)}
    (hag : F.toDrawing.AgreesOff G.toDrawing Q) {k : Fin X.1.loops}
    (hk : F.toDrawing.MeetsOver Q (.inr k)) {t : ℝ}
    (ht : F.link.toPeriodOne.shadow (F.loop k).1 t ∉ Q) {y : Fin Y.1.numCrossings × Fin 4}
    (hall : ∀ p, G.toDrawing.MeetsOver Q p →
      p = .inl y ∨ p = .inl ((Y.1.toLinkDiagram Y.2).edge y)) :
    (range (F.diagram (F.loop k).1) ∩ G.strand (Y.1.slotDart Y.2 y)).Nonempty := by
  obtain ⟨p, q, hp, hq, hs⟩ := hag.exists_meetsOver_of_notMem (k := k) hk ht
  have hy : G.toDrawing.LiesOn (.inl y) q := by
    rcases hall p hp with rfl | rfl
    · exact hq
    · have := G.toDrawing.liesOn_edge hq
      erw [(Y.1.toLinkDiagram Y.2).edge_edge] at this
      exact this
  obtain ⟨z, hz, hze⟩ := G.exists_mem_strand_of_liesOn hy
  refine ⟨z, ⟨2 * π * t, coordPairL_injective ?_⟩, hz⟩
  rw [← F.shadow_eq]
  exact (hze.trans hs).symm

/-- A step that keeps what two frames have in common has the relations of a saddle along a band,
if off a region the frames agree and over it the ends of the band change to its sides. -/
theorem TracksStatic.underlies_saddle (hk : s.kind = .saddle) (h : TracksStatic F G s)
    {D : Canon.LinkDiagram} (pre : (X.1.toLinkDiagram X.2).Relabelling D) (b : D.SaddleBand)
    (post : (D.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)) {Q : Set (ℝ × ℝ)}
    (hdart : ∀ x y, s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) ↔
      y.1 = post.crossing (pre.crossing x.1) ∧ y.2 = x.2)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ Q →
      (x ∈ F.link.toPeriodOne.image ↔ x ∈ G.link.toPeriodOne.image))
    (hc : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k)
    (hl : ∀ k l, ¬ b.IsEndPlace (.inr (pre.circle k)) → b.point (.inr (pre.circle k)) = .inr l →
      range (G.link.toPeriodOne.curve (G.toDrawing.freeCircle (post.circle l)).1) =
        range (F.link.toPeriodOne.curve (F.toDrawing.freeCircle k).1))
    (hF : ∀ p, F.toDrawing.MeetsOver Q p ↔ b.IsEndPlace (pre.point p))
    (hG : ∀ p, G.toDrawing.MeetsOver Q (post.point p) ↔ b.IsSidePlace p)
    (hFout : ∀ k, ∃ t, F.link.toPeriodOne.shadow (F.loop k).1 t ∉ Q)
    (hGout : ∀ l, ∃ t, G.link.toPeriodOne.shadow (G.loop l).1 t ∉ Q) :
    DressedStep.Underlies ⟨D, D.saddle b, pre, .saddle D b, post⟩ s := by
  obtain ⟨-, hloop, hld, hdl⟩ := h
  have hF' : ∀ p, F.toDrawing.MeetsOver Q p → b.IsEndPlace (pre.point p) := fun p => (hF p).1
  have hGside : ∀ p, G.toDrawing.MeetsOver Q p → ∃ p', post.point p' = p ∧ b.IsSidePlace p' := by
    intro p hp
    obtain ⟨p', rfl⟩ : ∃ p', post.point p' = p := by
      rcases p with ⟨c, j⟩ | l
      · exact ⟨.inl (post.crossing.symm c, j),
          congrArg Sum.inl (Prod.ext (post.crossing.apply_symm_apply c) rfl)⟩
      · exact ⟨.inr (post.circle.symm l), congrArg Sum.inr (post.circle.apply_symm_apply l)⟩
    exact ⟨p', rfl, (hG p').1 hp⟩
  have hag : F.toDrawing.AgreesOff G.toDrawing Q := by
    refine ⟨hsame, fun c' => ⟨pre.crossing.symm (post.crossing.symm c'), ?_⟩,
      fun c => ⟨_, hc c⟩, fun l hl' => ?_, fun k hk' => ?_⟩
    · exact (hc _).symm.trans (congrArg G.toDrawing.crossingPoint ((congrArg post.crossing
        (pre.crossing.apply_symm_apply _)).trans (post.crossing.apply_symm_apply c')))
    · obtain ⟨l₀, rfl⟩ := post.circle.surjective l
      obtain ⟨k₀, hk₀, he⟩ := b.exists_of_not_isSidePlace (l := l₀) fun e =>
          hl' ((hG (.inr l₀)).2 e)
      obtain ⟨k, rfl⟩ := pre.circle.surjective k₀
      exact ⟨k, fun e => hk₀ (hF' _ e), hl k l₀ hk₀ he⟩
    · obtain ⟨l, he, hl'⟩ := b.exists_point_of_not_isEndPlace (k := pre.circle k)
        fun e => hk' ((hF (.inr k)).2 e)
      exact ⟨post.circle l, fun e => hl' ((hG (.inr l)).1 e),
        (hl k l (fun e => hk' ((hF (.inr k)).2 e)) he).symm⟩
  refine ⟨hk.symm, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · refine (hdart x y).trans (Iff.trans ?_
      (and_congr_left' (DressedStep.stepRel_crossing_iff _ _ _).symm))
    exact ⟨fun ⟨e, e'⟩ => ⟨⟨_, rfl, e.symm⟩, e'⟩, fun ⟨⟨_, rfl, e⟩, e'⟩ => ⟨e.symm, e'⟩⟩
  · refine ((hloop k l).trans (Frame.range_diagram_eq_iff _ _)).trans
      (Iff.trans ?_ (DressedStep.stepRel_circle_iff _ _ _).symm)
    by_cases hend : b.IsEndPlace (.inr (pre.circle k))
    · refine iff_of_false (fun e => ?_) ?_
      · obtain ⟨l₀, rfl⟩ := post.circle.surjective l
        by_cases hside : b.IsSidePlace (.inr l₀)
        · cases b with
          | betweenEdges x u hx hu ne inFace =>
            simp [LinkDiagram.SaddleBand.IsEndPlace, LinkDiagram.SaddleBand.ends] at hend
          | onEdge x =>
            simp [LinkDiagram.SaddleBand.IsEndPlace, LinkDiagram.SaddleBand.ends] at hend
          | edgeCircle x i =>
            simp [LinkDiagram.SaddleBand.IsSidePlace, LinkDiagram.SaddleBand.newEnds] at hside
          | betweenCircles i j ne =>
            obtain ⟨other, hne, hother⟩ : ∃ other, other ≠ pre.circle k ∧
                (LinkDiagram.SaddleBand.betweenCircles i j ne).IsEndPlace (.inr other) := by
              rcases hend with e' | e'
              · exact ⟨j, fun h' => ne (Sum.inr_injective (e'.trans (congrArg Sum.inr h'.symm))),
                  .inr rfl⟩
              · exact ⟨i, fun h' => ne ((Sum.inr_injective (e'.trans
                  (congrArg Sum.inr h'.symm))).symm), .inl rfl⟩
            obtain ⟨k', rfl⟩ := pre.circle.surjective other
            obtain ⟨t, ht⟩ := hFout k'
            refine hag.range_shadow_ne (k := k) (k' := k') (fun h' => hne (congrArg _ h'))
              ((hF (.inr k')).2 hother) ht (l := post.circle l₀) (fun p hp => ?_) e
            obtain ⟨p', rfl, hp'⟩ := hGside p hp
            rcases p' with y | l'
            · simp [LinkDiagram.SaddleBand.IsSidePlace, LinkDiagram.SaddleBand.newEnds,
                LinkDiagram.OnEdge] at hp'
            · simp only [LinkDiagram.SaddleBand.IsSidePlace, or_self,
                LinkDiagram.SaddleBand.newEnds] at hp' hside
              exact congrArg post.point (hp'.symm.trans hside)
          | onCircle i =>
            obtain ⟨other, hne, hother⟩ : ∃ other, other ≠ l₀ ∧
                (LinkDiagram.SaddleBand.onCircle i).IsSidePlace (.inr other) := by
              rcases hside with e' | e'
              · exact ⟨Fin.last _, fun h' => (Fin.castSucc_lt_last i).ne
                  (Sum.inr_injective (e'.trans (congrArg Sum.inr h'.symm))), .inr rfl⟩
              · exact ⟨i.castSucc, fun h' => (Fin.castSucc_lt_last i).ne'
                  (Sum.inr_injective (e'.trans (congrArg Sum.inr h'.symm))), .inl rfl⟩
            obtain ⟨t, ht⟩ := hGout (post.circle other)
            refine hag.symm.range_shadow_ne (k := post.circle l₀) (k' := post.circle other)
              (fun h' => hne (post.circle.injective h')) ((hG (.inr other)).2 hother) ht (l := k)
              (fun p hp => ?_) e.symm
            have hp' := hF' p hp
            rcases p with y | k'
            · obtain ⟨_, h', -⟩ | ⟨_, h', -⟩ := hp' <;> exact absurd h'.symm Sum.inl_ne_inr
            · simp only [LinkDiagram.SaddleBand.IsEndPlace, or_self,
                LinkDiagram.SaddleBand.ends, LinkDiagram.Relabelling.point, Sum.map_inr]
                at hp' hend
              exact congrArg Sum.inr
                (pre.circle.injective (Sum.inr_injective (hp'.symm.trans hend)))
        · obtain ⟨k₀, hk₀, he⟩ := b.exists_of_not_isSidePlace hside
          obtain ⟨k₁, rfl⟩ := pre.circle.surjective k₀
          obtain ⟨v, hv⟩ := (hl k₁ l₀ hk₀ he).superset ⟨(0 : ℝ), rfl⟩
          obtain ⟨u, hu⟩ := e.subset ⟨v, rfl⟩
          refine hk₀ ?_
          have he' : k₁ = k := F.toDrawing.freeCircle.injective (Subtype.ext
            (F.toDrawing.eq_freeCircle_of_shadow_eq (k := k) (j := (F.toDrawing.freeCircle k₁).1)
              (s := u) (t := 0) ((congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1))
                  hv).symm.trans hu.symm)))
          rw [he']
          exact hend
      · rintro ⟨l', ⟨h₁, h₂, -⟩, -⟩
        exact hend.elim h₁ h₂
    · obtain ⟨l₀, he, -⟩ := b.exists_point_of_not_isEndPlace hend
      have hrange := hl k l₀ hend he
      constructor
      · intro e
        refine ⟨l₀, ⟨fun h' => hend (.inl h'), fun h' => hend (.inr h'), he⟩, ?_⟩
        obtain ⟨v, hv⟩ := hrange.superset ⟨(0 : ℝ), rfl⟩
        obtain ⟨u, hu⟩ := e.superset ⟨(0 : ℝ), rfl⟩
        refine G.toDrawing.freeCircle.injective (Subtype.ext
          (G.toDrawing.eq_freeCircle_of_shadow_eq (k := l)
            (j := (G.toDrawing.freeCircle (post.circle l₀)).1) (s := u) (t := v) ?_))
        exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) hv).trans hu.symm
      · rintro ⟨l', ⟨-, -, he'⟩, rfl⟩
        obtain rfl := Sum.inr_injective (he.symm.trans he')
        exact congrArg (Set.image fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) hrange |>
          fun e => ((range_comp _ _).trans e).trans (range_comp _ _).symm
  · refine (hld k _).trans (Iff.trans ?_ (DressedStep.stepRel_circleSlot_iff _ _ _).symm)
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := Frame.meetsOver_of_loop_strand hag e
      obtain ⟨p', hp', hs'⟩ := hGside _ h₂
      rcases p' with ⟨c, j⟩ | l'
      · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Sum.inl_injective hp')
        obtain rfl : j = y.2 := e₂
        exact ⟨c, ⟨hF' _ h₁, hs'⟩, e₁⟩
      · exact absurd hp' Sum.inr_ne_inl
    · rintro ⟨c, ⟨hend, hs'⟩, hy⟩
      obtain ⟨t, ht⟩ := hFout k
      refine Frame.loop_strand_nonempty hag ((hF (.inr k)).2 hend) ht fun p hp => ?_
      obtain ⟨p', rfl, hp'⟩ := hGside p hp
      cases b with
      | betweenEdges x u hx hu ne inFace =>
        simp [LinkDiagram.SaddleBand.ends] at hend
      | onEdge x => simp [LinkDiagram.SaddleBand.ends] at hend
      | betweenCircles i j ne =>
        simp [LinkDiagram.SaddleBand.newEnds, LinkDiagram.OnEdge] at hs'
      | onCircle i =>
        simp [LinkDiagram.SaddleBand.newEnds, LinkDiagram.OnEdge] at hs'
      | edgeCircle x i =>
        rcases p' with z | l'
        · simp only [LinkDiagram.SaddleBand.IsSidePlace, LinkDiagram.SaddleBand.newEnds, or_self]
            at hp' hs'
          have hpy : post.point (.inl (c, y.2)) = .inl y := congrArg Sum.inl (Prod.ext hy rfl)
          rcases LinkDiagram.OnEdge.eq_or_eq hs' hp' with rfl | rfl
          · exact .inl hpy
          · refine .inr (congrArg Sum.inl ?_)
            exact (post.edge_eq _).trans (congrArg _ (Prod.ext hy rfl))
        · simp [LinkDiagram.SaddleBand.IsSidePlace, LinkDiagram.SaddleBand.newEnds] at hp'
  · rw [hdl, inter_comm]
    constructor
    · intro e
      obtain ⟨h₁, h₂⟩ := Frame.meetsOver_of_loop_strand hag.symm e
      obtain ⟨p', hp', hs'⟩ := hGside _ h₁
      rcases p' with z | l'
      · exact absurd hp' Sum.inl_ne_inr
      · obtain rfl := Sum.inr_injective hp'
        exact .inl ⟨l', .inr ⟨pre.crossing x.1, rfl, hs', hF' _ h₂⟩, rfl⟩
    · rintro (⟨l', ⟨_, h', -⟩ | ⟨c, rfl : c = pre.crossing x.1, hs', hend⟩, rfl : l =
        post.circle l'⟩
        | ⟨_, -, h'⟩)
      · exact h'.elim
      · obtain ⟨t, ht⟩ := hGout (post.circle l')
        refine Frame.loop_strand_nonempty hag.symm ((hG (.inr l')).2 hs') ht fun p hp => ?_
        have hp' := hF' p hp
        cases b with
        | betweenEdges x u hx hu ne inFace =>
          simp [LinkDiagram.SaddleBand.newEnds] at hs'
        | edgeCircle x i => simp [LinkDiagram.SaddleBand.newEnds] at hs'
        | betweenCircles i j ne =>
          simp [LinkDiagram.SaddleBand.ends, LinkDiagram.OnEdge] at hend
        | onCircle i => simp [LinkDiagram.SaddleBand.ends, LinkDiagram.OnEdge] at hend
        | onEdge z₀ =>
          rcases p with z | k'
          · simp only [LinkDiagram.SaddleBand.IsEndPlace, LinkDiagram.SaddleBand.ends, or_self,
              LinkDiagram.Relabelling.point, Sum.map_inl] at hp' hend
            have hinj : Function.Injective (Prod.map pre.crossing id :
                Fin X.1.numCrossings × Fin 4 → _) :=
              pre.crossing.injective.prodMap Function.injective_id
            rcases LinkDiagram.OnEdge.eq_or_eq hend hp' with e' | e'
            · exact .inl (congrArg Sum.inl (hinj (e'.trans (Prod.ext rfl rfl))))
            · exact .inr (congrArg Sum.inl (hinj (e'.trans (pre.edge_eq x).symm)))
          · obtain h' | h' := hp' <;> exact absurd h' Sum.inl_ne_inr
      · exact h'.elim

end Knot

end
