/-
The places over the region of a saddle.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepMovie
import Canon.Bridge.Proofs.LevineZemke.PointCalculus

/-!
# The places over the region of a saddle

A saddle between frames has a movie of a relabelling, a saddle of codes and a relabelling and a
region off which the frames agree and over which lie exactly the ends of the band before and its
sides after.  So a component over the region is that of an end, and a component after the saddle
either comes over the region or meets the component at the place from which it comes.

## Main results

* `Knot.IsSaddleStep.exists_movie_places`: the movie with its places;
* `Canon.LinkDiagram.Drawing.eq_or_eq_of_shadow_mem`: the components over the region;
* `Knot.IsSaddleStep.range_shadow_eq`: the free circles away from the band;
* `Knot.IsSaddleStep.exists_meet`: the components after the saddle.
-/

noncomputable section

open Set Diagram
open scoped Manifold ContDiff

namespace Canon.LinkDiagram.Drawing

open LinkHomology

variable {D : LinkDiagram} {L : Link} {V : D.Drawing L}

/-- The component of a point on a place is that of the place. -/
theorem LiesOn.fst_eq_pointComponent
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} {q : Fin L.numComponents × ℝ}
    (h : V.LiesOn p q) : q.1 = pointComponent ⟨L, D, V⟩ p := by
  rcases p with ⟨c, i⟩ | k
  · have hu : decide (i = 1 ∨ i = 3) = LinkDiagram.isUpper (c, i) := by
      fin_cases i <;> rfl
    exact h.1.trans (congrArg (fun β => (V.strand (c, β)).1) hu)
  · exact h

/-- A component over a region without crossings whose places are the ends of a band is the
component of an end. -/
theorem eq_or_eq_of_shadow_mem {C : LinkDiagram} {pre : D.Relabelling C} {b : C.SaddleBand}
    {A : Set (ℝ × ℝ)} (hoff : ∀ k, V.crossingPoint k ∉ A)
    (hV : ∀ p, V.MeetsOver A p ↔ b.IsEndPlace (pre.point p)) {i : Fin L.numComponents} {t : ℝ}
    (ht : L.shadow i t ∈ A) :
    i = pointComponent ⟨L, D, V⟩ (pre.inverse.point b.ends.1) ∨
      i = pointComponent ⟨L, D, V⟩ (pre.inverse.point b.ends.2) := by
  obtain ⟨p, hp⟩ := V.exists_liesOn_of_isPreconnected (S := {L.curve i t})
    isPreconnected_singleton (singleton_nonempty _)
    (singleton_subset_iff.2 (mem_iUnion.2 ⟨i, t, rfl⟩)) fun j u hu hd => by
      obtain ⟨k, hk⟩ := V.exists_crossingPoint_of_isDoublePoint hd
      refine hoff k ?_
      rw [hk]
      show ((L.curve j u) 0, (L.curve j u) 1) ∈ A
      rw [mem_singleton_iff.1 hu]
      exact ht
  have hlies := hp i t rfl
  have key : ∀ e, C.SamePlace e (pre.point p) →
      i = pointComponent ⟨L, D, V⟩ (pre.inverse.point e) := fun e he => by
    have he' := he.map pre.inverse
    rw [pre.point_inverse_point] at he'
    exact LiesOn.fst_eq_pointComponent (V.liesOn_samePlace he'.symm hlies)
  exact ((b.isEndPlace_iff _).1 ((hV p).1 ⟨_, hlies, ht⟩)).imp (key _) (key _)

end Canon.LinkDiagram.Drawing

namespace Knot

open Canon Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A saddle has a movie that underlies it and a region off which the frames agree and over which
lie exactly the ends of the band before and its sides after. -/
theorem IsSaddleStep.exists_movie_places (hk : s.kind = .saddle) (hs : IsSaddleStep F G E s) :
    ∃ (A : Set (ℝ × ℝ)) (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (a c : ℝ)
      (C : Canon.LinkDiagram) (b : C.SaddleBand) (L L' : Canon.Link) (V : C.Drawing L)
      (V' : (C.saddle b).Drawing L') (pre : (X.1.toLinkDiagram X.2).Relabelling C)
      (post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)),
      (E.toSlab.IsIsotopicRelBoundary T ∧ 0 < a ∧ a < c ∧ c < 1 ∧
        T.IsSliceAt a L ∧ T.IsSliceAt c L' ∧
        (Canon.LinkHomology.MovieStep.relabel pre).IsSweptOut T 0 a F.toDrawing V ∧
        (Canon.LinkHomology.MovieStep.saddle C b).IsSweptOut T a c V V' ∧
        (Canon.LinkHomology.MovieStep.relabel post).IsSweptOut T c 1 V' G.toDrawing) ∧
      DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s ∧
      IsClosed A ∧ F.toDrawing.AgreesOff G.toDrawing A ∧
      (∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
        F.toDrawing.crossingPoint k) ∧
      (∀ k, F.toDrawing.crossingPoint k ∉ A) ∧
      (∀ p, F.toDrawing.MeetsOver A p ↔ b.IsEndPlace (pre.point p)) ∧
      (∀ p, G.toDrawing.MeetsOver A (post.point p) ↔ b.IsSidePlace p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
        (x, t) ∈ E.carrier → x ∈ F.link.carrier := by
  obtain ⟨e, h, τ, σ₀, γ, hS, hup, hFout, hGout, hF₂, hG₂⟩ := hs.exists_saddleShape
  obtain ⟨T, M, hiso, hflat⟩ := hS.exists_regular hup
  obtain ⟨T₂, P, Φ, σ, a, c, C, b, L, L', V, V', pre, post, centre, radius, hiso₂, ha, hac, hc,
    hL, hL', hw₁, hw₂, hw₃, hΦ, hΦ', hσ, hσ0, hσ1, hσac, hrest, hover, hsub, hpre, hpost, hoff⟩ :=
    hflat.exists_movie F.toDrawing G.toDrawing
  set A := e.symm ⁻¹' Canon.profileSquare
  have hA : IsClosed A := hflat.isClosed
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hund := hs.underlies_of_movie hk ha hac hc hL hL' hw₁ hw₃ hΦ hΦ' hσ hσ0 hσ1 hσac hA hrest
    hover hsub hpre hpost hoff hF₂ hG₂ (fun k => hFout _) fun l => hGout _
  have hFG : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k := fun k =>
    P.plane_injective (σ a) ((hpost (pre.crossing k)).symm.trans
      (((hover.2.1.1 (pre.crossing k) (Finset.notMem_empty _)).2.2).trans (hpre k)))
  -- the places over the region are kept by the two relabellings
  have hfix : ∀ r, (∀ x, P.toEquiv r x = x) → ∀ v, P.plane r v = v := fun r hr v => by
    simp [VerticalIsotopy.plane, hr]
  have hid : ∀ r, (∀ x, P.toEquiv r x = x) → P.plane r '' A = A := fun r hr => by
    simp [funext (hfix r hr)]
  have hpull : ∀ r (v : ℝ × ℝ), P.symm.plane r (P.plane r v) = v := fun r => P.plane_symm_plane r
  have hrestAt : ∀ {a₁ b₁ : ℝ}, a₁ ∈ Icc (0 : ℝ) 1 → b₁ ≤ 1 → ∀ τ ∈ Icc a₁ b₁,
      ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
        (Φ (x, τ) ∈ T₂.carrier ↔ Φ (x, a₁) ∈ T₂.carrier) := fun ha₁ hb₁ τ hτ x hx =>
    (hrest τ ⟨ha₁.1.trans hτ.1, hτ.2.trans hb₁⟩ x hx).trans (hrest _ ha₁ x hx).symm
  have hend : ∀ (r : ℝ) (v : ℝ × ℝ), (∀ x, P.toEquiv r x = x) → P.symm.plane r v = v :=
    fun r v hr => (congrArg (P.symm.plane r) (hfix r hr v).symm).trans (hpull r v)
  have hcF : ∀ k, (F.toDrawing.movedBy P.symm (σ 0)).crossingPoint k =
      F.toDrawing.crossingPoint k := fun k =>
    (F.toDrawing.crossingPoint_movedBy _ _ _).trans (hend _ _ hσ0)
  have hcG : ∀ k, (G.toDrawing.movedBy P.symm (σ 1)).crossingPoint k =
      G.toDrawing.crossingPoint k := fun k =>
    (G.toDrawing.crossingPoint_movedBy _ _ _).trans (hend _ _ hσ1)
  have hkeep₁ : ∀ p, F.toDrawing.MeetsOver A p ↔
      V.MeetsOver (P.plane (σ a) '' A) (pre.point p) := fun p => by
    have := hw₁.meetsOver_iff_of_moved hA ha T₂.slice_zero hL hΦ hΦ' hσ
      (hrestAt h0 (hac.trans hc).le)
      (fun k => by rw [hcF, LinkDiagram.Drawing.crossingPoint_movedBy, hpre k, hpull])
      (fun k => by rw [hcF]; exact hoff k) p
    rwa [LinkDiagram.Drawing.meetsOver_movedBy_symm, LinkDiagram.Drawing.meetsOver_movedBy_symm,
      hid _ hσ0] at this
  have hkeep₃ : ∀ p, V'.MeetsOver (P.plane (σ a) '' A) p ↔
      G.toDrawing.MeetsOver A (post.point p) := fun p => by
    have hmove : ∀ k, (G.toDrawing.movedBy P.symm (σ 1)).crossingPoint (post.crossing k) =
        (V'.movedBy P.symm (σ c)).crossingPoint k := fun k => by
      rw [hcG, hσac, LinkDiagram.Drawing.crossingPoint_movedBy, hpost k, hpull]
    have := hw₃.meetsOver_iff_of_moved hA hc hL' T₂.slice_one hΦ hΦ' hσ
      (hrestAt (a₁ := c) (b₁ := 1) ⟨(ha.trans hac).le, hc.le⟩ le_rfl) hmove
      (fun k => by
        rw [← hmove, hcG]
        obtain ⟨k, rfl⟩ := pre.crossing.surjective k
        exact fun e => hoff k (by rw [← hFG]; exact e)) p
    rwa [LinkDiagram.Drawing.meetsOver_movedBy_symm, LinkDiagram.Drawing.meetsOver_movedBy_symm,
      hid _ hσ1, hσac] at this
  obtain ⟨hV, hV'⟩ := hover.meetsOver_iff hsub
    (LinkDiagram.Drawing.exists_two_places_map pre hkeep₁ hF₂)
    (LinkDiagram.Drawing.exists_two_places_comap post hkeep₃ hG₂)
  have hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
      (x ∈ F.link.toPeriodOne.image ↔ x ∈ G.link.toPeriodOne.image) := fun x hx => by
    rw [← hrest 1 h1 x hx, hσ, hσ1]
    exact (Set.ext_iff.1 T₂.slice_one.1 x)
  refine ⟨A, T₂, a, c, C, b, L, L', V, V', pre, post,
    ⟨hiso.trans hiso₂, ha, hac, hc, hL, hL', hw₁, hw₂, hw₃⟩, hund, hA,
    .of_same hA hsame (fun c' => ⟨pre.crossing.symm (post.crossing.symm c'), ?_⟩)
      (fun k => ⟨_, hFG k⟩),
    hFG, hoff, fun p => (hkeep₁ p).trans (hV _), fun p => (hkeep₃ p).symm.trans (hV' p),
    fun t ht x hx hC => F.link.image_toPeriodOne ▸ (hS.outside t ht x hx).1 ⟨hC, ht⟩⟩
  exact (hFG _).symm.trans (congrArg G.toDrawing.crossingPoint ((congrArg post.crossing
    (pre.crossing.apply_symm_apply _)).trans (post.crossing.apply_symm_apply c')))

variable {A : Set (ℝ × ℝ)} {C : Canon.LinkDiagram} {b : C.SaddleBand}
  {pre : (X.1.toLinkDiagram X.2).Relabelling C}
  {post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)}

/-- A free circle away from the band has one shadow before the saddle and after it. -/
theorem IsSaddleStep.range_shadow_eq (h : IsSaddleStep F G E s)
    (hund : DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s) {k : Fin X.1.loops}
    {l : Fin b.numFreeCircles} (hk : ¬ b.IsEndPlace (.inr (pre.circle k)))
    (he : b.point (.inr (pre.circle k)) = .inr l) :
    range (G.link.toPeriodOne.shadow (G.loop (post.circle l)).1) =
      range (F.link.toPeriodOne.shadow (F.loop k).1) := by
  refine (Frame.range_diagram_eq_iff _ _).1 ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hloop, -⟩ := h
  exact (hloop k (post.circle l)).1 ((hund.2.2.1 k (post.circle l)).2
    ((DressedStep.stepRel_circle_iff _ _ _).2
      ⟨l, ⟨fun e => hk (.inl e), fun e => hk (.inr e), he⟩, rfl⟩))

/-- A component after a saddle away from the sides of the band meets the component at the place
from which it comes. -/
theorem IsSaddleStep.exists_meet (h : IsSaddleStep F G E s)
    (hund : DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s)
    (hag : F.toDrawing.AgreesOff G.toDrawing A)
    (hFG : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k)
    (hoff : ∀ k, F.toDrawing.crossingPoint k ∉ A)
    (hF : ∀ p, F.toDrawing.MeetsOver A p ↔ b.IsEndPlace (pre.point p))
    {q : MarkedPoint (C.saddle b).toUnorientedDiagram} (hq : ¬ b.IsSidePlace q) :
    ∃ p, b.point (pre.point p) = q ∧
      ∃ θ, G.link (pointComponent G.drawnDiagram (post.point q)) θ ∈
        range (F.link (pointComponent F.drawnDiagram p)) := by
  rcases q with y | l
  · obtain ⟨k, hk⟩ := pre.crossing.surjective y.1
    refine ⟨.inl (k, y.2), ?_, ?_⟩
    · show b.point (.inl (pre.crossing k, y.2)) = _
      rw [point_inl, hk]
      rfl
    have hstrand := hag.strand_curve_eq (c := k) (c' := post.crossing y.1)
      (by rw [← hk]; exact hFG k) (hoff k) (LinkDiagram.isUpper (k, y.2))
    exact ⟨2 * Real.pi * (G.toDrawing.strand
      (post.crossing y.1, LinkDiagram.isUpper (k, y.2))).2, _, hstrand.symm⟩
  · obtain ⟨k₀, hk₀, he⟩ := b.exists_of_not_isSidePlace hq
    obtain ⟨k, rfl⟩ := pre.circle.surjective k₀
    refine ⟨.inr k, he, 0, ?_⟩
    obtain ⟨u, hu⟩ := (h.range_shadow_eq hund hk₀ he).subset ⟨(0 : ℝ), rfl⟩
    set y := G.link.toPeriodOne.curve (G.loop (post.circle l)).1 0 with hy
    have hyA : (y 0, y 1) ∉ A := fun e => hk₀ ((hF (.inr k)).1
      ⟨((F.loop k).1, u), rfl, by rw [hu]; exact e⟩)
    obtain ⟨i, t, hi⟩ := mem_iUnion.1 ((hag.same y hyA).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
    have hik : i = (F.loop k).1 := F.toDrawing.eq_freeCircle_of_shadow_eq (k := k) (s := u)
      (t := t) ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)) hi).trans hu.symm)
    subst hik
    refine ⟨2 * Real.pi * t, hi.trans ?_⟩
    show G.link _ (2 * Real.pi * 0) = _
    rw [mul_zero]
    rfl

end Knot

end
