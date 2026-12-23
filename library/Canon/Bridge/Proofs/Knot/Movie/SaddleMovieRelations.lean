import Canon.Bridge.Proofs.Knot.Movie.SaddleOverPlaces
import Canon.Bridge.Proofs.Knot.Movie.SaddleRelations
import Canon.Bridge.Proofs.Knot.Movie.SaddleTracks

/-!
# The relations of a saddle seen over a disc

Drawings that show a saddle over a disc, got from the two frames of a saddle step by moving the
plane and relabelling so that the places over a region and the circles off it are kept, have the
relations of the step if the moved region holds the disc: the region has at most two places in each
frame, so exactly the ends and sides.

## Main results

* `Knot.IsSaddleStep.underlies_of_isSaddleOver`.
-/

noncomputable section

open Set Diagram Canon Canon.LinkHomology

namespace Canon.LinkDiagram

variable {D E : LinkDiagram}

/-- Every name of a place of the target of a relabelling is the image of one of the source. -/
theorem Relabelling.exists_point_eq (M : D.Relabelling E)
    (q : (Fin E.numCrossings × Fin 4) ⊕ Fin E.numFreeCircles) : ∃ p, M.point p = q := by
  rcases q with ⟨k, j⟩ | k
  · exact ⟨.inl (M.crossing.symm k, j),
      congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply k) rfl)⟩
  · exact ⟨.inr (M.circle.symm k), congrArg Sum.inr (M.circle.apply_symm_apply k)⟩

namespace Drawing

variable {L L' : Link} {V : D.Drawing L} {W : E.Drawing L'} {A B : Set (ℝ × ℝ)}

/-- A relabelling that keeps the places over a region carries a bound of two forwards. -/
theorem exists_two_places_map (M : D.Relabelling E)
    (hM : ∀ p, V.MeetsOver A p ↔ W.MeetsOver B (M.point p))
    (h : ∃ R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V.MeetsOver A p → ∃ r ∈ R, D.SamePlace r p) :
    ∃ R : Finset ((Fin E.numCrossings × Fin 4) ⊕ Fin E.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, W.MeetsOver B p → ∃ r ∈ R, E.SamePlace r p := by
  classical
  obtain ⟨R, hR, hcov⟩ := h
  refine ⟨R.image M.point, Finset.card_image_le.trans hR, fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ := M.exists_point_eq q
  obtain ⟨r, hr, hrp⟩ := hcov p ((hM p).2 hq)
  exact ⟨_, Finset.mem_image_of_mem _ hr, hrp.map M⟩

/-- A relabelling that keeps the places over a region carries a bound of two backwards. -/
theorem exists_two_places_comap (M : D.Relabelling E)
    (hM : ∀ p, V.MeetsOver A p ↔ W.MeetsOver B (M.point p))
    (h : ∃ R : Finset ((Fin E.numCrossings × Fin 4) ⊕ Fin E.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, W.MeetsOver B p → ∃ r ∈ R, E.SamePlace r p) :
    ∃ R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V.MeetsOver A p → ∃ r ∈ R, D.SamePlace r p := by
  classical
  obtain ⟨R, hR, hcov⟩ := h
  choose f hf using M.exists_point_eq
  refine ⟨R.image f, Finset.card_image_le.trans hR, fun p hp => ?_⟩
  obtain ⟨r, hr, hrp⟩ := hcov _ ((hM p).1 hp)
  refine ⟨_, Finset.mem_image_of_mem _ hr, ?_⟩
  have hinj : Function.Injective M.point :=
    ((M.crossing.injective.prodMap Function.injective_id).sumMap M.circle.injective)
  rw [← hf r] at hrp
  rcases hrp with e | ⟨z, e, e'⟩
  · exact .inl (hinj e)
  · rcases p with y | k
    · refine .inr ⟨y, rfl, hinj ?_⟩
      obtain rfl := Sum.inl_injective e
      exact e'.trans (congrArg Sum.inl (M.edge_eq y).symm)
    · exact absurd e Sum.inr_ne_inl

end Drawing

end Canon.LinkDiagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A saddle shown over a disc inside the image of a region under a move `π` of the plane gives
the relations of a saddle step, if from the frames to it the places over the region are kept and
the circles off it are moved by `π`. -/
theorem IsSaddleStep.underlies_of_isSaddleOver (hk : s.kind = .saddle)
    (hs : IsSaddleStep F G E s) {D : Canon.LinkDiagram}
    (pre : (X.1.toLinkDiagram X.2).Relabelling D) (b : D.SaddleBand)
    (post : (D.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)) {A : Set (ℝ × ℝ)} (hA : IsClosed A)
    {L L' : Canon.Link} {V : D.Drawing L} {V' : (D.saddle b).Drawing L'} {centre : ℝ × ℝ}
    {radius : ℝ} (hover : V.IsSaddleOver V' centre radius)
    {π : ℝ × ℝ → ℝ × ℝ} (hπ : Function.Injective π) (hsub : roundDisc centre radius ⊆ π '' A)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
      (x ∈ F.link.toPeriodOne.image ↔ x ∈ G.link.toPeriodOne.image))
    (hc : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k)
    (hpre : ∀ p, F.toDrawing.MeetsOver A p ↔ V.MeetsOver (π '' A) (pre.point p))
    (hpost : ∀ p, V'.MeetsOver (π '' A) p ↔ G.toDrawing.MeetsOver A (post.point p))
    (hcirc₀ : ∀ k, ¬ F.toDrawing.MeetsOver A (.inr k) →
      range (L.shadow (V.freeCircle (pre.circle k)).1) =
        π '' range (F.link.toPeriodOne.shadow (F.toDrawing.freeCircle k).1))
    (hcirc₁ : ∀ l, ¬ V'.MeetsOver (π '' A) (.inr l) →
      π '' range (G.link.toPeriodOne.shadow (G.toDrawing.freeCircle (post.circle l)).1) =
        range (L'.shadow (V'.freeCircle l).1))
    (hF₂ : ∃ R : Finset ((Fin X.1.numCrossings × Fin 4) ⊕ Fin X.1.loops),
      R.card ≤ 2 ∧ ∀ p, F.toDrawing.MeetsOver A p → ∃ r ∈ R,
        (X.1.toLinkDiagram X.2).SamePlace r p)
    (hG₂ : ∃ R : Finset ((Fin Y.1.numCrossings × Fin 4) ⊕ Fin Y.1.loops),
      R.card ≤ 2 ∧ ∀ p, G.toDrawing.MeetsOver A p → ∃ r ∈ R,
        (Y.1.toLinkDiagram Y.2).SamePlace r p)
    (hFout : ∀ k, ∃ t, F.link.toPeriodOne.shadow (F.loop k).1 t ∉ A)
    (hGout : ∀ l, ∃ t, G.link.toPeriodOne.shadow (G.loop l).1 t ∉ A) :
    DressedStep.Underlies ⟨D, D.saddle b, pre, .saddle D b, post⟩ s := by
  obtain ⟨hV, hV'⟩ := hover.meetsOver_iff hsub
    (LinkDiagram.Drawing.exists_two_places_map pre hpre hF₂)
    (LinkDiagram.Drawing.exists_two_places_comap post hpost hG₂)
  have hF : ∀ p, F.toDrawing.MeetsOver A p ↔ b.IsEndPlace (pre.point p) :=
    fun p => (hpre p).trans (hV _)
  have hG : ∀ p, G.toDrawing.MeetsOver A (post.point p) ↔ b.IsSidePlace p :=
    fun p => (hpost p).symm.trans (hV' p)
  have hag : F.toDrawing.AgreesOff G.toDrawing A := .of_same hA hsame
    (fun c' => ⟨pre.crossing.symm (post.crossing.symm c'),
      (hc _).symm.trans (congrArg G.toDrawing.crossingPoint ((congrArg post.crossing
        (pre.crossing.apply_symm_apply _)).trans (post.crossing.apply_symm_apply c')))⟩)
    fun c => ⟨_, hc c⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htr⟩ := id hs
  refine TracksStatic.underlies_saddle hk htr pre b post (Q := A)
    (fun x y => hs.dart_iff (fun k => post.crossing (pre.crossing k)) hc x y)
    hsame hc (fun k l hkl he => ?_) hF hG hFout hGout
  -- a circle away from the band keeps its points
  have hFk : ¬ F.toDrawing.MeetsOver A (.inr k) := fun e => hkl ((hF (.inr k)).1 e)
  have hl : ¬ V'.MeetsOver (π '' A) (.inr l) := fun e => by
    obtain ⟨l', hl', hn⟩ := b.exists_point_of_not_isEndPlace hkl
    exact hn (Sum.inr_injective (he.symm.trans hl') ▸ (hV' _).1 e)
  obtain ⟨l₀, -, hl₀⟩ := hag.circle' k hFk
  have hrange : range (G.link.toPeriodOne.shadow (G.toDrawing.freeCircle (post.circle l)).1) =
      range (F.link.toPeriodOne.shadow (F.toDrawing.freeCircle k).1) := by
    refine hπ.image_injective ?_
    rw [hcirc₁ l hl, ← hcirc₀ k hFk]
    exact (range_comp _ _).trans ((congrArg (Set.image fun x : EuclideanSpace ℝ (Fin 3) =>
      (x 0, x 1)) (hover.range_freeCircle_eq hkl he)).trans (range_comp _ _).symm)
  obtain ⟨u, hu⟩ := hrange.superset ⟨(0 : ℝ), rfl⟩
  obtain ⟨v, hv⟩ := hl₀.subset ⟨(0 : ℝ), rfl⟩
  obtain rfl : post.circle l = l₀ :=
    G.toDrawing.freeCircle.injective (Subtype.ext (G.toDrawing.eq_freeCircle_of_shadow_eq
      (k := l₀) (j := (G.toDrawing.freeCircle (post.circle l)).1) (s := v) (t := u)
      (hu.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) hv).symm)))
  exact hl₀.symm

end Knot

end
