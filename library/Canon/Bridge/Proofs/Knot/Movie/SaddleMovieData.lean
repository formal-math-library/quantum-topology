import Canon.Bridge.Proofs.Knot.Movie.KeptPlaces
import Canon.Bridge.Proofs.Knot.Movie.SaddleMovieRelations

/-!
# The relations of a saddle from its movie

A cobordism moved by a vertical isotopy that is switched on in the middle rests off a region. If
it has a movie of a relabelling, a saddle over a disc inside the moved region and a relabelling,
with the crossings kept, then that movie has the relations of the saddle step.

## Main results

* `Knot.IsSaddleStep.underlies_of_movie`.
-/

noncomputable section

open Set Diagram Canon Canon.LinkHomology
open scoped ContDiff Manifold

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- Curves with the same points after pulling back have shadows that are images of each other. -/
theorem plane_image_range_shadow {P : VerticalIsotopy} {r r' : ℝ} {K K' : Canon.Link}
    {i : Fin K.numComponents} {j : Fin K'.numComponents}
    (h : range ((K.movedBy P.symm r).curve i) = range ((K'.movedBy P.symm r').curve j)) :
    range (K.shadow i) = P.plane r '' (P.symm.plane r' '' range (K'.shadow j)) := by
  have e := congrArg (Set.image fun x : EuclideanSpace ℝ (Fin 3) => P.plane r (x 0, x 1)) h
  rw [← range_comp, ← range_comp] at e
  rw [← range_comp, ← range_comp]
  convert e using 2 <;> funext t
  · exact (P.symm.plane_symm_plane r _).symm.trans
      (congrArg (P.plane r) (P.symm.shadow_toEquiv r _).symm)
  · exact congrArg (P.plane r) (P.symm.shadow_toEquiv r' _).symm

/-- A movie of a saddle over a disc, seen in the coordinates of a vertical isotopy switched on in
the middle, has the relations of the saddle step. -/
theorem IsSaddleStep.underlies_of_movie (hk : s.kind = .saddle) (hs : IsSaddleStep F G E s)
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne} {D : Canon.LinkDiagram}
    {b : D.SaddleBand} {pre : (X.1.toLinkDiagram X.2).Relabelling D}
    {post : (D.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)} {a c : ℝ} {L L' : Canon.Link}
    {V : D.Drawing L} {V' : (D.saddle b).Drawing L'} (ha : 0 < a) (hac : a < c) (hc : c < 1)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt c L')
    (hw₁ : T.IsPlanarIsotopyPiece 0 a F.toDrawing V pre)
    (hw₃ : T.IsPlanarIsotopyPiece c 1 V' G.toDrawing post)
    {P : VerticalIsotopy} {Φ : SpaceTime ≃ SpaceTime} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : Continuous Φ.symm) {σ : ℝ → ℝ} (hσ : ∀ τ x, Φ (x, τ) = (P.toEquiv (σ τ) x, τ))
    (hσ0 : ∀ x, P.toEquiv (σ 0) x = x) (hσ1 : ∀ x, P.toEquiv (σ 1) x = x) (hσac : σ c = σ a)
    {A : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
      (Φ (x, τ) ∈ T.carrier ↔ x ∈ F.link.toPeriodOne.image))
    {centre : ℝ × ℝ} {radius : ℝ} (hover : V.IsSaddleOver V' centre radius)
    (hsub : roundDisc centre radius ⊆ P.plane (σ a) '' A)
    (hpre : ∀ k, V.crossingPoint (pre.crossing k) = P.plane (σ a) (F.toDrawing.crossingPoint k))
    (hpost : ∀ k, V'.crossingPoint k = P.plane (σ a) (G.toDrawing.crossingPoint (post.crossing k)))
    (hoff : ∀ k, F.toDrawing.crossingPoint k ∉ A)
    (hF₂ : ∃ R : Finset ((Fin X.1.numCrossings × Fin 4) ⊕ Fin X.1.loops),
      R.card ≤ 2 ∧ ∀ p, F.toDrawing.MeetsOver A p → ∃ r ∈ R,
        (X.1.toLinkDiagram X.2).SamePlace r p)
    (hG₂ : ∃ R : Finset ((Fin Y.1.numCrossings × Fin 4) ⊕ Fin Y.1.loops),
      R.card ≤ 2 ∧ ∀ p, G.toDrawing.MeetsOver A p → ∃ r ∈ R,
        (Y.1.toLinkDiagram Y.2).SamePlace r p)
    (hFout : ∀ k, ∃ t, F.link.toPeriodOne.shadow (F.loop k).1 t ∉ A)
    (hGout : ∀ l, ∃ t, G.link.toPeriodOne.shadow (G.loop l).1 t ∉ A) :
    DressedStep.Underlies ⟨D, D.saddle b, pre, .saddle D b, post⟩ s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hrestAt : ∀ {a₁ b₁ : ℝ}, a₁ ∈ Icc (0 : ℝ) 1 → b₁ ≤ 1 → ∀ τ ∈ Icc a₁ b₁,
      ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ A →
        (Φ (x, τ) ∈ T.carrier ↔ Φ (x, a₁) ∈ T.carrier) := fun ha₁ hb₁ τ hτ x hx =>
    (hrest τ ⟨ha₁.1.trans hτ.1, hτ.2.trans hb₁⟩ x hx).trans (hrest _ ha₁ x hx).symm
  have hinv : ∀ r, (∀ x, P.toEquiv r x = x) → ∀ v, P.plane r v = v := fun r hr v => by
    simp [VerticalIsotopy.plane, hr]
  have hcp : ∀ {D₀ : Canon.LinkDiagram} {K : Canon.Link} (W : D₀.Drawing K) (r : ℝ) (k v),
      W.crossingPoint k = P.plane r v → (W.movedBy P.symm r).crossingPoint k = v :=
    fun W r k v e => by rw [W.crossingPoint_movedBy, e, P.plane_symm_plane]
  have hcF : ∀ k, (F.toDrawing.movedBy P.symm (σ 0)).crossingPoint k =
      F.toDrawing.crossingPoint k := fun k => hcp _ _ _ _ (hinv _ hσ0 _).symm
  have hcG : ∀ k, (G.toDrawing.movedBy P.symm (σ 1)).crossingPoint k =
      G.toDrawing.crossingPoint k := fun k => hcp _ _ _ _ (hinv _ hσ1 _).symm
  have hcc : ∀ k, V'.crossingPoint k = V.crossingPoint k := fun k =>
    (hover.2.1.1 k (Finset.notMem_empty _)).2.2
  have hFG : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k := fun k => P.plane_injective (σ a)
    ((hpost (pre.crossing k)).symm.trans ((hcc _).trans (hpre k)))
  have hmove₁ : ∀ k, (V.movedBy P.symm (σ a)).crossingPoint (pre.crossing k) =
      (F.toDrawing.movedBy P.symm (σ 0)).crossingPoint k := fun k =>
    (hcp _ _ _ _ (hpre k)).trans (hcF k).symm
  have hmove₃ : ∀ k, (G.toDrawing.movedBy P.symm (σ 1)).crossingPoint (post.crossing k) =
      (V'.movedBy P.symm (σ c)).crossingPoint k := fun k => by
    rw [hcG, hσac, hcp _ _ _ _ (hpost k)]
  have hoff₁ : ∀ k, (F.toDrawing.movedBy P.symm (σ 0)).crossingPoint k ∉ A := fun k => by
    rw [hcF]
    exact hoff k
  have hoff₃ : ∀ k, (V'.movedBy P.symm (σ c)).crossingPoint k ∉ A := fun k => by
    rw [← hmove₃, hcG]
    obtain ⟨k₀, rfl⟩ := pre.crossing.surjective k
    exact fun e => hoff k₀ (by rw [← hFG]; exact e)
  have hA₁ := hrestAt h0 (hac.trans hc).le
  have hA₃ := hrestAt (a₁ := c) (b₁ := 1) ⟨(ha.trans hac).le, hc.le⟩ le_rfl
  have hid : ∀ r, (∀ x, P.toEquiv r x = x) → P.plane r '' A = A := fun r hr => by
    simp [funext (hinv r hr)]
  have hinv' : ∀ r, (∀ x, P.toEquiv r x = x) → ∀ v, P.symm.plane r v = v := fun r hr v => by
    conv_lhs => rw [← hinv r hr v]
    exact P.plane_symm_plane r v
  refine hs.underlies_of_isSaddleOver hk pre b post hA hover (P.plane_injective (σ a)) hsub
    (fun x hx => ?_) hFG (fun p => ?_) (fun p => ?_) (fun k hk' => ?_) (fun l hl => ?_)
    hF₂ hG₂ hFout hGout
  · rw [← hrest 1 h1 x hx, hσ, hσ1]
    exact (Set.ext_iff.1 T.slice_one.1 x)
  · have := hw₁.meetsOver_iff_of_moved hA ha T.slice_zero hL hΦ hΦ' hσ hA₁ hmove₁ hoff₁ p
    rwa [LinkDiagram.Drawing.meetsOver_movedBy_symm, LinkDiagram.Drawing.meetsOver_movedBy_symm,
      hid _ hσ0] at this
  · have := hw₃.meetsOver_iff_of_moved hA hc hL' T.slice_one hΦ hΦ' hσ hA₃ hmove₃ hoff₃ p
    rwa [LinkDiagram.Drawing.meetsOver_movedBy_symm, LinkDiagram.Drawing.meetsOver_movedBy_symm,
      hid _ hσ1, hσac] at this
  · have hk₀ : ¬ (F.toDrawing.movedBy P.symm (σ 0)).MeetsOver A (.inr k) := by
      rw [LinkDiagram.Drawing.meetsOver_movedBy_symm, hid _ hσ0]
      exact hk'
    have := plane_image_range_shadow
      (hw₁.range_eq_of_moved hA ha T.slice_zero hL hΦ' hσ hA₁ hmove₁ hk₀).2
    rw [this, funext (hinv' _ hσ0), image_id']
  · have hl₀ : ¬ (V'.movedBy P.symm (σ c)).MeetsOver A (.inr l) := by
      rw [LinkDiagram.Drawing.meetsOver_movedBy_symm, hσac]
      exact hl
    have := plane_image_range_shadow
      (hw₃.range_eq_of_moved hA hc hL' T.slice_one hΦ' hσ hA₃ hmove₃ hl₀).2.symm
    rw [this, funext (hinv' _ hσ1), image_id', hσac]

end Knot

end
