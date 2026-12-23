import Canon.Bridge.Proofs.Knot.Movie.CircleMovie
import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.Bridge.Proofs.Knot.Movie.SlabEnds

/-!
# Births and deaths of frames as movies

The cobordism of a birth or death step between two frames, cut to the slab, is isotopic relative to
its ends to one with a movie from the drawing of the first frame to that of the second: a birth or
death of one circle and a relabelling that keeps the crossings and the other circles at their
places.

## Main results

* `Knot.IsBirthStep.exists_movie`, `Knot.IsDeathStep.exists_movie`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

open Canon (SpaceTime roundDisc sqDistTo)
open Canon.LinkHomology (MovieStep)

/-- The squared distance of the plane point of a space point, in coordinates. -/
theorem norm_vertProj_sub_sq (x : EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 2)) :
    ‖Diagram.vertProj x - c‖ ^ 2 = sqDistTo (Diagram.coordPairL c) (x 0, x 1) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Diagram.vertProj, sqDistTo]

/-- The vertical cylinder over a closed disc, in coordinates. -/
theorem mem_vertCylinder_closedBall_iff {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 3)) : x ∈ vertCylinder (Metric.closedBall c r) ↔
      (x 0, x 1) ∈ roundDisc (Diagram.coordPairL c) r := by
  rw [Canon.mem_roundDisc_iff, ← norm_vertProj_sub_sq, sq_le_sq₀ (norm_nonneg _) hr]
  simp [vertCylinder, dist_eq_norm]

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- The levels of the cobordism in the slab. -/
theorem mem_toSlab_iff (E : LinkCobordism F.link G.link) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 3)) : (x, t) ∈ E.toSlab.carrier ↔ (x, t) ∈ E.carrier :=
  ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩

/-- The points of the first link are those of the first level. -/
theorem mem_image_zero_iff (E : LinkCobordism F.link G.link) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ F.link.toPeriodOne.image ↔ (x, (0 : ℝ)) ∈ E.carrier := by
  rw [← mem_toSlab_iff E (left_mem_Icc.2 zero_le_one)]
  exact (Set.ext_iff.1 E.toSlab.slice_zero.1 x).symm

/-- The points of the last link are those of the last level. -/
theorem mem_image_one_iff (E : LinkCobordism F.link G.link) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ G.link.toPeriodOne.image ↔ (x, (1 : ℝ)) ∈ E.carrier := by
  rw [← mem_toSlab_iff E (right_mem_Icc.2 zero_le_one)]
  exact (Set.ext_iff.1 E.toSlab.slice_one.1 x).symm

/-- The cobordism of a birth step is isotopic to one with the movie of a birth and a relabelling
that keeps the places. -/
theorem IsBirthStep.exists_movie (hs : IsBirthStep F G E s) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (b : ℝ) (L : Canon.Link)
      (W : (X.1.toLinkDiagram X.2).addCircle.Drawing L)
      (M : (X.1.toLinkDiagram X.2).addCircle.Relabelling (Y.1.toLinkDiagram Y.2)),
      E.toSlab.IsIsotopicRelBoundary T ∧ 0 < b ∧ b < 1 ∧ T.IsSliceAt b L ∧
      (MovieStep.birth _).IsSweptOut T 0 b F.toDrawing W ∧
      (MovieStep.relabel M).IsSweptOut T b 1 W G.toDrawing ∧
      (∀ k : Fin (X.1.toLinkDiagram X.2).numCrossings,
        G.toDrawing.crossingPoint (M.crossing k) = F.toDrawing.crossingPoint k) ∧
      ∀ k : Fin (X.1.toLinkDiagram X.2).numFreeCircles,
        range (G.link.toPeriodOne.curve (G.toDrawing.freeCircle (M.circle
          (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)))).1) =
        range (F.link.toPeriodOne.curve (F.toDrawing.freeCircle k).1) := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have hcyl := mem_vertCylinder_closedBall_iff (c := c) hr.le
  have himg : ∀ x, x ∈ F.link.toPeriodOne.image ↔ x ∈ F.link.carrier := fun x => by
    rw [F.link.image_toPeriodOne]
  refine Canon.LinkCobordism.IsCircleShape.exists_birth (c := Diagram.coordPairL c) (r := r)
    (h := h) (τ := τ) (ρ := ρ) ⟨hr, ⟨hτ0, hτ1⟩, .inl rfl, F.link.toPeriodOne.isClosed_image,
      fun x hx hd => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht ht' => ?_,
      fun t ht ht' => ?_⟩ (fun p hp _ hend => E.eventually_upright_toSlab hp hend)
    F.toDrawing G.toDrawing
  · have h0 := ((hin 0 (left_mem_Icc.2 zero_le_one) x ((hcyl x).2 hd)).1
      ((mem_image_zero_iff E x).1 hx)).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 0 (left_mem_Icc.2 zero_le_one)).1 hτ0]
  · rw [mem_toSlab_iff E ht, himg]
    exact hout t ht x fun hm => hx ((hcyl x).1 hm)
  · rw [mem_toSlab_iff E ht, hin t ht x ((hcyl x).2 hx), norm_vertProj_sub_sq]
  · exact (hρ t ht).2 (by linarith)
  · exact (hρ t ht).1 (by linarith)

/-- The cobordism of a death step is isotopic to one with the movie of a relabelling that keeps
the places and a death. -/
theorem IsDeathStep.exists_movie (hs : IsDeathStep F G E s) :
    ∃ (T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne) (a : ℝ) (L : Canon.Link)
      (W : (Y.1.toLinkDiagram Y.2).addCircle.Drawing L)
      (M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2).addCircle),
      E.toSlab.IsIsotopicRelBoundary T ∧ 0 < a ∧ a < 1 ∧ T.IsSliceAt a L ∧
      (MovieStep.relabel M).IsSweptOut T 0 a F.toDrawing W ∧
      (MovieStep.death _).IsSweptOut T a 1 W G.toDrawing ∧
      (∀ k : Fin (X.1.toLinkDiagram X.2).numCrossings,
        G.toDrawing.crossingPoint (M.crossing k) = F.toDrawing.crossingPoint k) ∧
      ∀ k : Fin (Y.1.toLinkDiagram Y.2).numFreeCircles,
        range (F.link.toPeriodOne.curve (F.toDrawing.freeCircle (M.circle.symm
          (k.castSucc : Fin ((Y.1.toLinkDiagram Y.2).numFreeCircles + 1)))).1) =
        range (G.link.toPeriodOne.curve (G.toDrawing.freeCircle k).1) := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have hcyl := mem_vertCylinder_closedBall_iff (c := c) hr.le
  have h01 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  refine Canon.LinkCobordism.IsCircleShape.exists_death (c := Diagram.coordPairL c) (r := r)
    (h := h) (τ := τ) (ρ := ρ) ⟨hr, ⟨hτ0, hτ1⟩, .inr rfl, G.link.toPeriodOne.isClosed_image,
      fun x hx hd => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht ht' => ?_,
      fun t ht ht' => ?_⟩ (fun p hp _ hend => E.eventually_upright_toSlab hp hend)
    F.toDrawing G.toDrawing
  · have h0 := ((hin 1 h01 x ((hcyl x).2 hd)).1 ((mem_image_one_iff E x).1 hx)).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 1 h01).2 hτ1]
  · have hx' : x ∉ vertCylinder (Metric.closedBall c r) := fun hm => hx ((hcyl x).1 hm)
    rw [mem_toSlab_iff E ht, mem_image_one_iff E, hout t ht x hx', hout 1 h01 x hx']
  · rw [mem_toSlab_iff E ht, hin t ht x ((hcyl x).2 hx), norm_vertProj_sub_sq]
  · exact (hρ t ht).1 (by linarith)
  · exact (hρ t ht).2 (by linarith)

end Knot
