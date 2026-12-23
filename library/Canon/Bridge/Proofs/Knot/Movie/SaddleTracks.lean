import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.StillCrossing

/-!
# The darts of a saddle in slots

A saddle rests over the crossings of both frames, which lie off the square of the saddle, so the
step relates a slot to the same slot of the crossing at its place and to nothing else.

## Main results

* `Knot.IsSaddleStep.restsOver`, `Knot.IsSaddleStep.dart_iff`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The square is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  have h : ∀ i : Fin 2, IsClosed {z : EuclideanSpace ℝ (Fin 2) | |z i| ≤ 1} := fun i =>
    isClosed_le (by fun_prop) continuous_const
  exact (h 0).inter (h 1)

/-- A saddle rests over the crossings of the first frame. -/
theorem IsSaddleStep.restsOver (h : IsSaddleStep F G E s) (k : Fin X.1.numCrossings) :
    Frame.RestsOver E (F.toDrawing.crossingPoint k) := by
  obtain ⟨e, a, τ, γ, -, -, hout, hin, -, -, -⟩ := h
  set Q : Set (ℝ × ℝ) := coordPairL '' (e '' unitSquare)
  have hQ : IsClosed Q := by
    refine (ContinuousLinearEquiv.isClosed_image
      (LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
        (coordPairL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)
        ⟨coordPairL_injective, fun p => ⟨!₂[p.1, p.2], by simp⟩⟩))).2 ?_
    exact (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.isClosed_image.2 isClosed_unitSquare
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ vertCylinder (e '' unitSquare) ↔
      (y 0, y 1) ∈ Q := fun y => by
    rw [show (y 0, y 1) = coordPairL (vertProj y) by simp [vertProj]]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨z, hz, e'⟩ => show vertProj y ∈ _ from
        coordPairL_injective e' ▸ hz⟩
  have hP : F.toDrawing.crossingPoint k ∉ Q := fun hP => by
    set V := F.toDrawing
    have hh : ∀ b, F.link.toPeriodOne.curve (V.strand (k, b)).1 (V.strand (k, b)).2 2 = a :=
      fun b => ((hin 0 (left_mem_Icc.2 zero_le_one) _ ((hmem _).2 (by
        have : F.link.toPeriodOne.shadow (V.strand (k, b)).1 (V.strand (k, b)).2 =
            V.crossingPoint k := by
          cases b
          · exact (V.meets k).symm
          · rfl
        rw [← this] at hP
        exact hP))).1 ((mem_image_zero_iff E _).1 (mem_iUnion.2 ⟨_, _, rfl⟩))).1
    exact (V.higher k).ne ((hh false).trans (hh true).symm)
  filter_upwards [hQ.isOpen_compl.mem_nhds hP] with q hq y hy t ht
  exact hout t ht y fun hm => hq (hy ▸ (hmem y).1 hm)

/-- A saddle relates a slot to the same slot of the crossing at its place, and to no other. -/
theorem IsSaddleStep.dart_iff (h : IsSaddleStep F G E s)
    (fc : Fin X.1.numCrossings → Fin Y.1.numCrossings)
    (hc : ∀ k, G.toDrawing.crossingPoint (fc k) = F.toDrawing.crossingPoint k)
    (x : Fin X.1.numCrossings × Fin 4) (y : Fin Y.1.numCrossings × Fin 4) :
    s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) ↔ y.1 = fc x.1 ∧ y.2 = x.2 := by
  have hrest := h.restsOver
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hdart, -, -, -⟩ := h
  obtain ⟨k, a⟩ := x
  obtain ⟨k', a'⟩ := y
  rw [hdart]
  constructor
  · rintro ⟨hp, hray⟩
    have hk : k' = fc k := by
      refine G.toDrawing.crossingPoint_injective
        (Eq.trans (G.crossingPoint_toDrawing (Y.1.slotDart Y.2 (k', a'))) ?_)
      rw [← hp]
      exact ((hc k).trans (F.crossingPoint_toDrawing (X.1.slotDart X.2 (k, a)))).symm
    subst hk
    exact ⟨rfl, ((hrest k).sameRay_dartDir_iff (hc k) a a').1 hray⟩
  · rintro ⟨rfl : k' = fc k, rfl : a' = a⟩
    refine ⟨coordPairL_injective ?_, ((hrest k).sameRay_dartDir_iff (hc k) _ _).2 rfl⟩
    exact ((F.crossingPoint_toDrawing (X.1.slotDart X.2 (k, a'))).symm.trans
      ((hc k).symm.trans (G.crossingPoint_toDrawing (Y.1.slotDart Y.2 (fc k, a')))))

end Knot

end
