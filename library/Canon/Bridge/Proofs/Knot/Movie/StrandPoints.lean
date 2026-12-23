import Canon.Bridge.Proofs.Knot.Movie.CircleTracks

/-!
# The strands of a frame in its drawing

The strand of a frame along a dart consists, away from the crossings, of the plane points of the
edge at the slot of the dart in the drawing of the frame.

## Main results

* `Knot.Frame.exists_liesOn_of_mem_strand`, `Knot.Frame.exists_mem_strand_of_liesOn`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Diagram

namespace Knot.Frame

variable {X : Σ P : PD, P.Orientation} (F : Frame X)

/-- A slot is outgoing exactly when its dart is. -/
theorem out_slotDart_iff (y : Fin X.1.numCrossings × Fin 4) :
    X.2.out (X.1.slotDart X.2 y) = true ↔
      y.2 = (X.1.toLinkDiagram X.2).outSlot y.1 (decide (y.2 = 1 ∨ y.2 = 3)) := by
  rw [PD.out_slotDart]
  obtain ⟨c, s⟩ := y
  simp only [Canon.LinkDiagram.outSlot, PD.toLinkDiagram_isPositive]
  have key : ∀ (b : Bool) (s : Fin 4), ![false, b, true, !b] s = true ↔
      s = if decide (s = 1 ∨ s = 3) = true then if b = true then 1 else 3 else 2 := by decide
  exact key _ s

/-- The component of the branch at a slot is that of its dart. -/
theorem comp_slotDart (y : Fin X.1.numCrossings × Fin 4) :
    F.comp (X.1.slotDart X.2 y) =
      (F.toDrawing.strand (y.1, decide (y.2 = 1 ∨ y.2 = 3))).1 := by
  have h := F.strand_fst (X.1.slotDart X.2 y)
  rw [PD.isOver_slotDart, PD.slotDart_fst] at h
  exact h.symm

/-- The point of the plane at a distance along a slot is the point of the drawing at that
distance. -/
theorem coordPairL_diagram_along (y : Fin X.1.numCrossings × Fin 4) (δ : ℝ) :
    coordPairL (F.diagram (F.comp (X.1.slotDart X.2 y))
        (F.par (X.1.slotDart X.2 y) +
          if X.2.out (X.1.slotDart X.2 y) = true then 2 * π * δ else -(2 * π * δ))) =
      F.link.toPeriodOne.shadow (F.toDrawing.strand (y.1, decide (y.2 = 1 ∨ y.2 = 3))).1
        ((F.toDrawing.strand (y.1, decide (y.2 = 1 ∨ y.2 = 3))).2 +
          (if y.2 = (X.1.toLinkDiagram X.2).outSlot y.1 (decide (y.2 = 1 ∨ y.2 = 3))
            then 1 else -1) * δ) := by
  have h := F.sameParam_strand (X.1.slotDart X.2 y)
  rw [PD.isOver_slotDart, PD.slotDart_fst] at h
  obtain ⟨h₁, k, hk⟩ := h
  refine (congrArg coordPairL ?_).trans (F.shadow_eq _ _).symm
  refine F.diagram.apply_eq_of_sameParam ⟨h₁.symm, -k, ?_⟩
  by_cases ho : X.2.out (X.1.slotDart X.2 y) = true
  · rw [if_pos ho, if_pos ((out_slotDart_iff y).1 ho)]
    push_cast
    linarith
  · rw [if_neg ho, if_neg (fun e => ho ((out_slotDart_iff y).2 e))]
    push_cast
    linarith

/-- A point of the strand along a dart that is no crossing lies on the edge at its slot. -/
theorem exists_liesOn_of_mem_strand {y : Fin X.1.numCrossings × Fin 4}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ F.strand (X.1.slotDart X.2 y))
    (hc : z ∉ F.diagram.crossings) :
    ∃ q, F.toDrawing.LiesOn (.inl y) q ∧ F.link.toPeriodOne.shadow q.1 q.2 = coordPairL z := by
  obtain ⟨θ, hθ, rfl, hclear⟩ := hz
  set d := X.1.slotDart X.2 y
  set w := F.toDrawing.strand (y.1, decide (y.2 = 1 ∨ y.2 = 3))
  set dir : ℝ := if y.2 = (X.1.toLinkDiagram X.2).outSlot y.1 (decide (y.2 = 1 ∨ y.2 = 3))
    then 1 else -1
  have hpos : 0 < θ := hθ.lt_of_ne fun e => hc (by
    subst e
    have hd : F.dartPoint d ∈ F.diagram.crossings := by
      have hdp := (Diagram.isDoublePoint_toPeriodOne_iff F.isProjectionOf w.1 w.2).1
        ((F.toDrawing.mem_range w).1 ⟨(y.1, _), rfl⟩).2
      refine (congrArg (· ∈ F.diagram.crossings) (coordPairL_injective ?_ :)).mp hdp
      refine (F.shadow_eq _ _).symm.trans ?_
      have := F.coordPairL_diagram_along y 0
      simp only [mul_zero, neg_zero, ite_self, add_zero] at this
      exact this.symm
    simpa [dartPoint] using hd)
  have hrun : ∀ ε : ℝ, coordPairL (F.diagram (F.comp d)
      (F.par d + if X.2.out d = true then ε else -ε)) =
        F.link.toPeriodOne.shadow w.1 (w.2 + dir * (ε / (2 * π))) := fun ε => by
    have := F.coordPairL_diagram_along y (ε / (2 * π))
    rwa [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at this
  refine ⟨(w.1, w.2 + dir * (θ / (2 * π))), ⟨rfl, θ / (2 * π), div_pos hpos (by positivity),
    ⟨0, by simp [dir, w]⟩, fun ε hε hd => ?_⟩, (hrun θ).symm⟩
  change F.link.toPeriodOne.IsDoublePoint (w.1, w.2 + dir * ε) at hd
  replace hd := (Diagram.isDoublePoint_toPeriodOne_iff F.isProjectionOf _ _).1 hd
  have he : F.diagram w.1 (2 * π * (w.2 + dir * ε)) = F.diagram (F.comp d)
      (F.par d + if X.2.out d = true then 2 * π * ε else -(2 * π * ε)) := by
    refine coordPairL_injective ((F.shadow_eq _ _).symm.trans ?_)
    rw [hrun, mul_div_cancel_left₀ _ (by positivity)]
  rw [he] at hd
  have hle : 2 * π * ε ≤ θ := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · exact hclear _ ⟨mul_pos (by positivity) hε.1, hlt⟩ hd
  · rw [heq] at hd
    exact hc hd

/-- A point of the edge at a slot is on the strand along its dart. -/
theorem exists_mem_strand_of_liesOn {y : Fin X.1.numCrossings × Fin 4}
    {q : Fin F.link.toPeriodOne.numComponents × ℝ} (hq : F.toDrawing.LiesOn (.inl y) q) :
    ∃ z ∈ F.strand (X.1.slotDart X.2 y),
      coordPairL z = F.link.toPeriodOne.shadow q.1 q.2 := by
  obtain ⟨h₁, δ, hδ, ⟨k, hk⟩, hclear⟩ := hq
  refine ⟨_, ⟨2 * π * δ, by positivity, rfl, fun θ hθ hd => ?_⟩, ?_⟩
  · have hε : θ / (2 * π) ∈ Ioc 0 δ := ⟨div_pos hθ.1 (by positivity), by
      rw [div_le_iff₀ (by positivity)]; linarith [hθ.2]⟩
    refine hclear _ hε ?_
    rw [h₁]
    refine (Diagram.isDoublePoint_toPeriodOne_iff F.isProjectionOf _ _).2 ?_
    convert hd using 1
    refine coordPairL_injective ((F.shadow_eq _ _).symm.trans ?_)
    have := F.coordPairL_diagram_along y (θ / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at this
    exact this.symm
  · rw [F.coordPairL_diagram_along y δ, h₁, hk]
    exact (Canon.Link.shadow_add_int _ _ _ k).symm

end Knot.Frame

end
