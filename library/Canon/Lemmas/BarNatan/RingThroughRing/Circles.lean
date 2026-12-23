import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.RingThroughRing.Beside
import Canon.Lemmas.BarNatan.RingThroughRing.Cuts
import Canon.Lemmas.BarNatan.RingThroughRing.Inside
import Canon.Lemmas.BarNatan.RingThroughRing.Movie
import Canon.Lemmas.BarNatan.RingThroughRing.Pullback
import Canon.Lemmas.BarNatan.RingThroughRing.Regions

open Set Diagram Knot BarNatan
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []} {F : Frame X.toCode} {l l' : Fin X.arcs.loops}

/-- **An inner circle of a diagram of two circles** has an angle for which its upward rays end at
`1` and its downward rays at `0`. -/
theorem exists_angle_of_isPlaneRecord (hX : X.IsPlaneRecord F) (h0 : X.numCrossings = 0)
    (hne : l ≠ l') (hl : ∀ m, m = l ∨ m = l') (hr : ∀ r, r = X.base none ∨ r ∈ X.sides l) :
    ∃ D : Angle (LinkCobordism.cylinder F.link).carrier, ∀ s, D.Splits s F.link (F.loop l) ∧
      ∀ θ, D.EndsAt 1 (F.link (F.loop l) θ, s) 1 ∧ D.EndsAt (-1) (F.link (F.loop l) θ, s) 0 := by
  obtain ⟨R, -, hR, hb, hfr, -, -, -, -, hin⟩ := exists_sides_of_isPlaneRecord hX h0 hne
  have hF := F.isProjectionOf.1
  refine exists_angle_inside (j := F.loop l')
    (fun h => hne (F.loop.injective (Subtype.ext h)).symm) ?_ hR hb ?_ fun θ => hF _ θ ▸ hin hl hr θ
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    rw [← hF, ← hF] at h
    obtain ⟨-, m, hm⟩ := sameParam_of_eq h0 h
    rw [← sub_add_cancel s t, hm, add_comm]
    simpa using (F.link.periodic (F.loop l')).int_mul m t
  · rw [← range_comp]
    exact hfr.trans_eq (congrArg range (funext (hF _)))

/-- A movie begins at a level of the surface. -/
theorem IsShownIn.isLevel {Y : OrientedTangleDiagram []} {m : BarNatan.Movie X Y}
    {G : Frame Y.toCode} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {s₀ s₁ : ℝ}
    (h : IsShownIn m F G C s₀ s₁) : IsLevel C s₀ F.link := by
  obtain ⟨-, S, -, -, hC⟩ := h
  intro x
  have h1 := hC 0 (left_mem_Icc.2 zero_le_one) x
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  rw [zero_mul, add_zero] at h1
  exact h1.trans ((hb 0 hε).1 x)

/-- Beside the other circle of a diagram of two circles, the rays may go down instead of up. -/
theorem Angle.Holds.neg {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {D : Angle C} {s k : ℝ}
    (h : D.Holds 1 k s F (Sum.inr l)) (hs : IsLevel C s F.link) (hX : X.IsPlaneRecord F)
    (h0 : X.numCrossings = 0) (hne : l ≠ l') (hl : ∀ m, m = l ∨ m = l')
    (hb : X.base none ∈ X.sides l) : D.Holds (-1) k s F (Sum.inr l) := by
  obtain ⟨-, U, -, -, -, hU, hub, hl', hin, -⟩ := exists_sides_of_isPlaneRecord hX h0 hne
  have hF := F.isProjectionOf.1
  refine ⟨h.splits, isHighest_of_isEmpty F h0 _ _, fun θ => ?_⟩
  refine (h.splits.endsAt_iff_neg hs hU hub (fun j hj θ => ?_) (hF _ θ ▸ hin hb θ)).1 (h.endsAt θ)
  rw [← hF, (eq_loop_or h0 hl j).resolve_left hj]
  exact hl' θ

end AdditionalLemmas

end
