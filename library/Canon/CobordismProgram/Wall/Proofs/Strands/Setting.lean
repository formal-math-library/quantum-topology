import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.CobordismProgram.Wall.Proofs.Strands.Velocity

/-!
# Strands: framed curves with a wall whose time increases along the frame

The framed curves with a wall of dimension one are covered by two regions: off the wall, and the
time increasing along the frame.  In the second region a curve is a union of strands, each
crossing the wall at most once and then upwards, away from the cuts.

## Main definitions

* `CobordismProgram.Strands.increasingInTime`: the time increases along the frame.
* `CobordismProgram.Strands.IsStrandFamily σ`, `strandSub`: the families of strands.

## Main results

* `CobordismProgram.Strands.mem_strandSub_iff`.
* `CobordismProgram.Strands.isLocal_strandRegions`: excision for strands and the part off the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismProgram.Strata (positiveSide)
open CobordismProgram.Excision (offWall lineWallSide sideSub)

noncomputable section

namespace CobordismProgram.Strands

open CobordismLow

/-- The time increases along the frame. -/
def increasingInTime : PointProperty (frameType 1 1) :=
  fun _ _ _ σ p ↦ 0 < (frameVec σ p).2 0

/-- Increasing in time is a condition at the points. -/
theorem isPointProperty_increasingInTime : IsPointProperty increasingInTime where
  congr h := by simp only [increasingInTime, frameVec, Excision.value_eq_of_isAlikeAt h]
  isOpen σ := isOpen_lt continuous_const
    (((continuous_apply 0).comp continuous_snd).comp (Excision.continuous_frame σ))

/-- A family of strands: the time increases along the frame, which points into the positive side
along the wall, and the cuts avoid the wall. -/
structure IsStrandFamily {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) : Prop where
  /-- The time increases along the frame. -/
  increasing : ∀ p : σ.family.total, 0 < (frameVec σ p).2 0
  /-- The frame points into the positive side along the wall. -/
  inward : ∀ p : σ.family.total, p.1.1.1 0 = 0 → 0 < (frameVec σ p).1 0
  /-- The cuts avoid the wall. -/
  offCuts : ∀ (y : Fin (k 0 + 1)) (p : σ.family.total),
    p.1.1.2 0 ∈ Icc ((σ.family.intervals 0).lo y p.1.2) ((σ.family.intervals 0).hi y p.1.2) →
      p.1.1.1 0 ≠ 0

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}

/-- Where the time increases along the frame it is nowhere critical. -/
theorem isMoving_of_increasing (h : ∀ p : σ.family.total, 0 < (frameVec σ p).2 0) :
    IsMoving σ.family.total := fun p hp ↦
  ⟨_, Excision.frame_mem_verticalTangent σ ⟨p, hp⟩, (h ⟨p, hp⟩).ne'⟩

/-- The families of strands, as a subdiagram. -/
def strandSub : Local.Sub (Opens.fieldBord (frameType 1 1)) :=
  Local.Sub.inter (pointSub isPointProperty_increasingInTime)
    (sideSub (positiveSide lineWallSide))

/-- A family with the conditions of a strand family, as a member. -/
theorem isStrandFamily_iff : IsStrandFamily σ ↔
    (∀ p, increasingInTime σ p) ∧ Excision.IsAdmissible (positiveSide lineWallSide) σ := by
  refine ⟨fun h ↦ ⟨h.increasing, fun p ↦ ⟨h.inward p, fun h0 ↦
      ⟨_, Excision.frame_mem_verticalTangent σ p, h.inward p h0, ?_⟩⟩, fun i y p hp ↦ ?_⟩,
    fun h ↦ ⟨h.1, fun p ↦ (h.2.1 p).1, fun y p ↦ h.2.2 0 y p⟩⟩
  · rw [zero_mul, add_zero]
    exact h.increasing p
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact h.offCuts y p hp

/-- The members of the subdiagram are the families of strands. -/
theorem mem_strandSub_iff {d : Local.Index 1} {L : SimplexCategoryᵒᵖ}
    {x : ((Opens.fieldBord (frameType 1 1)).obj d).obj L} :
    strandSub.Mem x ↔
      IsStrandFamily (x : StructuredFamily (fieldStructure (frameType 1 1)) _ _ _) :=
  isStrandFamily_iff.symm

/-- At a point of the wall with positivity the time increases along the frame. -/
theorem offWall_or_increasingInTime (p : σ.family.total)
    (h : (positiveSide lineWallSide).everywhere σ p) :
    offWall _ σ p ∨ increasingInTime σ p := by
  rcases Excision.offWall_or_movingInTime σ p h with h' | h'
  · exact Or.inl h'
  refine or_iff_not_imp_left.2 fun h0 ↦ ?_
  rw [offWall, not_not] at h0
  obtain ⟨w, hw, hw0, hwt⟩ := h.2 h0
  rw [zero_mul, add_zero] at hwt
  obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  have hv0 : 0 < (frameVec σ p).1 0 := h.1 h0
  have hW : Submodule.span ℝ {frameVec σ p} = verticalTangent σ.family.total p.1 := by
    refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
      (Excision.frame_mem_verticalTangent σ p)) ?_
    rw [finrank_span_singleton fun e ↦ hv0.ne' (show (frameVec σ p).1 0 = 0 by rw [e]; rfl), hrank]
  rw [← hW, Submodule.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  have hr : 0 < r := pos_of_mul_pos_left hw0 hv0.le
  exact pos_of_mul_pos_right hwt hr.le

/-- **Excision for strands.** The families off the wall and the families of strands include
locally in the framed curves with a positive wall. -/
theorem isLocal_strandRegions :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right
      (Local.Sub.union (pointSub (Excision.isPointProperty_offWall (frameType 1 1)))
        (pointSub isPointProperty_increasingInTime))
      (sideSub (positiveSide lineWallSide)))) :=
  Excision.isLocal_union_le_sideSub _ _ (fun _ p h ↦ offWall_or_increasingInTime p h)
    fun {d} y hy lo hi hlo hhi hth ↦ by
      have hsub : Subsingleton (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
        inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
      let y' : StructuredFamily (fieldStructure (frameType 1 1)) _ _ ⦋0⦌ := y
      subst hlo hhi
      refine Excision.IsThinFor.of_finite hth fun i ↦
        (Excision.finite_setOf_wall y'.family (stdSimplex.vertex 0)
          (Tower.isCompact_memberOver y'.family _ (Tower.halfScale 0)
          fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num) fun p hp h0 ↦
            ⟨_, Excision.frame_mem_verticalTangent y' ⟨p, hp⟩,
              ((hy.1 ⟨p, hp⟩).1 h0).ne'⟩).subset ?_
      rintro e ⟨he, he', hne⟩
      exact ⟨he, not_not.1 hne⟩

end CobordismProgram.Strands
