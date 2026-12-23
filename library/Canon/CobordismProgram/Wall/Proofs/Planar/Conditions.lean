import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine
import Canon.CobordismProgram.Strata.Proofs.Generic.WallThinning
import Canon.CobordismProgram.Wall.Proofs.Slices.Condition

/-!
# Framed surfaces with a wall and their planar wall points

In dimension two a frame has at each point the values `a` and `b` of the two times and `d` of the
first coordinate of `ℝ^∞`.  A framed surface with a wall has `0 < d` at the second vector along
the wall and crosses it transversally inside the cuts: a cut in the first direction avoids the
wall, one in the second meets it only where `b` changes along it.  At a point of the wall the
frame is planar when `det (a, b)` is positive, and it is good when either `b` is positive at the
second vector or `b` at the first vector has the sign of `b` along the wall.

## Main definitions

* `CobordismProgram.Walls.Planar.wallInward`, `wallCrossing i`, `timesPositive`, `wallGood`: the
  conditions at the points.
* `CobordismProgram.Walls.Planar.planeWallSide`: the framed surfaces with a wall.
* `CobordismProgram.Walls.Planar.planarSide`: those good and planar at their points of the wall.

## Main results

* `CobordismProgram.Walls.Planar.surjectsOntoWallTimesFrom_one_iff`.
* `CobordismProgram.Walls.Planar.isWallTransverse_of_planeWallSide`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow (Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty IsAlikeAt)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side IsAdmissible sideSub)
open CobordismProgram.Strata (SurjectsOntoWallTimesFrom IsWallTransverse)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a}

/-- The frame at a point. -/
abbrev frame (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total) :
    Fin 2 → Ambient 2 :=
  Opens.value σ p

/-- The determinant of the two times in a frame. -/
def timesDet (w : Fin 2 → Ambient 2) : ℝ := (w 0).2 0 * (w 1).2 1 - (w 1).2 0 * (w 0).2 1

/-- The last time along the combination of a frame which keeps the first coordinate of `ℝ^∞`. -/
def wallSlope (w : Fin 2 → Ambient 2) : ℝ :=
  wallDiff w 1 * lastTimes w 0 - wallDiff w 0 * lastTimes w 1

/-- The last time is positive at the second vector, or has at the first one the sign it has along
the wall. -/
def IsGoodFrame (w : Fin 2 → Ambient 2) : Prop :=
  0 < lastTimes w 1 ∨ 0 < lastTimes w 0 * wallSlope w

/-- The frame is continuous along a family. -/
theorem continuous_frame (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) :
    Continuous (frame σ) :=
  (σ.str : TangentField _ σ.family.total).continuous_value

/-- The frame spans the vertical tangents. -/
theorem span_frame (p : σ.family.total) :
    Submodule.span ℝ (range (frame σ p)) = verticalTangent σ.family.total p.1 := by
  have h : (frameType 2 2).IsAdmissible (verticalTangent σ.family.total p.1) (frame σ p) :=
    (σ.str : TangentField _ σ.family.total).isAdmissible p
  obtain ⟨hd, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 h.2))
    ((finrank_span_eq_card h.1).trans ((Fintype.card_fin 2).trans hd.symm))

/-- The tangent vectors are the combinations of the frame. -/
theorem mem_verticalTangent_iff (p : σ.family.total) {v : Ambient 2} :
    v ∈ verticalTangent σ.family.total p.1 ↔
      ∃ α β : ℝ, α • frame σ p 0 + β • frame σ p 1 = v := by
  rw [← span_frame, Submodule.mem_span_range_iff_exists_fun]
  simp only [Fin.sum_univ_two]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, hc⟩, fun ⟨α, β, h⟩ ↦ ⟨![α, β], h⟩⟩

/-- On a surface the wall and both times are never jointly regular. -/
theorem not_surjectsOntoWallTimesFrom_zero (p : σ.family.total) :
    ¬SurjectsOntoWallTimesFrom (verticalTangent σ.family.total p.1) 0 := fun h ↦ by
  obtain ⟨u, hu, hu₀, hu₁⟩ := h 1 0
  obtain ⟨s, hs, hs₀, hs₁⟩ := h 0 ![1, 0]
  obtain ⟨t, ht, ht₀, ht₁⟩ := h 0 ![0, 1]
  obtain ⟨hd, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  have hli : LinearIndependent ℝ
      (![⟨u, hu⟩, ⟨s, hs⟩, ⟨t, ht⟩] : Fin 3 → verticalTangent σ.family.total p.1) := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have hc' : c 0 • u + c 1 • s + c 2 • t = 0 := by
      simpa [Fin.sum_univ_three] using congrArg Subtype.val hc
    have e₀ := congrArg (fun v : Ambient 2 ↦ v.1 0) hc'
    have e₁ := congrArg (fun v : Ambient 2 ↦ v.2 0) hc'
    have e₂ := congrArg (fun v : Ambient 2 ↦ v.2 1) hc'
    simp [hu₀, hs₀, ht₀, hu₁ _ (Fin.zero_le _), hs₁ _ (Fin.zero_le _),
      ht₁ _ (Fin.zero_le _)] at e₀ e₁ e₂
    intro i
    fin_cases i <;> assumption
  have := hli.fintype_card_le_finrank
  rw [hd, Fintype.card_fin] at this
  omega

/-- The wall and the last time are jointly regular where the last time changes along the wall. -/
theorem surjectsOntoWallTimesFrom_one_iff (p : σ.family.total) :
    SurjectsOntoWallTimesFrom (verticalTangent σ.family.total p.1) 1 ↔
      wallSlope (frame σ p) ≠ 0 := by
  set w := frame σ p
  refine ⟨fun h h0 ↦ ?_, fun h c t ↦ ?_⟩
  · obtain ⟨u, hu, hu₀, hu₁⟩ := h 1 0
    obtain ⟨v, hv, hv₀, hv₁⟩ := h 0 1
    obtain ⟨α, β, rfl⟩ := (mem_verticalTangent_iff p).1 hu
    obtain ⟨γ, δ, rfl⟩ := (mem_verticalTangent_iff p).1 hv
    have hu₁' := hu₁ 1 le_rfl
    have hv₁' := hv₁ 1 le_rfl
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Prod.snd_add, Prod.smul_snd, Pi.zero_apply, Pi.one_apply] at hu₀ hv₀ hu₁' hv₁'
    change (w 1).1 0 * (w 0).2 1 - (w 0).1 0 * (w 1).2 1 = 0 at h0
    have key : (1 : ℝ) = 0 := by
      linear_combination (-(γ * (w 0).2 1 + δ * (w 1).2 1)) * hu₀ - hv₁' +
        (γ * (w 0).1 0 + δ * (w 1).1 0) * hu₁' + (γ * β - α * δ) * h0
    exact one_ne_zero key
  · refine ⟨((t 1 * (w 1).1 0 - c * (w 1).2 1) / wallSlope w) • w 0 +
      ((c * (w 0).2 1 - t 1 * (w 0).1 0) / wallSlope w) • w 1,
      (mem_verticalTangent_iff p).2 ⟨_, _, rfl⟩, ?_, fun j hj ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      simp only [wallSlope, wallDiff, wallCoord, lastTimes, show Fin.last 1 = 1 from rfl]
      ring
    · obtain rfl : j = 1 := by
        apply le_antisymm _ hj
        fin_cases j <;> decide
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      simp only [wallSlope, wallDiff, wallCoord, lastTimes, show Fin.last 1 = 1 from rfl]
      ring

/-- Along the wall the second vector points into the positive side. -/
def wallInward : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → 0 < wallDiff (frame σ p) 1

/-- The times from a direction on are jointly regular with the wall at its points. -/
def wallCrossing (i : Fin 2) : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 →
    SurjectsOntoWallTimesFrom (verticalTangent σ.family.total p.1) i

/-- The two times have positive determinant. -/
def timesPositive : PointProperty (frameType 2 2) := fun _ _ _ σ p ↦ 0 < timesDet (frame σ p)

/-- Along the wall the frame is good. -/
def wallGood : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → IsGoodFrame (frame σ p)

/-- A condition on the frames at the points of the wall that is open is one at the points. -/
theorem isPointProperty_onWall {C : Set (Fin 2 → Ambient 2)} (hC : IsOpen C) :
    IsPointProperty (D := frameType 2 2) fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → frame σ p ∈ C where
  congr h := by simp only [frame, Excision.value_eq_of_isAlikeAt h, h.fst_eq]
  isOpen σ := by
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (hC.preimage (continuous_frame σ))

/-- The first coordinate of `ℝ^∞` at a vector of a frame is continuous in the frame. -/
theorem continuous_wallDiff (j : Fin 2) : Continuous fun w : Fin 2 → Ambient 2 ↦ wallDiff w j :=
  (continuous_apply 0).comp (continuous_apply j).fst

/-- The last time at a vector of a frame is continuous in the frame. -/
theorem continuous_lastTimes (j : Fin 2) :
    Continuous fun w : Fin 2 → Ambient 2 ↦ lastTimes w j :=
  (continuous_apply (Fin.last 1)).comp (continuous_apply j).snd

/-- The slope along the wall is continuous in the frame. -/
theorem continuous_wallSlope : Continuous wallSlope :=
  ((continuous_wallDiff 1).mul (continuous_lastTimes 0)).sub
    ((continuous_wallDiff 0).mul (continuous_lastTimes 1))

/-- The determinant of the times is continuous in the frame. -/
theorem continuous_timesDet : Continuous timesDet := by
  unfold timesDet
  fun_prop

/-- Pointing into the positive side is a condition at the points. -/
theorem isPointProperty_wallInward : IsPointProperty wallInward :=
  isPointProperty_onWall (isOpen_lt continuous_const (continuous_wallDiff 1))

/-- Being good along the wall is a condition at the points. -/
theorem isPointProperty_wallGood : IsPointProperty wallGood :=
  isPointProperty_onWall ((isOpen_lt continuous_const (continuous_lastTimes 1)).union
    (isOpen_lt continuous_const ((continuous_lastTimes 0).mul continuous_wallSlope)))

/-- Positive determinant of the times is a condition at the points. -/
theorem isPointProperty_timesPositive : IsPointProperty timesPositive where
  congr h := by simp only [timesPositive, frame, Excision.value_eq_of_isAlikeAt h]
  isOpen σ := isOpen_lt continuous_const (continuous_timesDet.comp (continuous_frame σ))

/-- Crossing the wall inside the cuts is a condition at the points. -/
theorem isPointProperty_wallCrossing (i : Fin 2) : IsPointProperty (wallCrossing i) where
  congr h := by
    simp only [wallCrossing, Strata.verticalTangent_eq_of_isAlikeAt h, h.fst_eq]
  isOpen σ := by
    simp only [wallCrossing, imp_iff_not_or, Set.ofPred_or]
    refine (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union ?_
    fin_cases i
    · simp [not_surjectsOntoWallTimesFrom_zero]
    · simp only [Fin.mk_one, surjectsOntoWallTimesFrom_one_iff]
      exact isOpen_ne_fun (continuous_wallSlope.comp (continuous_frame σ)) continuous_const

/-- **The framed surfaces with a wall**: the second vector points into the positive side along
the wall and the cuts cross it. -/
def planeWallSide : Side (frameType 2 2) where
  everywhere := wallInward
  overCut := wallCrossing
  isPointProperty_everywhere := isPointProperty_wallInward
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- A side condition of surfaces with a wall with a further condition at the points of the
wall. -/
def wallPlanar : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → timesPositive σ p ∧ IsGoodFrame (frame σ p)

/-- Planarity along the wall is a condition at the points. -/
theorem isPointProperty_wallPlanar : IsPointProperty wallPlanar :=
  isPointProperty_onWall ((isOpen_lt continuous_const continuous_timesDet).inter
    ((isOpen_lt continuous_const (continuous_lastTimes 1)).union
      (isOpen_lt continuous_const ((continuous_lastTimes 0).mul continuous_wallSlope))))

/-- **The framed surfaces with a planar wall**: good and planar at the points of the wall. -/
def planarSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p := wallInward σ p ∧ wallPlanar σ p
  overCut := wallCrossing
  isPointProperty_everywhere :=
    { congr := fun h ↦
        and_congr (isPointProperty_wallInward.congr h) (isPointProperty_wallPlanar.congr h)
      isOpen := fun σ ↦ (isPointProperty_wallInward.isOpen σ).inter
        (isPointProperty_wallPlanar.isOpen σ) }
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- The surfaces with a planar wall are surfaces with a wall. -/
theorem sideSub_planarSide_le : sideSub planarSide ≤ sideSub planeWallSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ (h.1 p).1, h.2⟩

/-- The framed surfaces with a wall cross it transversally, also inside the cuts. -/
theorem isWallTransverse_of_planeWallSide (h : IsAdmissible planeWallSide σ) :
    IsWallTransverse σ.family where
  exists_ne p hp h0 :=
    ⟨frame σ ⟨p, hp⟩ 1, span_frame (⟨p, hp⟩ : σ.family.total) ▸
      Submodule.subset_span (mem_range_self 1), (h.1 ⟨p, hp⟩ h0).ne'⟩
  exists_ne_of_mem p hp h0 i j hij := by
    obtain ⟨v, hv, hv₀, hvt⟩ := h.2 i j ⟨p, hp⟩ hij h0 1 0
    exact ⟨v, hv, by simp [hv₀], fun i' hi' ↦ by simpa using hvt i' hi'⟩

end CobordismProgram.Walls.Planar
