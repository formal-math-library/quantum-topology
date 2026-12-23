import Canon.CobordismProgram.Strata.Proofs.Excision.WallRegions
import Canon.CobordismProgram.Wall.Proofs.Planar.Conditions
import Canon.CobordismProgram.Wall.Proofs.Planar.Single

/-!
# Planar walls: excision by the part off the wall and the planar part

At a point of a planar wall the times have positive determinant and their last values `b` avoid
the closed downward ray.  So the part off the wall and the planar part, where both hold everywhere
and the frame is good along the wall, cover the surfaces with a planar wall, and the families
inside one of them include locally.  In the planar part the times are submersions.

## Main definitions

* `CobordismProgram.Walls.Planar.planarRegion`: the planar part.
* `CobordismProgram.Walls.Planar.planarRegionSide`: surfaces with a planar wall inside it.

## Main results

* `CobordismProgram.Walls.Planar.isLocal_planarRegions`: excision by the two regions.
* `CobordismProgram.Walls.Planar.sideSub_planarRegionSide`.
* `CobordismProgram.Walls.Planar.exists_mem_verticalTangent_of_timesPositive`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side sideSub offWall isPointProperty_offWall)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- The last times of a frame avoid the closed downward ray. -/
def IsUpperFrame (w : Fin 2 → Ambient 2) : Prop := lastTimes w 0 ≠ 0 ∨ 0 < lastTimes w 1

/-- A good frame avoids the downward ray. -/
theorem IsGoodFrame.isUpperFrame {w : Fin 2 → Ambient 2} (h : IsGoodFrame w) : IsUpperFrame w :=
  h.symm.imp (fun h h0 ↦ by simp [h0] at h) id

/-- The last times avoid the downward ray. -/
def timesUpper : PointProperty (frameType 2 2) := fun _ _ _ σ p ↦ IsUpperFrame (frame σ p)

/-- Avoiding the downward ray is a condition at the points. -/
theorem isPointProperty_timesUpper : IsPointProperty timesUpper where
  congr h := by simp only [timesUpper, frame, Excision.value_eq_of_isAlikeAt h]
  isOpen σ := ((isOpen_ne_fun (continuous_lastTimes 0) continuous_const).union
    (isOpen_lt continuous_const (continuous_lastTimes 1))).preimage (continuous_frame σ)

/-- The planar part: positive determinant of the times, last times off the downward ray and good
frames along the wall. -/
def planarRegion : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ timesPositive σ p ∧ timesUpper σ p ∧ wallGood σ p

/-- Being in the planar part is a condition at the points. -/
theorem isPointProperty_planarRegion : IsPointProperty planarRegion where
  congr h := and_congr (isPointProperty_timesPositive.congr h)
    (and_congr (isPointProperty_timesUpper.congr h) (isPointProperty_wallGood.congr h))
  isOpen σ := (isPointProperty_timesPositive.isOpen σ).inter
    ((isPointProperty_timesUpper.isOpen σ).inter (isPointProperty_wallGood.isOpen σ))

/-- A planar point of the wall is in the planar part. -/
theorem offWall_or_planarRegion {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total)
    (h : planarSide.everywhere σ p) : offWall _ σ p ∨ planarRegion σ p :=
  or_iff_not_imp_left.2 fun h0 ↦
    ⟨(h.2 (not_not.1 h0)).1, (h.2 (not_not.1 h0)).2.isUpperFrame, fun _ ↦ (h.2 (not_not.1 h0)).2⟩

/-- **Excision of planar walls.** The surfaces with a planar wall off the wall or in the planar
part include locally in all surfaces with a planar wall. -/
theorem isLocal_planarRegions :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right
      (Local.Sub.union (pointSub (isPointProperty_offWall (frameType 2 2)))
        (pointSub isPointProperty_planarRegion))
      (sideSub planarSide))) :=
  Excision.isLocal_union_le_sideSub_of_wallThin _ _
    (fun y p h ↦ offWall_or_planarRegion y p h) fun _ _ _ _ h ↦ h

/-- **The surfaces with a planar wall in the planar part**, as a side condition. -/
def planarRegionSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p := planarSide.everywhere σ p ∧ planarRegion σ p
  overCut := wallCrossing
  isPointProperty_everywhere :=
    { congr := fun h ↦ and_congr (planarSide.isPointProperty_everywhere.congr h)
        (isPointProperty_planarRegion.congr h)
      isOpen := fun σ ↦ (planarSide.isPointProperty_everywhere.isOpen σ).inter
        (isPointProperty_planarRegion.isOpen σ) }
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- They are the surfaces with a planar wall all of whose points are in the planar part. -/
theorem sideSub_planarRegionSide : sideSub planarRegionSide =
    Local.Sub.inter (pointSub isPointProperty_planarRegion) (sideSub planarSide) :=
  Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun p ↦ (h.1 p).2, fun p ↦ (h.1 p).1, h.2⟩,
    fun h ↦ ⟨fun p ↦ ⟨h.2.1 p, h.1 p⟩, h.2.2⟩⟩

/-- Where the determinant of the times is positive the times are onto on the tangent plane. -/
theorem exists_mem_verticalTangent_of_timesPositive {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total)
    (h : timesPositive σ p) (t : Fin 2 → ℝ) :
    ∃ v ∈ verticalTangent σ.family.total p.1, v.2 = t := by
  set w := frame σ p
  refine ⟨((t 0 * (w 1).2 1 - t 1 * (w 1).2 0) / timesDet w) • w 0 +
    ((t 1 * (w 0).2 0 - t 0 * (w 0).2 1) / timesDet w) • w 1,
    (mem_verticalTangent_iff p).2 ⟨_, _, rfl⟩, ?_⟩
  have hd : timesDet w ≠ 0 := h.ne'
  ext j
  fin_cases j <;>
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one] <;> field_simp <;> simp only [timesDet] <;> ring

end CobordismProgram.Walls.Planar
