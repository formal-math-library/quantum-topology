import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Strata.Proofs.Excision.WallRegions
import Canon.CobordismProgram.Wall.Proofs.Planar.Shearing
import Canon.CobordismProgram.Wall.Proofs.Slices.Rising

/-!
# Planar surfaces with rising walls include locally

The planar surfaces with walls crossed by the last time or rising at each point split by excision
into those crossed and those rising, and the common part of the two includes in the crossed ones by
a weak equivalence at every index.  So the surfaces with rising walls include locally in the planar
ones, and so do their families of one sheet.

## Main definitions

* `CobordismProgram.Walls.Planar.risingSheets`: one planar sheet with a rising wall.

## Main results

* `CobordismProgram.Walls.Planar.isLocal_risingPlanarSide`.
* `CobordismProgram.Walls.Planar.isLocal_risingSheets`, `isLocal_risingSheets_planar`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub singleSub)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side IsAdmissible sideSub)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a}

/-- **Crossed surfaces, read by planar conditions.** -/
theorem isAdmissible_crossingSide_iff : IsAdmissible (crossingSide isOpen_upperValues) σ ↔
    (∀ p, crossedPoint σ p) ∧ IsAdmissible splitPlanarSide σ := by
  constructor
  · refine fun h ↦ ⟨fun p ↦ (h.1 p).2, fun p ↦ ⟨⟨⟨fun h0 ↦ ?_, fun h0 ↦ ⟨(h.1 p).1.1, ?_⟩⟩,
      (h.1 p).1.1, (h.1 p).1.2, fun h0 ↦ ?_⟩, Or.inl (h.1 p).2⟩, fun i j p hp h0 ↦ ?_⟩
    · exact (isRegularPair_iff.1 ((h.1 p).2 h0)).1
    · exact Or.inr (isRegularPair_iff.1 ((h.1 p).2 h0)).2
    · exact Or.inr (isRegularPair_iff.1 ((h.1 p).2 h0)).2
    · obtain rfl : i = 1 := by
        revert j
        fin_cases i
        · exact fun j hp ↦ absurd h0 (h.2 0 j p hp rfl)
        · exact fun _ _ ↦ rfl
      exact (surjectsOntoWallTimesFrom_one_iff p).2
        (right_ne_zero_of_mul (isRegularPair_iff.1 ((h.1 p).2 h0)).2.ne')
  · refine fun h ↦ ⟨fun p ↦ ⟨⟨(h.2.1 p).1.2.1, (h.2.1 p).1.2.2.1⟩, h.1 p⟩,
      fun i j p hp hi h0 ↦ ?_⟩
    subst hi
    exact not_surjectsOntoWallTimesFrom_zero p (h.2.2 0 j p hp h0)

/-- Rising planar surfaces are those split ones with rising walls. -/
theorem isAdmissible_risingPlanarSide_iff : IsAdmissible risingPlanarSide σ ↔
    (∀ p, risingPoint σ p) ∧ IsAdmissible splitPlanarSide σ :=
  ⟨fun h ↦ ⟨fun p ↦ (h.1 p).2, fun p ↦ ⟨(h.1 p).1, Or.inr (h.1 p).2⟩, h.2⟩,
    fun h ↦ ⟨fun p ↦ ⟨(h.2.1 p).1, h.1 p⟩, h.2.2⟩⟩

/-- The rising planar surfaces are split planar ones. -/
theorem sideSub_risingPlanarSide_le : sideSub risingPlanarSide ≤ sideSub splitPlanarSide :=
  fun _ _ _ h ↦ (isAdmissible_risingPlanarSide_iff.1 h).2

/-- The split planar surfaces inside one of the two regions are crossed or rising ones. -/
theorem inter_union_regions :
    Local.Sub.inter (Local.Sub.union (pointSub isPointProperty_crossedPoint)
        (pointSub isPointProperty_risingPoint)) (sideSub splitPlanarSide) =
      Local.Sub.union (sideSub (crossingSide isOpen_upperValues)) (sideSub risingPlanarSide) :=
  Local.Sub.ext fun _ ↦
    ⟨fun h ↦ h.1.imp (fun h' ↦ isAdmissible_crossingSide_iff.2 ⟨h', h.2⟩)
      fun h' ↦ isAdmissible_risingPlanarSide_iff.2 ⟨h', h.2⟩,
    fun h ↦ h.elim
      (fun h ↦ ⟨Or.inl (isAdmissible_crossingSide_iff.1 h).1,
        (isAdmissible_crossingSide_iff.1 h).2⟩)
      fun h ↦ ⟨Or.inr (isAdmissible_risingPlanarSide_iff.1 h).1,
        (isAdmissible_risingPlanarSide_iff.1 h).2⟩⟩

/-- Crossed and rising planar surfaces meet in the crossed surfaces with rising walls. -/
theorem inter_crossed_rising :
    Local.Sub.inter (sideSub (crossingSide isOpen_upperValues)) (sideSub risingPlanarSide) =
      sideSub (risingSide isOpen_upperValues) :=
  Local.Sub.ext fun _ ↦
    ⟨fun h ↦ ⟨fun p ↦ ⟨h.1.1 p, (h.2.1 p).2⟩, h.1.2⟩,
      fun h ↦
        let hc : IsAdmissible (crossingSide isOpen_upperValues) _ := ⟨fun p ↦ (h.1 p).1, h.2⟩
        ⟨hc, isAdmissible_risingPlanarSide_iff.2
          ⟨fun p ↦ (h.1 p).2, (isAdmissible_crossingSide_iff.1 hc).2⟩⟩⟩

/-- **The rising planar surfaces include locally in all planar ones.** -/
theorem isLocal_risingPlanarSide :
    Local.IsLocal (Local.Sub.homOfLE
      (sideSub_risingPlanarSide_le.trans sideSub_splitPlanarSide_le)) := by
  set s := sideSub (crossingSide isOpen_upperValues)
  set t := sideSub risingPlanarSide
  have h₁ : Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_left s t)) := by
    have key : ∀ T (hT : T = Local.Sub.inter s t) (hle : T ≤ s),
        Local.IsLocal (Local.Sub.homOfLE hle) →
          Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_left s t)) := by
      rintro T rfl hle h
      exact h
    exact key _ inter_crossed_rising.symm _ (isLocal_risingSide isOpen_upperValues)
  have h₂ : Local.IsLocal (Local.Sub.homOfLE (Local.Sub.le_union_right s t)) :=
    Local.IsLocal.of_isPushout (Local.Sub.isPushout_union s t).flip h₁
  have h₃ : ∀ hle : Local.Sub.union s t ≤ sideSub splitPlanarSide,
      Local.IsLocal (Local.Sub.homOfLE hle) := by
    rw [← inter_union_regions]
    exact fun _ ↦ Excision.isLocal_union_le_sideSub_of_wallThin isPointProperty_crossedPoint
      isPointProperty_risingPoint (fun y p h ↦ h.2) fun _ _ _ _ h ↦ h
  have h₄ : Local.IsLocal (Local.Sub.homOfLE sideSub_splitPlanarSide_le) :=
    Local.isLocal_of_levelwise isWeakEquivalence_splitPlanarSide
  have hle : Local.Sub.union s t ≤ sideSub splitPlanarSide := fun _ _ _ h ↦
    h.elim (fun h ↦ (isAdmissible_crossingSide_iff.1 h).2)
      fun h ↦ sideSub_risingPlanarSide_le _ h
  have h := (h₂.comp (h₃ hle)).comp h₄
  rwa [Local.Sub.homOfLE_comp, Local.Sub.homOfLE_comp] at h

/-- The points of planar surfaces where the wall rises. -/
def risingPlanarPoint : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ planarRegion σ p ∧ risingPoint σ p

/-- Being planar with a rising wall is a condition at the points. -/
theorem isPointProperty_risingPlanarPoint : IsPointProperty risingPlanarPoint where
  congr h := and_congr (isPointProperty_planarRegion.congr h) (isPointProperty_risingPoint.congr h)
  isOpen σ := (isPointProperty_planarRegion.isOpen σ).inter (isPointProperty_risingPoint.isOpen σ)

/-- At planar points with rising walls the times are submersions. -/
theorem exists_mem_of_risingPlanarPoint {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total)
    (h : risingPlanarPoint σ p) (t : Fin 2 → ℝ) :
    ∃ v ∈ verticalTangent σ.family.total p.1, v.2 = t :=
  exists_mem_verticalTangent_of_timesPositive σ p h.1.1 t

/-- **One planar sheet with a rising wall.** -/
def risingSheets : Local.Sub (Opens.fieldBord (frameType 2 2)) :=
  Local.Sub.inter
    (singleSub (isPartProperty_sheetParts isPointProperty_risingPlanarPoint
      exists_mem_of_risingPlanarPoint))
    (sideSub risingPlanarSide)

/-- One sheet with a rising wall includes locally in the rising planar surfaces. -/
theorem isLocal_risingSheets :
    Local.IsLocal (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (singleSub (isPartProperty_sheetParts
        isPointProperty_risingPlanarPoint exists_mem_of_risingPlanarPoint))
        (sideSub risingPlanarSide))) :=
  isLocal_sheets_le_sideSub isPointProperty_risingPlanarPoint exists_mem_of_risingPlanarPoint
    (fun _ _ _ _ h ↦ h) fun _ _ h ↦ ⟨h.1.2, h.2⟩

/-- The sheets with rising walls are planar surfaces. -/
theorem risingSheets_le : risingSheets ≤ sideSub planarRegionSide :=
  (Local.Sub.inter_le_right _ _).trans
    (sideSub_risingPlanarSide_le.trans sideSub_splitPlanarSide_le)

/-- **One sheet with a rising wall includes locally in the planar surfaces.** -/
theorem isLocal_risingSheets_planar :
    Local.IsLocal (Local.Sub.homOfLE risingSheets_le) := by
  have h := isLocal_risingSheets.comp isLocal_risingPlanarSide
  rwa [Local.Sub.homOfLE_comp] at h

end CobordismProgram.Walls.Planar
