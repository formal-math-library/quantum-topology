import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlot
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Marked
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismProgram.Wall.Proofs.Collar.Centres
import Canon.CobordismProgram.Wall.Proofs.Models.MorseSlot
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseAttached
import Canon.CobordismProgram.Wall.Proofs.Transfer.CentreCoords

/-!
# The slots of the step of Morse points on the wall among those of the step

A new family of the step of index `k` along the wall, with a standard collar, has one centre in
each member and it is on the wall.  So its data at all critical points are those of the step and
it is a new family of the step of Morse points, in the same slot.  The slots of the step along the
wall are so the families of the slots of the step of Morse points which have the collar and their
centres on the wall.  The squeeze at margins about the centres takes pieces with the same centres,
so it stays among these families.

## Main definitions

* `CobordismProgram.Transfer.wallSlotInclusion hk t`: they are new families of that slot.
* `CobordismProgram.Transfer.wallSqueezedMap hk t`: the squeeze of the marked families.

## Main results

* `CobordismProgram.Transfer.isWallCentre_wallSlot`: their centres are wall centres.
* `CobordismProgram.Transfer.exists_mem_wallSlot`: the slots are those families.
* `CobordismProgram.Transfer.isHomotopic_wallSqueezedMap`: the squeeze stays in the wall slot.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismGeneral (CriticalData labelType IsCriticalIn criticalSub isPointProperty_isCriticalIn)
open CobordismGeneral.Sites (familyOf)
open CobordismProgram.Collar (keepsCentresOnWall_collarSub)
open CobordismProgram.Models (wallSlotPart)
open CobordismProgram.Relative (isCentredStepIn_wallMorseStep)
open CobordismGeneral.Generation (IsCentre IsCentredStep IsMorseStepData IsNewPoint
  allowsMargin_marked cubeIndex family slotMap morseFormPart
  isCentre_iff_morseSlotCentre isCentre_iff_exists_frameChart
  isOpenCondition_isInFiltration morseSlot morseSlotCentre morseSlotCentre_map morseSlotFamilies
  morseSlotMargins morseMargins hasMorseCentre_morseSlot markedWindowFactor markedRowFactor
  morseSqueezedMap)

noncomputable section

namespace CobordismProgram.Transfer

open CobordismLow
open Opens (fieldBord)
open Local (Index Sub boundary part)

variable {n k : ℕ} (hk : k ≤ n + 1) {d : Index (n + 1)}
  (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

include hk in
/-- The step along the wall with a collar has one new point in each member. -/
theorem isCentredStep_collarStep :
    IsCentredStep (Relative.isPointProperty_atWall
        (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)))
      (Sub.union (Relative.wallMorseStep n k (Collar.collarSub n))
        (Tower.pointSub (Relative.isPointProperty_atWall
          (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))))) :=
  (isCentredStepIn_wallMorseStep hk (keepsCentresOnWall_collarSub n)).step

/-- The step along the wall with a collar contains with a family all its pieces. -/
theorem isHereditary_collarStep :
    Stage.IsHereditary (Sub.union (Relative.wallMorseStep n k (Collar.collarSub n))
      (Tower.pointSub (Relative.isPointProperty_atWall
        (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))))) 0 :=
  fun _ _ _ _ σ τ c hτ h ↦
    h.imp (fun h ↦ ⟨Tower.isHereditary_singleSub _ σ τ c hτ h.1,
      Collar.isHereditary_collarSub 0 σ τ c hτ h.2⟩) (Tower.isHereditary_pointSub _ 0 σ τ c hτ)

/-- A new family along the wall has one centre in each member, on the wall, with the form. -/
theorem exists_centre_wallSlot {L : SimplexCategoryᵒᵖ} (x : (wallSlotPart hk t : SSet.{0}).obj L) :
    (Relative.wallMorseSub n k).Mem x.1.1 ∧ (Collar.collarSub n).Mem x.1.1 ∧
      morseFormPart n k
        (x.1.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) univ ∧
      ∃ c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient (n + 1), Continuous c ∧
        (∀ q : Point (n + 1) L.unop.len,
          IsCentre (x.1.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) q.1 q.2 ↔
            q.1 = c q.2) ∧
        (∀ s, (c s).1 0 = 0) ∧
        ∃ p : (family x.1.1).total,
          IsNewPoint (Relative.atWall (IsCriticalIn (CriticalData.IsInFiltration k))) L x.1.1 p.1 ∧
            CobordismGeneral.Generation.slotAt x.1.1 p = t.1 := by
  obtain ⟨hW, hold⟩ := x.1.2
  obtain ⟨hW, hC⟩ := hW.resolve_right hold
  obtain ⟨p, hp, hpt⟩ := ((isCentredStep_collarStep hk).mem_slotPart_iff t x.1).1 x.2
  obtain ⟨h0, hne⟩ := not_forall.1 hp.2
  obtain ⟨-, hor⟩ := (CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
    fun σ W hW ↦ CobordismGeneral.Generation.morseFormPart_univ σ W hW).1 hW
  have hF := hor.resolve_left fun h ↦ hp.2 (h ⟨p.1, hp.1⟩ trivial)
  have hpc := CobordismGeneral.Generation.isCentre_of_not_isCriticalIn hne
  obtain ⟨c, hc, hiff⟩ :=
    CobordismGeneral.Generation.exists_centre_morseFormPart (hk := hk) hF p.1.1 p.1.2 hpc
  refine ⟨hW, hC, hF, c, hc, hiff,
    Relative.KeepsCentresOnWall.forall_fst_eq_zero (keepsCentresOnWall_collarSub n) hC hc
      (fun s ↦ (hiff (c s, s)).2 rfl) (s₀ := p.1.2) ?_, p, hp, hpt⟩
  rw [← (hiff p.1).1 hpc]
  exact h0

/-- **They are new families of the step of Morse points, in the same slot.** -/
theorem exists_mem_morseSlot {L : SimplexCategoryᵒᵖ} (x : (wallSlotPart hk t : SSet.{0}).obj L) :
    ∃ h : x.1.1 ∈ (Sub.newPart
        (W := CobordismGeneral.Generation.morseStepSub
          (CobordismGeneral.Generation.isPartProperty_morseStep (n := n) (k := k)))
        (CobordismGeneral.Generation.isCentredStep_morseStep hk).mem_of_simplicial d).obj L,
      (⟨x.1.1, h⟩ : (Sub.newPart
        (W := CobordismGeneral.Generation.morseStepSub
          (CobordismGeneral.Generation.isPartProperty_morseStep (n := n) (k := k)))
        (CobordismGeneral.Generation.isCentredStep_morseStep hk).mem_of_simplicial d :
          SSet.{0}).obj L) ∈
        (Sub.slotPart (CobordismGeneral.Generation.isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((CobordismGeneral.Generation.isCentredStep_morseStep hk).isSiteMarking d))
            t).obj L := by
  obtain ⟨hW, -, hF, c, -, hiff, h0, p, hp, hpt⟩ := exists_centre_wallSlot hk t x
  have hpc := CobordismGeneral.Generation.isCentre_of_not_isCriticalIn (not_forall.1 hp.2).2
  have hdata : (criticalSub (IsMorseStepData k : CriticalData (n + 1) → Prop)).Mem x.1.1 :=
    fun q e he he' ↦ by
      have hq := (isCentre_iff_exists_frameChart _ q).2 ⟨e, he, he'⟩
      refine Relative.wallMorseSub_le _ hW q ?_ e he he'
      rw [(hiff q.1).1 hq]
      exact h0 _
  have hmem := (CobordismGeneral.Generation.mem_newPart_morseStep_iff hk x.1.1).2
    ⟨hdata, hF, p, hpc⟩
  refine ⟨hmem, (CobordismGeneral.Generation.mem_slotPart_morseStep_iff hk t ⟨_, hmem⟩).2
    fun q hq ↦ (((CobordismGeneral.Generation.isCentredStep_morseStep hk).isSiteMarking d).slotAt_eq
      hmem (CobordismGeneral.Generation.isNewPoint_of_morseFormPart hk hF hq)
      (CobordismGeneral.Generation.isNewPoint_of_morseFormPart hk hF hpc)).trans hpt⟩

/-- **The slot along the wall in the slot of the step of Morse points.** -/
def wallSlotInclusion : (wallSlotPart hk t : SSet.{0}) ⟶ morseSlot hk t where
  app _ := ↾fun x ↦
    ⟨⟨x.1.1, (exists_mem_morseSlot hk t x).choose⟩, (exists_mem_morseSlot hk t x).choose_spec⟩
  naturality _ _ _ := rfl

/-- **The centres of the families along the wall are wall centres.** -/
theorem isWallCentre_wallSlot {L : SimplexCategoryᵒᵖ} (x : (wallSlotPart hk t : SSet.{0}).obj L) :
    IsWallCentre (familyOf (morseSlotFamilies hk t) ((wallSlotInclusion hk t).app L x))
      (morseSlotCentre hk t ((wallSlotInclusion hk t).app L x)) k := by
  obtain ⟨-, hC, -, c, -, hiff, h0, -⟩ := exists_centre_wallSlot hk t x
  refine ⟨hasMorseCentre_morseSlot hk t _, hC, fun s ↦ ?_⟩
  have e := (hiff (morseSlotCentre hk t ((wallSlotInclusion hk t).app L x) s, s)).1
    ((hasMorseCentre_morseSlot hk t ((wallSlotInclusion hk t).app L x)).isCentre s)
  rw [show morseSlotCentre hk t ((wallSlotInclusion hk t).app L x) s = c s from e]
  exact h0 s

/-- **A family of the slot with a collar and centres on the wall is one along the wall.** -/
theorem exists_mem_wallSlot {L : SimplexCategoryᵒᵖ} (x : (morseSlot hk t).obj L)
    (hx : (Collar.collarSub n).Mem x.1.1) (h0 : ∀ s, (morseSlotCentre hk t x s).1 0 = 0) :
    ∃ h : x.1.1 ∈ (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d).obj L,
      (⟨x.1.1, h⟩ : (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d :
          SSet.{0}).obj L) ∈
        (Sub.slotPart (isCentredStep_collarStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_collarStep hk).isSiteMarking d)) t).obj L := by
  obtain ⟨hdata, hF, p, hp⟩ :=
    (CobordismGeneral.Generation.mem_newPart_morseStep_iff hk x.1.1).1 x.1.2
  have hnew : IsNewPoint (Relative.atWall (IsCriticalIn (CriticalData.IsInFiltration k))) L
      x.1.1 p.1 :=
    ⟨p.2, fun hold ↦
      (CobordismGeneral.Generation.isNewPoint_of_morseFormPart hk hF hp).2 (hold (by
        rw [(isCentre_iff_morseSlotCentre hk t x p.1).1 hp]
        exact h0 _))⟩
  have hW : (Relative.wallMorseSub n k).Mem x.1.1 :=
    (CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
      fun σ W hW ↦ CobordismGeneral.Generation.morseFormPart_univ σ W hW).2
      ⟨fun q _ _ ↦ hdata q, Or.inr hF⟩
  have hmem : x.1.1 ∈ (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d).obj L :=
    ⟨Or.inl ⟨hW, hx⟩, fun hold ↦
      (CobordismGeneral.Generation.mem_pointSub_iff _ _).1 hold _ hnew⟩
  exact ⟨hmem, ((isCentredStep_collarStep hk).mem_slotPart_iff t ⟨_, hmem⟩).2 ⟨p, hnew,
    (CobordismGeneral.Generation.mem_slotPart_morseStep_iff hk t x.1).1 x.2 p hp⟩⟩

/-- The margins of the families along the wall. -/
def wallSlotMargins : CobordismLow.Sites.Margins (wallSlotPart hk t : SSet.{0}) :=
  morseMargins (wallSlotInclusion hk t ≫ morseSlotFamilies hk t) k
    (fun L x ↦ morseSlotCentre hk t ((wallSlotInclusion hk t).app L x))
    (fun _ _ ↦ hasMorseCentre_morseSlot hk t _) fun _ _ f x s ↦
      morseSlotCentre_map hk t f ((wallSlotInclusion hk t).app _ x) s

/-- The marked families along the wall among the marked families of the slot. -/
def markedInclusion : (wallSlotMargins hk t).marked ⟶ (morseSlotMargins hk t).marked where
  app L := ↾fun z ↦ ⟨((wallSlotInclusion hk t).app L z.1.1, z.1.2), z.2⟩
  naturality _ _ _ := rfl

/-- **The marked families along the wall squeezed at their margins.** -/
def wallSqueezedMap : (wallSlotMargins hk t).marked ⟶ (wallSlotPart hk t : SSet.{0}) :=
  (isCentredStep_collarStep hk).morseSqueezeMap isHereditary_collarStep t
    (fun _ hp ↦ Relative.newPointsAreCentres_atWall _ _ ⟨_, hp.1⟩ hp.2)
    (wallSlotMargins hk t).proj k
    (fun L z ↦ morseSlotCentre hk t ((markedInclusion hk t).app L z).1.1)
    (fun L z ↦ markedWindowFactor hk t ((markedInclusion hk t).app L z))
    (fun L z ↦ markedRowFactor hk t ((markedInclusion hk t).app L z))
    (fun L z ↦ CobordismGeneral.Generation.markedWindowFactor_mem hk t
      ((markedInclusion hk t).app L z))
    (fun L z ↦ CobordismGeneral.Generation.markedRowFactor_mem hk t
      ((markedInclusion hk t).app L z))
    (fun L z ↦ isCentre_iff_morseSlotCentre hk t ((markedInclusion hk t).app L z).1.1)
    (fun _ _ f z ↦ morseSlotCentre_map hk t f ((markedInclusion hk t).app _ z).1.1)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    fun L z s ↦ (hasMorseCentre_morseSlot hk t _).hasNarrowFold
      (allowsMargin_marked hk t ((markedInclusion hk t).app L z) s)

/-- **The squeeze is homotopic to forgetting the margins**, within the slot along the wall. -/
theorem isHomotopic_wallSqueezedMap :
    Canon.IsHomotopic (wallSlotMargins hk t).proj (wallSqueezedMap hk t) :=
  (isCentredStep_collarStep hk).isHomotopic_morseSqueezeMap _ t
    (fun _ hp ↦ Relative.newPointsAreCentres_atWall _ _ ⟨_, hp.1⟩ hp.2) _ k _ _ _ _ _ _ _ _ _ _

end CobordismProgram.Transfer
