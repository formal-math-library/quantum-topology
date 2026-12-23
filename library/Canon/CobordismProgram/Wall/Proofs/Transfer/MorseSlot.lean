import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlotEquivalence
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseNatural
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseSlotCompare

/-!
# The reading of a slot of the step of Morse points along the wall is a weak equivalence

The squeezed families of a slot along the wall are moved to standard positions and zoomed at their
centres inside the collar: at each stage the family is in the slot of the step of Morse points,
has a standard collar and its centres are on the wall, so it is in the slot along the wall.  The
deformation ends at natural Morse data split along the wall, with the rows at the centres as
framings, and these lie in the hyperplane.  So the rows read each slot by a weak equivalence.

## Main definitions

* `CobordismProgram.Transfer.markedWallFramings`: the framings at the centres, in the hyperplane.
* `CobordismProgram.Transfer.markedWallMoveSweep`, `markedWallZoomSweep`: the deformation.

## Main results

* `CobordismProgram.Transfer.IsWallCentre.mem_wallSlot_labelled`: its stages are in the slot.
* `CobordismProgram.Transfer.isWeakEquivalence_wallSlotReading`: the reading of a slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Index Sub boundary part vertexMap)
open CobordismGeneral (labelType CriticalData IsCriticalIn criticalData)
open CobordismGeneral.Sites (familyOf labelled coordinateFrame)
open CobordismGeneral.Generation (Coord FramingSpace HasMorseCentre ZoomInput IsMorseStepData
  cubeIndex offLabel pointMap pointValue coordDomain zoomTimes morseSlot morseSlotCentre
  morseSlotCentre_map morseSlotFamilies morseSlotMargins hasMorseCentre_morseSlot markedZoomInput
  markedZoomGrid isZoomWindow_markedZoomGrid isCriticalIn_morseSlotCentre isMorseData_markedData
  isCriticalIn_isMorse_morseSlotCentre slot_markedZoomGrid isCentre_iff_morseSlotCentre
  readAt_eq isReadable_framingRows morseSqueezedMap)
open CobordismProgram.Collar (collarSub IsCollarPatches hasWallSplit_collarSub)
open CobordismProgram.Models (framingOfWall wallSlotPart wallSlotReading IsWallData wallSlotDataMap)
open CobordismProgram.Relative (WallFramingSpace)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {n k : ℕ} {d : Index (n + 1)}

section Stage

variable {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1)} (h : IsWallCentre σ c k)
  {D : MovingGrid (Canon.TopologicalSimplex a.len) fun r ↦ (d.2.unop r).len}
  {A : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1)
    (Bridge.toCanonGamma.obj d.1).card}
  {lam : Canon.TopologicalSimplex a.len × unitInterval → ℝ}
  (hA : A.IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
  {tag : Fin A.num → Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) →
    Fin (n + 1) → Coord (n + 1)} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {L : SimplexCategoryᵒᵖ}
  (g : C(Canon.TopologicalSimplex L.unop.len, Canon.TopologicalSimplex a.len × unitInterval))

include h in
/-- **A stage with zoomed times and collared patches is in the slot along the wall.** -/
theorem IsWallCentre.mem_wallSlot_labelled (hcol : IsCollarPatches A lam)
    (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
    (i : Fin A.num) (hone : ∀ j, j = i) (hlabel : A.label i = offLabel t) {r : unitInterval → ℝ}
    (hr : Continuous r)
    (hmem : ∀ q ∈ A.dom i, (r q.2.2 • q.1, q.2.1) ∈ coordDomain σ c)
    (htimes : ∀ q ∈ A.dom i, A.time i q = zoomTimes σ c k (q.1, q.2.1, r q.2.2))
    (hzero : ∀ p, ((0 : Coord (n + 1)), p) ∈ A.dom i)
    (hframe : ∀ p, A.frame i (0, p) = coordinateFrame σ (pointMap σ c) (0, p.1))
    (htag : ∀ p, tag i (0, p) = (pointValue σ c p.1).2)
    (hdata : ∀ p, IsCriticalIn (fun J : CriticalData (n + 1) ↦ J.IsMorse k ∧ J.IsMorseSlope k) σ
      ⟨(c p, p), (h.hasMorseCentre.isCentre p).1⟩)
    (hθ : ∀ p j, CobordismLow.Sites.slot (D.grid (ContinuousMap.id _) j) ((c p).2 j) p =
      vertexMap t.1 j) :
    ∃ hz : (labelled hA ha g : ((fieldBord (labelType (n + 1))).obj d).obj L) ∈
        (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d).obj L,
      (⟨_, hz⟩ : (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d :
          SSet.{0}).obj L) ∈
        (Sub.slotPart (isCentredStep_collarStep hk).mem_of_simplicial
          (CobordismGeneral.Generation.slotMap ((isCentredStep_collarStep hk).isSiteMarking d))
          t).obj L := by
  obtain ⟨hz, hslot⟩ := h.hasMorseCentre.mem_slotPart_labelled hA ha g hk t i hone hlabel hr hmem
    htimes hzero hframe htag hdata hθ
  refine exists_mem_wallSlot hk t ⟨⟨_, hz⟩, hslot⟩ (hcol.hasCollar_labelled hA ha g) fun s ↦ ?_
  have hpatch := CobordismGeneral.Sites.isPatchOf_labelled hA ha g i hone
  have hcentre := (h.hasMorseCentre.isCentre_iff_of_times hpatch
    ⟨fun s ↦ ((g s).1, r (g s).2), by fun_prop⟩ (fun q hq ↦ hmem _ hq) (fun q hq ↦ htimes _ hq)
    (fun s ↦ hzero (g s)) hk _ s).2 rfl
  rw [← (isCentre_iff_morseSlotCentre hk t ⟨⟨_, hz⟩, hslot⟩ (_, s)).1 hcentre]
  change (A.point i (0, g s)).1 0 = 0
  rw [hcol.fst_zero i _ (hzero (g s))]
  simp

end Stage

variable (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

/-- **The natural input of the zoom** on the marked families of a slot along the wall. -/
def markedWallZoomInput :
    ZoomInput k (markedInclusion hk t ≫ (morseSlotMargins hk t).proj ≫ morseSlotFamilies hk t)
      (markedInclusion hk t ≫ morseSqueezedMap hk t ≫ morseSlotFamilies hk t) where
  centre L z := (markedZoomInput hk t).centre ((markedInclusion hk t).app L z)
  scale L z := (markedZoomInput hk t).scale ((markedInclusion hk t).app L z)
  bound L z := (markedZoomInput hk t).bound ((markedInclusion hk t).app L z)
  grid L z := (markedZoomInput hk t).grid ((markedInclusion hk t).app L z)
  colour := offLabel t
  hasCentre L z := (markedZoomInput hk t).hasCentre ((markedInclusion hk t).app L z)
  window L z := (markedZoomInput hk t).window ((markedInclusion hk t).app L z)
  cut L z := (markedZoomInput hk t).cut ((markedInclusion hk t).app L z)
  centre_map _ _ f z := (markedZoomInput hk t).centre_map f ((markedInclusion hk t).app _ z)
  scale_map _ _ f z := (markedZoomInput hk t).scale_map f ((markedInclusion hk t).app _ z)
  grid_map _ _ f z := (markedZoomInput hk t).grid_map f ((markedInclusion hk t).app _ z)

/-- Its centres are wall centres. -/
theorem isWallCentre_markedWallZoomInput ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (wallSlotMargins hk t).marked.obj L) :
    IsWallCentre (familyOf (markedInclusion hk t ≫ (morseSlotMargins hk t).proj ≫
      morseSlotFamilies hk t) z) ((markedWallZoomInput hk t).centre z) k :=
  isWallCentre_wallSlot hk t z.1.1

/-- The stages of the move are in the slot along the wall. -/
theorem markedWallMove_mem {L : SimplexCategoryᵒᵖ} (z : (wallSlotMargins hk t).marked.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ hz : (wallMoveSweep (markedWallZoomInput hk t)
          (isWallCentre_markedWallZoomInput hk t)).value z w ∈
        (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d).obj _,
      (⟨_, hz⟩ : (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d :
          SSet.{0}).obj (op ⦋b⦌)) ∈
        (Sub.slotPart (isCentredStep_collarStep hk).mem_of_simplicial
          (CobordismGeneral.Generation.slotMap ((isCentredStep_collarStep hk).isSiteMarking d))
          t).obj _ :=
  have hW := isWallCentre_markedWallZoomInput hk t z
  have h := hW.hasMorseCentre
  have hw := (markedWallZoomInput hk t).window z
  hW.mem_wallSlot_labelled (L := op ⦋b⦌)
    ((isWallPositions_wallMove hW ((markedWallZoomInput hk t).cut z) (map_continuous _)).isPlaced
      (((markedWallZoomInput hk t).cut z).isPlaced_squeezedMove h.isPatchedAround
        (map_continuous _)).1)
    h.isPatchedAround.continuousOn_squeezedTag w
    (isCollarPatches_wallMove hW ((markedWallZoomInput hk t).cut z) (map_continuous _)) hk t
    (0 : Fin 1) (fun j ↦ Subsingleton.elim (α := Fin 1) j _) rfl (r := fun _ ↦ 1) continuous_const
    (fun q hq ↦ by simpa using hq.1)
    (fun q hq ↦ (h.isPatchedAround.zoomTimes_one h.isRowCriticalFamily.critical hq.1).symm)
    (fun p ↦ ⟨h.isPatchedAround.zero_mem_coordDomain p.1, by simpa using (hw.scale p.1).1, by
      rw [h.isPatchedAround.coordPoint_zero]
      exact hw.centre_mem p.1⟩)
    (fun _ ↦ rfl) (fun p ↦ (h.isPatchedAround.coordinateFrame_zero p.1).2 _)
    (isCriticalIn_isMorse_morseSlotCentre hk t ((wallSlotInclusion hk t).app L z.1.1))
    (slot_markedZoomGrid hk t ((markedInclusion hk t).app L z))

/-- The stages of the zoom are in the slot along the wall. -/
theorem markedWallZoom_mem {L : SimplexCategoryᵒᵖ} (z : (wallSlotMargins hk t).marked.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ hz : (wallZoomSweep (markedWallZoomInput hk t)
          (isWallCentre_markedWallZoomInput hk t)).value z w ∈
        (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d).obj _,
      (⟨_, hz⟩ : (Sub.newPart (isCentredStep_collarStep hk).mem_of_simplicial d :
          SSet.{0}).obj (op ⦋b⦌)) ∈
        (Sub.slotPart (isCentredStep_collarStep hk).mem_of_simplicial
          (CobordismGeneral.Generation.slotMap ((isCentredStep_collarStep hk).isSiteMarking d))
          t).obj _ :=
  have hW := isWallCentre_markedWallZoomInput hk t z
  have h := hW.hasMorseCentre
  have hw := (markedWallZoomInput hk t).window z
  hW.mem_wallSlot_labelled (L := op ⦋b⦌)
    ((isWallPositions_wallZoom hW (map_continuous _)).isPlaced
      (CobordismGeneral.Generation.isPlaced_zoomPatches h hw (map_continuous _)))
    (hw.continuousOn_zoomTag (β := offLabel t) h) w
    (isCollarPatches_wallZoom hW hw (map_continuous _)) hk t
    (0 : Fin 1) (fun j ↦ Subsingleton.elim (α := Fin 1) j _) rfl (r := fun u ↦ 1 - (u : ℝ))
    (by fun_prop)
    (fun q hq ↦ hw.smul_mem hq.1.le ⟨sub_nonneg.2 q.2.2.2.2, sub_le_self _ q.2.2.2.1⟩)
    (fun _ _ ↦ rfl)
    (fun p ↦ ⟨by simpa using (hw.scale p.1).1, by
      rw [h.zoomTimes_origin]
      exact hw.centre_mem p.1⟩)
    (fun p ↦ congrArg (fun y ↦ coordinateFrame (familyOf (morseSlotFamilies hk t)
        ((wallSlotInclusion hk t).app L z.1.1))
      (pointMap _ (morseSlotCentre hk t ((wallSlotInclusion hk t).app L z.1.1))) (y, p.1))
      (smul_zero _))
    (fun p ↦ (congrArg (fun y ↦ CobordismGeneral.Sites.coordinateTag (familyOf
        (morseSlotFamilies hk t) ((wallSlotInclusion hk t).app L z.1.1))
      (pointMap _ (morseSlotCentre hk t ((wallSlotInclusion hk t).app L z.1.1))) (0 : Fin 1)
      (y, p.1)) (smul_zero _)).trans ((h.isPatchedAround.coordinateFrame_zero p.1).2 _))
    (isCriticalIn_isMorse_morseSlotCentre hk t ((wallSlotInclusion hk t).app L z.1.1))
    (slot_markedZoomGrid hk t ((markedInclusion hk t).app L z))

/-- **The squeezed families move to standard positions** within the slot along the wall. -/
def markedWallMoveSweep : CobordismLow.Sites.Sweep (wallSlotMargins hk t).marked
    (wallSlotPart hk t : SSet.{0}) :=
  ((wallMoveSweep (markedWallZoomInput hk t) (isWallCentre_markedWallZoomInput hk t)).lift _
    fun _ z _ w ↦ (markedWallMove_mem hk t z w).choose).lift _
      fun _ z _ w ↦ (markedWallMove_mem hk t z w).choose_spec

/-- **The zoom of the marked families** within the slot along the wall. -/
def markedWallZoomSweep : CobordismLow.Sites.Sweep (wallSlotMargins hk t).marked
    (wallSlotPart hk t : SSet.{0}) :=
  ((wallZoomSweep (markedWallZoomInput hk t) (isWallCentre_markedWallZoomInput hk t)).lift _
    fun _ z _ w ↦ (markedWallZoom_mem hk t z w).choose).lift _
      fun _ z _ w ↦ (markedWallZoom_mem hk t z w).choose_spec

/-- The rows at the centres lie in the hyperplane. -/
theorem zoomFraming_last {L : SimplexCategoryᵒᵖ} (z : (wallSlotMargins hk t).marked.obj L)
    (s : Canon.TopologicalSimplex L.unop.len) (i : Fin k) :
    ((hasMorseCentre_morseSlot hk t ((wallSlotInclusion hk t).app L z.1.1)).zoomFraming hk
      (isCriticalIn_morseSlotCentre hk t _) s).1 i (Fin.last n) = 0 := by
  have h := isWallCentre_wallSlot hk t z.1.1
  obtain ⟨c', hc, hcrit, -⟩ := h.hasMorseCentre.exists_chart_centre s
  have hm := h.hasMorseCentre.isCriticalIn_isMorse hk
    (isCriticalIn_morseSlotCentre hk t _) s c' hc hcrit
  refine (congrFun (congrFun (readAt_eq (isReadable_framingRows k)
    (p := ⟨(morseSlotCentre hk t _ s, s), (h.hasMorseCentre.isCentre s).1⟩) hc hcrit) i)
    (Fin.last n)).trans ?_
  exact (hasWallSplit_collarSub n (z := z.1.1.1.1) h.hasCollar
    ⟨(morseSlotCentre hk t _ s, s), (h.hasMorseCentre.isCentre s).1⟩ (h.fst_zero s) c' hc
    hcrit).framingRows_last
      (CobordismGeneral.Generation.isRegular_criticalData hc.contDiffAt_snd _) hm i

/-- The framings at the centres of the marked families, in the hyperplane. -/
def markedWallFramings :
    DimensionOne.SimplexReading (wallSlotMargins hk t).marked (WallFramingSpace k n) where
  read L z :=
    ⟨fun s ↦ ⟨((CobordismGeneral.Generation.markedFramings hk t).read
      ((markedInclusion hk t).app L z) s).1,
      ((CobordismGeneral.Generation.markedFramings hk t).read ((markedInclusion hk t).app L z) s).2,
      zoomFraming_last hk t z s⟩,
      (continuous_subtype_val.comp ((CobordismGeneral.Generation.markedFramings hk t).read
        ((markedInclusion hk t).app L z)).continuous).subtype_mk _⟩
  read_map _ _ f z := ContinuousMap.ext fun s ↦ by
    have e := congrArg Subtype.val (DFunLike.congr_fun
      ((CobordismGeneral.Generation.markedFramings hk t).read_map f
        ((markedInclusion hk t).app _ z)) s)
    exact Subtype.ext e

/-- The data at zoom factor zero are Morse data with these framings. -/
theorem isMorseData_markedWallData ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (wallSlotMargins hk t).marked.obj L) :
    (((markedWallZoomInput hk t).hasCentre z).zoomData
        ((markedWallZoomInput hk t).grid z)).IsMorseData
      ((framingOfWall k n).comp ((markedWallFramings hk t).read z)) fun r ↦ vertexMap t.1 r :=
  isMorseData_markedData hk t ((markedInclusion hk t).app L z)

/-- **The squeezed families deform to Morse data split along the wall**, within the slot. -/
theorem isHomotopic_wallSqueezedMap_dataMap :
    Canon.IsHomotopic (wallSqueezedMap hk t)
      (wallSlotDataMap hk t (R := markedWallFramings hk t)
        (fun _ z ↦ (isWallCentre_markedWallZoomInput hk t z).isWallData_zoomData _)
        (isMorseData_markedWallData hk t)
        fun _ _ f x s ↦ (markedWallZoomInput hk t).sameAt_zoomData_map f x s) :=
  ((markedWallMoveSweep hk t).isHomotopic_finish (u := wallSqueezedMap hk t) fun _ z ↦
    Subtype.ext (Subtype.ext (wallMoveSweep_zero (Z := markedWallZoomInput hk t)
      (h := isWallCentre_markedWallZoomInput hk t) z))).trans
    ((markedWallZoomSweep hk t).isHomotopic
      (fun _ z ↦ Subtype.ext (Subtype.ext (wallMoveSweep_one (Z := markedWallZoomInput hk t)
        (h := isWallCentre_markedWallZoomInput hk t) z).symm))
      fun _ z ↦ Subtype.ext (Subtype.ext (wallZoomSweep_one (Z := markedWallZoomInput hk t)
        (h := isWallCentre_markedWallZoomInput hk t)
        (fun _ x ↦ (isMorseData_markedWallData hk t x).admissible) z)))

/-- **The rows read each slot of the step of Morse points along the wall by a weak equivalence**
onto the framings in the hyperplane, at every index. -/
theorem isWeakEquivalence_wallSlotReading : Canon.IsWeakEquivalence (wallSlotReading hk t) :=
  Models.isWeakEquivalence_wallMorseReading_of_models hk t
    (fun _ z ↦ (isWallCentre_markedWallZoomInput hk t z).isWallData_zoomData _)
    (isMorseData_markedWallData hk t)
    (fun _ _ f x s ↦ (markedWallZoomInput hk t).sameAt_zoomData_map f x s)
    (wallSlotMargins hk t).isWeakEquivalence_proj
    ((isHomotopic_wallSqueezedMap hk t).trans (isHomotopic_wallSqueezedMap_dataMap hk t))

end CobordismProgram.Transfer
