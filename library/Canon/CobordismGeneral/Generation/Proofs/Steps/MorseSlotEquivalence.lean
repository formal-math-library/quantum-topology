import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomMember
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlotReading
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlotSqueeze

/-!
# The reading of a slot of the Morse step is a weak equivalence

The families of a slot marked by margins are squeezed at the margins, moved to standard positions
and zoomed at their centres down to Morse data, all within the slot and natural in the simplices.
Forgetting margins is a weak equivalence and Morse data deform to the standard models of their
framings.  So, at every index up to the dimension, the rows at the centres read the new families
of each slot by a weak equivalence onto the framings.

## Main definitions

* `CobordismGeneral.Generation.markedMoveSweep`, `markedZoomSweep`: the deformation in the slot.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.mem_slotPart_labelled`: its stages are in the slot.
* `CobordismGeneral.Generation.isHomotopic_morseSqueezedMap_slotDataMap`: it ends at Morse data.
* `CobordismGeneral.Generation.isWeakEquivalence_morseReading_slotPart`: the reading of a slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open CobordismGeneral.Sites (familyOf labelled coordinateFrame coordinateTag)
open Opens (fieldBord value)
open Local (Index Sub boundary part vertexMap)

variable {n k : ℕ} {d : Index (n + 1)}

section Stage

variable {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)} (h : HasMorseCentre σ c k)
  {D : MovingGrid (Canon.TopologicalSimplex a.len) fun r ↦ (d.2.unop r).len}
  {A : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1)
    (Bridge.toCanonGamma.obj d.1).card}
  (hA : A.IsPlaced (D.comap ⟨Prod.fst, continuous_fst⟩))
  {tag : Fin A.num → Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) →
    Fin (n + 1) → Coord (n + 1)} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {L : SimplexCategoryᵒᵖ}
  (g : C(Canon.TopologicalSimplex L.unop.len, Canon.TopologicalSimplex a.len × unitInterval))

include h in
/-- **A stage of a deformation with zoomed times is a new family of the slot**, when the frame
and label at the origin are those of the centre. -/
theorem HasMorseCentre.mem_slotPart_labelled
    (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
    (i : Fin A.num) (hone : ∀ j, j = i) (hlabel : A.label i = offLabel t) {r : unitInterval → ℝ}
    (hr : Continuous r)
    (hmem : ∀ q ∈ A.dom i, (r q.2.2 • q.1, q.2.1) ∈ coordDomain σ c)
    (htimes : ∀ q ∈ A.dom i, A.time i q = zoomTimes σ c k (q.1, q.2.1, r q.2.2))
    (hzero : ∀ p, ((0 : Coord (n + 1)), p) ∈ A.dom i)
    (hframe : ∀ p, A.frame i (0, p) = coordinateFrame σ (pointMap σ c) (0, p.1))
    (htag : ∀ p, tag i (0, p) = (pointValue σ c p.1).2)
    (hdata : ∀ p, IsCriticalIn (fun J : CriticalData (n + 1) ↦ J.IsMorse k ∧ J.IsMorseSlope k) σ
      ⟨(c p, p), (h.isCentre p).1⟩)
    (hθ : ∀ p j, CobordismLow.Sites.slot (D.grid (ContinuousMap.id _) j) ((c p).2 j) p =
      vertexMap t.1 j) :
    ∃ hz : (labelled hA ha g : ((fieldBord (labelType (n + 1))).obj d).obj L) ∈
        (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d).obj L,
      (⟨_, hz⟩ : (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d : SSet.{0}).obj L) ∈
        (Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).obj L := by
  refine h.mem_slotPart_of_times
    (z := (labelled hA ha g : ((fieldBord (labelType (n + 1))).obj d).obj L))
    (Sites.isPatchOf_labelled hA ha g i hone)
    ⟨fun s ↦ ((g s).1, r (g s).2), by fun_prop⟩ (fun q hq ↦ hmem _ hq)
    (fun q hq ↦ htimes _ hq) (fun s ↦ hzero (g s)) (fun s hp ↦ ?_) hdata hk t
    (fun s ↦ ?_) fun s j ↦ ?_
  · refine (Sites.value_labelled hA ha g ⟨_, hp⟩ (i := i) (u := (0 : Coord (n + 1)))
      (hzero (g s)) rfl).trans ?_
    rw [hframe, htag]
    rfl
  · exact (A.mem_piece_iff g (fun j ↦ A.label j = offLabel t) _).2
      ⟨i, 0, hlabel, hzero (g s), rfl⟩
  · exact hθ (g s).1 j

end Stage

variable (hk : k ≤ n + 1) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

/-- The centres of the families of a slot have data allowed at the step. -/
theorem isCriticalIn_morseSlotCentre {L : SimplexCategoryᵒᵖ} (x : (morseSlot hk t).obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    IsCriticalIn (IsMorseStepData k) (familyOf (morseSlotFamilies hk t) x)
      ⟨(morseSlotCentre hk t x s, s), ((hasMorseCentre_morseSlot hk t x).isCentre s).1⟩ :=
  ((mem_newPart_morseStep_iff hk x.1.1).1 x.1.2).1 _

/-- They are Morse points of the index with the slope of the step. -/
theorem isCriticalIn_isMorse_morseSlotCentre {L : SimplexCategoryᵒᵖ}
    (x : (morseSlot hk t).obj L) (s : Canon.TopologicalSimplex L.unop.len) :
    IsCriticalIn (fun J : CriticalData (n + 1) ↦ J.IsMorse k ∧ J.IsMorseSlope k)
      (familyOf (morseSlotFamilies hk t) x)
      ⟨(morseSlotCentre hk t x s, s), ((hasMorseCentre_morseSlot hk t x).isCentre s).1⟩ :=
  fun e he he' ↦
    ⟨(hasMorseCentre_morseSlot hk t x).isCriticalIn_isMorse hk
      (isCriticalIn_morseSlotCentre hk t x) s e he he',
    (isCriticalIn_morseSlotCentre hk t x s e he he').2⟩

/-- The squeezed intervals keep the centres in the slot. -/
theorem slot_markedZoomGrid {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) (s : Canon.TopologicalSimplex L.unop.len)
    (r : Fin (n + 1)) :
    CobordismLow.Sites.slot ((markedZoomGrid hk t z).grid (ContinuousMap.id _) r)
        ((morseSlotCentre hk t z.1.1 s).2 r) s = vertexMap t.1 r := by
  have hc := (hasMorseCentre_morseSlot hk t z.1.1).isCentre s
  refine (slot_morseSqueezeGrid (p := k) (c := morseSlotCentre hk t z.1.1)
    (σ := familyOf (morseSlotFamilies hk t) z.1.1) (hb := markedWindowFactor_mem hk t z)
    (ha := markedRowFactor_mem hk t z) (b := L.unop.len)
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) r s).trans ?_
  exact ((slotAt_eq_iff t z.1.1.1.1 ⟨_, hc.1⟩).1
    ((mem_slotPart_morseStep_iff hk t z.1.1.1).1 z.1.1.2 ⟨_, hc.1⟩ hc)).2 r

/-- The stages of the move of a squeezed family are in the slot. -/
theorem markedMove_mem {L : SimplexCategoryᵒᵖ} (z : (morseSlotMargins hk t).marked.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ hz : (markedZoomInput hk t).moveSweep.value z w ∈
        (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d).obj _,
      (⟨_, hz⟩ : (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d : SSet.{0}).obj (op ⦋b⦌)) ∈
        (Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).obj _ :=
  have h := hasMorseCentre_morseSlot hk t z.1.1
  have hw := isZoomWindow_markedZoomGrid hk t z
  h.mem_slotPart_labelled (L := op ⦋b⦌) ((isZoomCut_morseSqueezedMap hk t z).isPlaced_squeezedMove
    h.isPatchedAround z.1.2.continuous).1 h.isPatchedAround.continuousOn_squeezedTag w hk t
    (0 : Fin 1)
    (fun j ↦ Subsingleton.elim (α := Fin 1) j _) rfl (r := fun _ ↦ 1) continuous_const
    (fun q hq ↦ by simpa using hq.1)
    (fun q hq ↦ (h.isPatchedAround.zoomTimes_one h.isRowCriticalFamily.critical hq.1).symm)
    (fun p ↦ ⟨h.isPatchedAround.zero_mem_coordDomain p.1, by simpa using (hw.scale p.1).1, by
      rw [h.isPatchedAround.coordPoint_zero]
      exact hw.centre_mem p.1⟩)
    (fun _ ↦ rfl) (fun p ↦ (h.isPatchedAround.coordinateFrame_zero p.1).2 _)
    (isCriticalIn_isMorse_morseSlotCentre hk t z.1.1) (slot_markedZoomGrid hk t z)

/-- The stages of the zoom of a marked family are in the slot. -/
theorem markedZoom_mem {L : SimplexCategoryᵒᵖ} (z : (morseSlotMargins hk t).marked.obj L) {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    ∃ hz : (markedZoomInput hk t).zoomSweep.value z w ∈
        (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d).obj _,
      (⟨_, hz⟩ : (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
          (isCentredStep_morseStep hk).mem_of_simplicial d : SSet.{0}).obj (op ⦋b⦌)) ∈
        (Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).obj _ :=
  have h := hasMorseCentre_morseSlot hk t z.1.1
  have hw := isZoomWindow_markedZoomGrid hk t z
  h.mem_slotPart_labelled (L := op ⦋b⦌) (isPlaced_zoomPatches h hw z.1.2.continuous)
    (hw.continuousOn_zoomTag h) w hk t (0 : Fin 1)
    (fun j ↦ Subsingleton.elim (α := Fin 1) j _) rfl (r := fun u ↦ 1 - (u : ℝ)) (by fun_prop)
    (fun q hq ↦ hw.smul_mem hq.1.le ⟨sub_nonneg.2 q.2.2.2.2, sub_le_self _ q.2.2.2.1⟩)
    (fun _ _ ↦ rfl)
    (fun p ↦ ⟨by simpa using (hw.scale p.1).1, by
      rw [h.zoomTimes_origin]
      exact hw.centre_mem p.1⟩)
    (fun p ↦ congrArg (fun y ↦ coordinateFrame (familyOf (morseSlotFamilies hk t) z.1.1)
      (pointMap _ (morseSlotCentre hk t z.1.1)) (y, p.1)) (smul_zero _))
    (fun p ↦ (congrArg (fun y ↦ coordinateTag (familyOf (morseSlotFamilies hk t) z.1.1)
      (pointMap _ (morseSlotCentre hk t z.1.1)) (0 : Fin 1) (y, p.1)) (smul_zero _)).trans
      ((h.isPatchedAround.coordinateFrame_zero p.1).2 _))
    (isCriticalIn_isMorse_morseSlotCentre hk t z.1.1) (slot_markedZoomGrid hk t z)

/-- **The squeezed families move to standard positions**, within the slot. -/
def markedMoveSweep : CobordismLow.Sites.Sweep (morseSlotMargins hk t).marked (morseSlot hk t) :=
  ((markedZoomInput hk t).moveSweep.lift _ fun _ z _ w ↦ (markedMove_mem hk t z w).choose).lift _
    fun _ z _ w ↦ (markedMove_mem hk t z w).choose_spec

/-- **The zoom of the marked families**, within the slot. -/
def markedZoomSweep : CobordismLow.Sites.Sweep (morseSlotMargins hk t).marked (morseSlot hk t) :=
  ((markedZoomInput hk t).zoomSweep.lift _ fun _ z _ w ↦ (markedZoom_mem hk t z w).choose).lift _
    fun _ z _ w ↦ (markedZoom_mem hk t z w).choose_spec

/-- The zoomed data of a marked family are Morse data in the slot. -/
theorem isMorseData_markedData ⦃L : SimplexCategoryᵒᵖ⦄
    (z : (morseSlotMargins hk t).marked.obj L) :
    ((hasMorseCentre_morseSlot hk t z.1.1).zoomData (markedZoomGrid hk t z)).IsMorseData
      ((hasMorseCentre_morseSlot hk t z.1.1).zoomFraming hk
        (isCriticalIn_morseSlotCentre hk t z.1.1)) fun r ↦ vertexMap t.1 r :=
  (isZoomWindow_markedZoomGrid hk t z).isMorseData_zoomData _ hk
    (isCriticalIn_morseSlotCentre hk t z.1.1)
    ((isZoomWindow_markedZoomGrid hk t z).hasSlots_zoomData _ (slot_markedZoomGrid hk t z))

/-- The framings at the centres of the marked families. -/
def markedFramings :
    DimensionOne.SimplexReading (morseSlotMargins hk t).marked (FramingSpace k (n + 1)) where
  read _ z := (hasMorseCentre_morseSlot hk t z.1.1).zoomFraming hk
    (isCriticalIn_morseSlotCentre hk t z.1.1)
  read_map _ _ f z := ContinuousMap.ext fun s ↦
    (hasMorseCentre_morseSlot hk t z.1.1).zoomFraming_piece
    (ZoomInput.isPiece_map (φ := (morseSlotMargins hk t).proj ≫ morseSlotFamilies hk t) f z).1
    (hasMorseCentre_morseSlot hk t ((morseSlot hk t).map f z.1.1))
    (morseSlotCentre_map hk t f z.1.1) hk (isCriticalIn_morseSlotCentre hk t z.1.1)
    (isCriticalIn_morseSlotCentre hk t _) s

/-- **The squeezed families deform to Morse data** within the slot. -/
theorem isHomotopic_morseSqueezedMap_slotDataMap :
    Canon.IsHomotopic (morseSqueezedMap hk t)
      (slotDataMap (isCentredStep_morseStep hk) t (R := markedFramings hk t)
        (isMorseData_markedData hk t)
        fun _ _ f x s ↦ (markedZoomInput hk t).sameAt_zoomData_map f x s) :=
  ((markedMoveSweep hk t).isHomotopic_finish (u := morseSqueezedMap hk t) fun _ z ↦
    Subtype.ext (Subtype.ext (ZoomInput.moveSweep_zero z))).trans
    ((markedZoomSweep hk t).isHomotopic
      (fun _ z ↦ Subtype.ext (Subtype.ext (ZoomInput.moveSweep_one z).symm))
      fun _ z ↦ Subtype.ext (Subtype.ext
        (ZoomInput.zoomSweep_one (Z := markedZoomInput hk t)
          (fun _ x ↦ (isMorseData_markedData hk t x).admissible) z)))

/-- **The reading of a slot of the step of Morse points is a weak equivalence** onto the framings,
at every index up to the dimension. -/
theorem isWeakEquivalence_morseReading_slotPart
    (hW : morseStepSub (isPartProperty_morseStep (n := n) (k := k)) ≤
      criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k) :
    Canon.IsWeakEquivalence
      ((Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).ι ≫
        morseReading hW (isCentredStep_morseStep hk) d) :=
  isWeakEquivalence_morseReading_of_models (isCentredStep_morseStep hk) t hW
    (morseSlotMargins hk t).isWeakEquivalence_proj (isMorseData_markedData hk t)
    (fun _ _ f x s ↦ (markedZoomInput hk t).sameAt_zoomData_map f x s)
    ((isHomotopic_morseSqueezedMap hk t).trans (isHomotopic_morseSqueezedMap_slotDataMap hk t))

end CobordismGeneral.Generation
