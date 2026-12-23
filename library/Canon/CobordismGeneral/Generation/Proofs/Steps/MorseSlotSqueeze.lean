import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Marked
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomSweep

/-!
# The squeezed families of a slot, ready to be zoomed

A marked family of a slot of the Morse step is squeezed to intervals which may be zoomed at the
margin, natural in the simplices.  Its members then consist of the points over the vectors of the
zoomed patch at the first stage, and it is a piece of the family, so it has its values there.
All of it is in the part of the slot, so it is a cut from which the zoom starts.

## Main definitions

* `CobordismGeneral.Generation.markedZoomGrid`: the intervals at the end of the squeeze.
* `CobordismGeneral.Generation.markedZoomInput`: the natural input of the zoom in a slot.

## Main results

* `CobordismGeneral.Generation.isZoomWindow_markedZoomGrid`: they may be zoomed.
* `CobordismGeneral.Generation.markedZoomGrid_map`: they are natural in the simplices.
* `CobordismGeneral.Generation.mem_total_morseSqueezedMap_iff`: the squeezed members are the
  points over the domain of the zoom at its start.
* `CobordismGeneral.Generation.isZoomCut_morseSqueezedMap`: the squeezed families are zoom cuts.
-/

open CategoryTheory Simplicial Opposite Set Metric Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open CobordismGeneral.Sites (gridOf familyOf)
open Local (Index Sub boundary part)

section Member

variable {n m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {k : ℕ}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : C(Canon.TopologicalSimplex a.len, Ambient (n + 1))}

/-- **The squeezed members are the start of the zoom**: over the squeezed span they consist of
the points over the vectors of the zoomed patch at the first stage. -/
theorem HasMorseCentre.mem_span_iff_exists_zoomDomain (h : HasMorseCentre σ c k)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ c k s (ρ s))
    {β α : C(Canon.TopologicalSimplex a.len, ℝ)} (hβ : ∀ s, β s ∈ Ioc (0 : ℝ) 1)
    (hα : ∀ s, α s ∈ Ioc (0 : ℝ) 1) (hβρ : ∀ s, β s = ρ s ^ 5) (hαρ : ∀ s, α s = ρ s ^ 2)
    (s : Canon.TopologicalSimplex a.len) (e : Ambient (n + 1)) :
    (e.2 ∈ (morseSqueezedGrid (foldDir n k) hβ hα (gridOf σ.family.intervals)
        (pointTimes c)).span s ∧ (e, s) ∈ σ.family.total) ↔
      ∃ y, (y, s, (0 : unitInterval)) ∈ zoomDomain σ c k ρ
          (morseSqueezedGrid (foldDir n k) hβ hα (gridOf σ.family.intervals) (pointTimes c)) ∧
        coordPoint σ c (y, s) = e := by
  have hσ := h.isPatchedAround
  have hone : ∀ y, (y, s) ∈ coordDomain σ c →
      zoomTimes σ c k (y, s, 1 - ((0 : unitInterval) : ℝ)) = (coordPoint σ c (y, s)).2 :=
    fun y hy ↦ by
      rw [Set.Icc.coe_zero, sub_zero]
      exact hσ.zoomTimes_one h.isRowCriticalFamily.critical hy
  constructor
  · rintro ⟨hspan, he⟩
    obtain ⟨y, hy, hd, rfl⟩ := h.mem_ball_of_mem_span hρ hβ hα hβρ hαρ he hspan
    exact ⟨y, ⟨mem_ball_zero_iff.1 hy, (hone y hd).symm ▸ hspan⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hspan⟩, rfl⟩
    have hd : (y, s) ∈ coordDomain σ c := by
      simpa using ((hρ s).1.mem_and_surjective (right_mem_Icc.2 zero_le_one) hy.le).1
    exact ⟨hone y hd ▸ hspan, (hσ.coordPoint_spec hd).1⟩

/-- The points over vectors are in the part of the chosen point. -/
theorem IsPatchedAround.mem_part_coordPoint
    {c₀ : Canon.TopologicalSimplex a.len → Ambient (n + 1)} (hσ : IsPatchedAround σ c₀)
    {β : Fin m} {s : Canon.TopologicalSimplex a.len}
    (hc : (c₀ s, s) ∈ σ.family.part β) {y : Coord (n + 1)} (hy : (y, s) ∈ coordDomain σ c₀) :
    (coordPoint σ c₀ (y, s), s) ∈ σ.family.part β := by
  have hseg : ∀ r : unitInterval, ((r : ℝ) • y, s) ∈ coordDomain σ c₀ := fun r ↦
    smul_mem_coordDomain hy (by rw [abs_of_nonneg r.2.1]; exact r.2.2)
  set g : unitInterval → σ.family.total := fun r ↦
    ⟨(coordPoint σ c₀ ((r : ℝ) • y, s), s), (hσ.coordPoint_spec (hseg r)).1⟩
  have hg : Continuous g := by
    refine ((Continuous.congr ((inclLinear (n + 1) (pointBound σ)).continuous.comp
      (hσ.isSmoothAlongFibres_coordPoint.continuousOn.comp_continuous (by fun_prop) hseg))
      fun r ↦ ?_).prodMk continuous_const).subtype_mk _
    exact inclLinear_projLinear_pointBound (hσ.coordPoint_spec (hseg r)).1
  have h := ((Tower.isLocallyConstant_labelAt σ.family).comp_continuous hg)
    |>.apply_eq_of_preconnectedSpace 1 0
  have h₀ : Tower.labelAt σ.family (g 0) = β :=
    Tower.labelAt_eq (by simpa [g, hσ.coordPoint_zero] using hc)
  have := Tower.mem_part_labelAt σ.family (g 1)
  rw [show Tower.labelAt σ.family (g 1) = β from h.trans h₀] at this
  simpa [g] using this

end Member

variable {n k : ℕ} (hk : k ≤ n + 1) {d : Index (n + 1)}
  (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)

/-- The intervals at the end of the squeeze of a marked family. -/
abbrev markedZoomGrid ⦃L : SimplexCategoryᵒᵖ⦄ (z : (morseSlotMargins hk t).marked.obj L) :
    MovingGrid (Canon.TopologicalSimplex L.unop.len) fun i ↦ (d.2.unop i).len :=
  morseSqueezedGrid (foldDir n k) (markedWindowFactor_mem hk t z) (markedRowFactor_mem hk t z)
    (gridOf (familyOf (morseSlotFamilies hk t) z.1.1).family.intervals)
    (pointTimes (morseSlotCentre hk t z.1.1))

/-- **The squeezed intervals may be zoomed** at the margin. -/
theorem isZoomWindow_markedZoomGrid {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) :
    IsZoomWindow (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) k z.1.2
      (zoomBound (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) k)
      (markedZoomGrid hk t z) :=
  (hasMorseCentre_morseSlot hk t z.1.1).isZoomWindow_morseSqueezedGrid
    (fun s ↦ (allowsMargin_marked hk t z s).allowsRowScale) _ _ (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The squeezed intervals are natural** in the simplices. -/
theorem markedZoomGrid_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (morseSlotMargins hk t).marked.obj L) :
    (markedZoomGrid hk t z).comap (Canon.TopologicalSimplex.map f.unop) =
      markedZoomGrid hk t ((morseSlotMargins hk t).marked.map f z) := by
  have hτ : familyOf (morseSlotFamilies hk t) ((morseSlot hk t).map f z.1.1) =
      (familyOf (morseSlotFamilies hk t) z.1.1).reindex some (fun _ ↦ OrderHom.id) f.unop :=
    NatTrans.naturality_apply (morseSlotFamilies hk t) f z.1.1
  have h := morseSqueezeGrid_eq (i₀ := foldDir n k) (markedWindowFactor_mem hk t z)
    (markedRowFactor_mem hk t z)
    (markedWindowFactor_mem hk t ((morseSlotMargins hk t).marked.map f z))
    (markedRowFactor_mem hk t ((morseSlotMargins hk t).marked.map f z))
    (Canon.TopologicalSimplex.map f.unop)
    (D := gridOf (familyOf (morseSlotFamilies hk t) z.1.1).family.intervals)
    (D' := gridOf (familyOf (morseSlotFamilies hk t)
      ((morseSlot hk t).map f z.1.1)).family.intervals)
    (v := pointTimes (morseSlotCentre hk t z.1.1))
    (v' := pointTimes (morseSlotCentre hk t ((morseSlot hk t).map f z.1.1)))
    (fun r i t' ↦ ⟨by rw [hτ]; rfl, by rw [hτ]; rfl⟩)
    (fun t' ↦ congrArg Prod.snd (morseSlotCentre_map hk t f z.1.1 t')) (fun _ ↦ rfl) fun _ ↦ rfl
  exact (congrArg (fun G : MovingGrid _ _ ↦ G.comap ((ContinuousMap.id _).prodMk
    (ContinuousMap.const (Canon.TopologicalSimplex L'.unop.len) (1 : unitInterval)))) h).symm

/-- The intervals of a squeezed family. -/
theorem intervals_morseSqueezedMap {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) :
    (familyOf (morseSlotFamilies hk t) ((morseSqueezedMap hk t).app L z)).family.intervals =
      (markedZoomGrid hk t z).grid (ContinuousMap.id _) :=
  rfl

/-- **The members of a squeezed family** are the points over the vectors of the zoomed patch at
the first stage. -/
theorem mem_total_morseSqueezedMap_iff {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) (e : Ambient (n + 1))
    (s : Canon.TopologicalSimplex L.unop.len) :
    (e, s) ∈
        (familyOf (morseSlotFamilies hk t) ((morseSqueezedMap hk t).app L z)).family.total ↔
      ∃ y, (y, s, (0 : unitInterval)) ∈ zoomDomain (familyOf (morseSlotFamilies hk t) z.1.1)
          (morseSlotCentre hk t z.1.1) k z.1.2 (markedZoomGrid hk t z) ∧
        coordPoint (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) (y, s) =
          e := by
  refine Iff.trans ?_ ((hasMorseCentre_morseSlot hk t z.1.1).mem_span_iff_exists_zoomDomain
    (allowsMargin_marked hk t z) (markedWindowFactor_mem hk t z) (markedRowFactor_mem hk t z)
    (fun _ ↦ rfl) (fun _ ↦ rfl) s e)
  exact (morseSqueezeSweep_finish
    ((isCentredStep_morseStep hk).slotFamilies t (morseSlotMargins hk t).proj) k
    (fun _ z ↦ morseSlotCentre hk t z.1.1) (markedWindowFactor hk t) (markedRowFactor hk t)
    (fun _ z ↦ markedWindowFactor_mem hk t z) (fun _ z ↦ markedRowFactor_mem hk t z)
    (fun _ z ↦ isCentre_iff_morseSlotCentre hk t z.1.1)
    (fun _ _ f z ↦ morseSlotCentre_map hk t f z.1.1) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ z s ↦ (hasMorseCentre_morseSlot hk t z.1.1).hasNarrowFold
      (allowsMargin_marked hk t z s)) z).2 e s

/-- A squeezed family is a piece of its family, with the same values. -/
theorem isPiece_morseSqueezedMap {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) :
    Stage.IsPiece 0 (familyOf (morseSlotFamilies hk t) z.1.1)
      (familyOf (morseSlotFamilies hk t) ((morseSqueezedMap hk t).app L z))
      (ContinuousMap.id _) :=
  Sites.isPiece_regrid _

/-- The centres are in the part of the slot. -/
theorem morseSlotCentre_mem_part {L : SimplexCategoryᵒᵖ} (x : (morseSlot hk t).obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    (morseSlotCentre hk t x s, s) ∈
      (familyOf (morseSlotFamilies hk t) x).family.part (offLabel t) := by
  have hc := (hasMorseCentre_morseSlot hk t x).isCentre s
  exact ((slotAt_eq_iff t x.1.1 ⟨_, hc.1⟩).1
    ((mem_slotPart_morseStep_iff hk t x.1).1 x.2 ⟨_, hc.1⟩ hc)).1

/-- **The squeezed families are cuts from which the zoom starts**, in the part of the slot. -/
theorem isZoomCut_morseSqueezedMap {L : SimplexCategoryᵒᵖ}
    (z : (morseSlotMargins hk t).marked.obj L) :
    IsZoomCut (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) z.1.2
      (markedZoomGrid hk t z) (offLabel t)
      (familyOf (morseSlotFamilies hk t) ((morseSqueezedMap hk t).app L z)) where
  intervals := intervals_morseSqueezedMap hk t z
  piece := isPiece_morseSqueezedMap hk t z
  mem_total_iff e s :=
    (mem_total_morseSqueezedMap_iff hk t z e s).trans <|
      ((hasMorseCentre_morseSlot hk t z.1.1).mem_span_iff_exists_zoomDomain
        (allowsMargin_marked hk t z) (markedWindowFactor_mem hk t z) (markedRowFactor_mem hk t z)
        (fun _ ↦ rfl) (fun _ ↦ rfl) s e).symm.trans and_comm
  exists_coord e s he := by
    obtain ⟨y, hy, rfl⟩ := (mem_total_morseSqueezedMap_iff hk t z e s).1 he
    exact ⟨y, mem_ball_zero_iff.2 hy.1, by
      simpa using (isZoomWindow_markedZoomGrid hk t z).smul_mem hy.1.le
        (right_mem_Icc.2 zero_le_one), rfl⟩
  part_eq γ hγ := eq_empty_iff_forall_notMem.2 fun ⟨e, s⟩ hp ↦ by
    obtain ⟨y, hy, rfl⟩ := (mem_total_morseSqueezedMap_iff hk t z e s).1
      (mem_iUnion.2 ⟨γ, hp⟩)
    have hσ := (hasMorseCentre_morseSlot hk t z.1.1).isPatchedAround
    exact disjoint_left.1
      ((familyOf (morseSlotFamilies hk t) z.1.1).family.disjoint hγ) hp.2
      (hσ.mem_part_coordPoint (morseSlotCentre_mem_part hk t z.1.1 s) (by
        simpa using (isZoomWindow_markedZoomGrid hk t z).smul_mem hy.1.le
          (right_mem_Icc.2 zero_le_one)))

/-- **The natural input of the zoom** on the marked families of a slot. -/
def markedZoomInput :
    ZoomInput k ((morseSlotMargins hk t).proj ≫ morseSlotFamilies hk t)
      (morseSqueezedMap hk t ≫ morseSlotFamilies hk t) where
  centre _ z := morseSlotCentre hk t z.1.1
  scale _ z := z.1.2
  bound _ z := zoomBound (familyOf (morseSlotFamilies hk t) z.1.1) (morseSlotCentre hk t z.1.1) k
  grid _ z := markedZoomGrid hk t z
  colour := offLabel t
  hasCentre _ z := hasMorseCentre_morseSlot hk t z.1.1
  window _ z := isZoomWindow_markedZoomGrid hk t z
  cut _ z := isZoomCut_morseSqueezedMap hk t z
  centre_map _ _ f z s := morseSlotCentre_map hk t f z.1.1 s
  scale_map _ _ _ _ _ := rfl
  grid_map _ _ f z := markedZoomGrid_map hk t f z

end CobordismGeneral.Generation
