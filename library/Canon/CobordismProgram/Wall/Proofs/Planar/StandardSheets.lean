import Canon.CobordismProgram.Strata.Proofs.WallShear.Local
import Canon.CobordismProgram.Wall.Proofs.Planar.SheetMap
import Canon.CobordismProgram.Wall.Proofs.Planar.StandardTimes

/-!
# Sheets with rising walls straightened to those of their heights

A height with bounded values gives a standard sheet: the graph of the height in the first
coordinate, framed over the unit times.  A sheet with a rising wall is straightened to the standard
one of its height: the other coordinates shrink linearly and the times follow their path to the
unit ones, which keeps the grid and the height.  The sheets with rising walls form Kan complexes.

## Main definitions

* `CobordismProgram.Walls.Planar.IsRisingData D`: graph data of a sheet with a rising wall.
* `CobordismProgram.Walls.Planar.standardData`: the standard sheet of a height.
* `CobordismProgram.Walls.Planar.straightenData`: the straightening.

## Main results

* `CobordismProgram.Walls.Planar.mem_risingSheets_bordism`: membership by graph data.
* `CobordismProgram.Walls.Planar.kanComplex_risingSheets`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value Local.Index)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (IsAdmissible sideSub mem_pull_sideSub)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {m : ℕ} {q : (Fin 2 → SimplexCategory)ᵒᵖ} {a b : SimplexCategory}

/-- The sheets with rising walls are the rising planar surfaces determined by their times. -/
theorem mem_risingSheets_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    {x : ((Opens.fieldBord (frameType 2 2)).obj d).obj L} :
    risingSheets.Mem x ↔ (sideSub risingPlanarSide).Mem x ∧
      InjOn timeParam (StructuredFamily.family
        (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _)).total :=
  ⟨fun h ↦ ⟨h.2, ((mem_singleSub_sheetParts_iff isPointProperty_risingPlanarPoint
      exists_mem_of_risingPlanarPoint).1 h.1).2⟩,
    fun h ↦ ⟨(mem_singleSub_sheetParts_iff isPointProperty_risingPlanarPoint
      exists_mem_of_risingPlanarPoint).2 ⟨fun p ↦ ⟨(h.1.1 p).1.2, (h.1.1 p).2⟩, h.2⟩, h.1⟩⟩

/-- **The sheets with rising walls form Kan complexes.** -/
theorem kanComplex_risingSheets (d : Local.Index 2) :
    SSet.KanComplex (risingSheets.set d : SSet.{0}) := by
  have : SSet.KanComplex ((Opens.fieldBord (frameType 2 2)).obj d) :=
    Canon.kanComplex_fieldStructure (frameType 2 2) (Bridge.toCanonGamma.obj d.1, d.2)
  refine (Stage.fieldPullbacks (frameType 2 2)).kanComplex_of_pointwise _ fun {l} x ↦ ?_
  let x' : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ := x
  constructor
  · refine fun h s ↦ mem_risingSheets_iff.2
      ⟨mem_pull_sideSub _ _ (mem_risingSheets_iff.1 h).1, fun p hp p' hp' e ↦ ?_⟩
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 e
    have key := (mem_risingSheets_iff.1 h).2
      ((Stage.isPiece_pullField 0 x' (ContinuousMap.const _ s)).mem_total p hp)
      ((Stage.isPiece_pullField 0 x' (ContinuousMap.const _ s)).mem_total p' hp') (Prod.ext ht rfl)
    exact Prod.ext (congrArg Prod.fst key :) hs
  · intro h
    refine mem_risingSheets_iff.2
      ⟨Strata.isAdmissible_of_atParam x' fun s ↦ (mem_risingSheets_iff.1 (h s)).1,
        fun p hp p' hp' e ↦ ?_⟩
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 e
    have hmem : ∀ r ∈ x'.family.total, r.2 = p.2 →
        ((r.1, stdSimplex.vertex 0) : Point 2 0) ∈ (Generic.atParam x' p.2).family.total := by
      intro r hr hrs
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hr
      exact mem_iUnion.2 ⟨β, show (r.1, p.2) ∈ x'.family.part β by rw [← hrs]; exact hβ⟩
    have key := (mem_risingSheets_iff.1 (h p.2)).2 (hmem p hp rfl) (hmem p' hp' hs.symm)
      (Prod.ext ht rfl)
    exact Prod.ext (congrArg Prod.fst key :) hs

/-- Graph data of a sheet with a rising wall: the first coordinate is a height and the times are
good for it. -/
structure IsRisingData (D : GraphData 2 m (fun i ↦ (q.unop i).len) a) : Prop where
  /-- The first coordinate is a height. -/
  isSheetHeight : IsSheetHeight D.grid fun z ↦ D.map z 0
  /-- The times are good. -/
  isGoodTimes : ∀ z ∈ D.grid.box, IsGoodTimes (D.map z 0)
    (timeSlope 0 (fun z ↦ D.map z 0) z) (timeSlope 1 (fun z ↦ D.map z 0) z) (D.times z)

/-- Changing a height to one with the same values over the box keeps the slopes. -/
theorem timeSlope_congr {l : ℕ} {F G : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}
    {U : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hU : IsOpen U) (h : EqOn F G U) (i : Fin 2)
    {z : (Fin 2 → ℝ) × TopologicalSimplex l} (hz : z ∈ U) : timeSlope i F z = timeSlope i G z :=
  congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
    (eventuallyEq_slice_of_eqOn hU h hz).fderiv_eq

/-- **Rising data give a sheet with a rising wall.** -/
theorem mem_risingSheets_bordism {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    {D : GraphData 2 d.1 (fun i ↦ (d.2.unop i).len) L.unop} (hD : IsRisingData (q := d.2) D) :
    risingSheets.Mem (d := d) (l := L) D.bordism := by
  set σ : StructuredFamily (fieldStructure (frameType 2 2)) d.1 (fun i ↦ (d.2.unop i).len)
    L.unop := D.bordism
  have hp₀ : ∀ p : σ.family.total, D.label.isSome ∧ timeParam p.1 ∈ D.grid.box :=
    fun p ↦ ⟨(D.mem_total_iff.1 p.2).1, (D.mem_total_iff.1 p.2).2.1⟩
  have hx : ∀ p : σ.family.total, p.1.1.1 0 = D.map (timeParam p.1) 0 :=
    fun p ↦ congrFun (D.mem_total_iff.1 p.2).2.2 0
  have hH : ∀ p : σ.family.total, ∀ i,
      timeSlope i (sheetHeight σ) (timeParam p.1) =
        timeSlope i (fun z ↦ D.map z 0) (timeParam p.1) := fun p i ↦
    timeSlope_congr D.grid.isOpen_box
      (fun z hz ↦ congrFun (D.sheetValues_bordism 0 unitTimes (hp₀ p).1 hz).1 0) i (hp₀ p).2
  have hdiff : ∀ (p : σ.family.total) i, wallDiff (Opens.value σ p) i =
      D.times (timeParam p.1) i 0 * timeSlope 0 (fun z ↦ D.map z 0) (timeParam p.1) +
        D.times (timeParam p.1) i 1 * timeSlope 1 (fun z ↦ D.map z 0) (timeParam p.1) :=
    fun p i ↦ by
      rw [← hH, ← hH]
      exact wallDiff_value_eq (q := d.2) D.isSheet p i
  have hg := fun p : σ.family.total ↦ hD.isGoodTimes _ (hp₀ p).2
  have hdet : ∀ p, timesPositive σ p := fun p ↦ (hg p).det_pos
  have hin : ∀ p, wallInward σ p := fun p h0 ↦ by
    change 0 < wallDiff (Opens.value σ p) 1
    rw [hdiff]
    exact (hg p).inward (hx p ▸ h0)
  have hgood : ∀ p, wallGood σ p := fun p h0 ↦ by
    refine ((hg p).good (hx p ▸ h0)).imp id fun hb ↦ ?_
    change 0 < (Opens.value σ p 0).2 (Fin.last 1) * wallSlope (Opens.value σ p)
    rw [(planeDet_value_eq (q := d.2) D.isSheet p).2, hH,
      show Fin.last 1 = (1 : Fin 2) from rfl, D.snd_value_bordism]
    have h₂ : 0 < timesDet (Opens.value σ p) := hdet p
    have e : 0 < -(D.times (timeParam p.1) 0 1 *
        timeSlope 0 (fun z ↦ D.map z 0) (timeParam p.1)) * timesDet (Opens.value σ p) :=
      mul_pos (neg_pos.2 hb) h₂
    linarith
  refine mem_risingSheets_iff.2 ⟨⟨fun p ↦ ⟨⟨⟨hin p, fun h0 ↦ ⟨hdet p, hgood p h0⟩⟩,
    hdet p, (hg p).upper, hgood p⟩, fun h0 ↦ ?_⟩, fun i j p hp h0 ↦ ?_⟩, D.injOn_timeParam⟩
  · rw [(planeDet_value_eq (q := d.2) D.isSheet p).1]
    erw [hH p]
    exact mul_pos (hD.isSheetHeight.rises _ (hp₀ p).2 (hx p ▸ h0)) (hdet p)
  · have hz : D.map (timeParam p.1) 0 = 0 := hx p ▸ h0
    fin_cases i
    · exact absurd hz (hD.isSheetHeight.cut₀ _ (hp₀ p).2 j hp)
    · refine (surjectsOntoWallTimesFrom_one_iff p).2 ?_
      change wallSlope (Opens.value σ p) ≠ 0
      rw [(planeDet_value_eq (q := d.2) D.isSheet p).2]
      erw [hH p]
      exact mul_ne_zero (neg_ne_zero.2 (hD.isSheetHeight.cut₁ _ (hp₀ p).2 j hp hz))
        (hdet p).ne'

/-- The position with a given first coordinate and no others. -/
def axisPoint (x : ℝ) : ℕ → ℝ := fun j ↦ if j = 0 then x else 0

/-- The unit times are good. -/
theorem isGoodTimes_unitTimes {x p r : ℝ} (hr : x = 0 → 0 < r) :
    IsGoodTimes x p r unitTimes :=
  ⟨by simp [unitTimes], by simp [unitTimes], fun hx ↦ by simpa [unitTimes] using hr hx,
    fun _ ↦ by simp [unitTimes]⟩

/-- The standard sheet of a bounded height, with a label or none. -/
def standardData {I : IntervalGrid (fun i ↦ (q.unop i).len) a.len}
    {F : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ} (hF : IsSheetHeight I F)
    (hb : Bornology.IsBounded (F '' I.box)) (β : Option (Fin m)) :
    GraphData 2 m (fun i ↦ (q.unop i).len) a where
  grid := I
  label := β
  map z := axisPoint (F z)
  times _ := unitTimes
  isGraphMap := by
    refine ⟨⟨1, fun z _ j hj ↦ if_neg (by omega), ?_⟩, ?_⟩
    · refine (hF.smooth.comp_left (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.id ℝ ℝ)).congr I.isOpen_box fun z _ ↦ funext fun j ↦ ?_
      simp [axisPoint, Fin.fin_one_eq_zero j]
    · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
      by_cases hj : j = 0
      · refine hb.subset ?_
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by simp [axisPoint, hj]⟩
      · refine (Bornology.isBounded_singleton (x := (0 : ℝ))).subset ?_
        rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
        simp [axisPoint, hj]
  continuousOn_times := continuousOn_const
  linearIndependent _ _ := linearIndependent_unitTimes

/-- Standard sheets are sheets with rising walls. -/
theorem isRisingData_standardData {I : IntervalGrid (fun i ↦ (q.unop i).len) a.len}
    {F : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ} (hF : IsSheetHeight I F)
    (hb : Bornology.IsBounded (F '' I.box)) (β : Option (Fin m)) :
    IsRisingData (standardData hF hb β) := by
  have e : (fun z ↦ (standardData hF hb β).map z 0) = F :=
    funext fun z ↦ by simp [standardData, axisPoint]
  refine ⟨by rw [e]; exact hF, fun z hz ↦ ?_⟩
  rw [e, congrFun e z]
  exact isGoodTimes_unitTimes (hF.rises z hz)

variable {σ : StructuredFamily (fieldStructure (frameType 2 2)) m (fun i ↦ (q.unop i).len) b}

/-- The times of a labelled sheet with a rising wall are good for its height. -/
theorem isGoodTimes_sheetTimes (hσ : IsAdmissible risingPlanarSide σ) (h : IsSheet σ)
    (hl : (sheetLabel σ).isSome) {z : (Fin 2 → ℝ) × TopologicalSimplex b.len}
    (hz : z ∈ σ.family.intervals.box) :
    IsGoodTimes (sheetHeight σ z) (timeSlope 0 (sheetHeight σ) z)
      (timeSlope 1 (sheetHeight σ) z) (sheetTimes unitTimes σ z) := by
  obtain ⟨p, rfl, e⟩ := exists_point_sheetHeight h hl hz
  rw [h.sheetTimes_timeParam p, e]
  have hp := hσ.1 p
  have hdet : 0 < timesDet (Opens.value σ p) := hp.1.2.1
  refine ⟨hdet, hp.1.2.2.1, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := hp.1.1.1 h0
    change 0 < wallDiff (Opens.value σ p) 1 at this
    rw [wallDiff_value_eq h p] at this
    exact this
  · refine (hp.1.2.2.2 h0).imp id fun hb ↦ ?_
    rw [(planeDet_value_eq h p).2] at hb
    change 0 < frameTimes σ p 0 1 * _ at hb
    have e₂ : 0 < -(frameTimes σ p 0 1 * timeSlope 0 (sheetHeight σ) (timeParam p.1)) *
        timesDet (Opens.value σ p) := by linarith
    exact neg_pos.1 ((mul_pos_iff_of_pos_right hdet).1 e₂)

/-- **The straightening** of a labelled sheet with a rising wall, by an amount at each
parameter. -/
def straightenData (hσ : IsAdmissible risingPlanarSide σ) (h : IsSheet σ)
    (hl : (sheetLabel σ).isSome) (u : C(TopologicalSimplex b.len, unitInterval)) :
    GraphData 2 m (fun i ↦ (q.unop i).len) b where
  grid := σ.family.intervals
  label := sheetLabel σ
  map z j := if j = 0 then sheetHeight σ z else (1 - (u z.2 : ℝ)) * sheetMap 0 σ z j
  times z := timesPath (sheetHeight σ z) (timeSlope 0 (sheetHeight σ) z)
    (timeSlope 1 (sheetHeight σ) z) (u z.2) (sheetTimes unitTimes σ z)
  isGraphMap := by
    have hG := h.isGraphMap (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩
    obtain ⟨N₀, hN₀, hs⟩ := hG.exists_smooth
    refine ⟨⟨max 1 N₀, fun z hz j hj ↦ ?_, ?_⟩, ?_⟩
    · simp [show j ≠ 0 by omega, hN₀ z hz j ((le_max_right _ _).trans hj)]
    · let E : (Fin N₀ → ℝ) →L[ℝ] (Fin (max 1 N₀) → ℝ) := ContinuousLinearMap.pi fun j ↦
        if hj : (j : ℕ) < N₀ then ContinuousLinearMap.proj ⟨j, hj⟩ else 0
      have hs' : IsSmoothAlongFibres
          (fun z ↦ fun j : Fin (max 1 N₀) ↦ sheetMap 0 σ z j) σ.family.intervals.box := by
        refine (hs.comp_left E).congr σ.family.intervals.isOpen_box fun z hz ↦ funext fun j ↦ ?_
        by_cases hj : (j : ℕ) < N₀
        · simp [E, hj]
        · simp [E, hj, hN₀ z hz j (not_lt.1 hj)]
      have hu : IsSmoothAlongFibres
          (fun z : (Fin 2 → ℝ) × TopologicalSimplex b.len ↦ (u z.2 : ℝ))
            σ.family.intervals.box :=
        IsSmoothAlongFibres.of_contDiff_param (g := fun x : (Fin 2 → ℝ) × ℝ ↦ x.2) contDiff_snd
          (continuous_subtype_val.comp u.continuous) _
      refine IsSmoothAlongFibres.comp_contDiff
        (g := fun x : (Fin (max 1 N₀) → ℝ) × ℝ ↦
          fun j : Fin (max 1 N₀) ↦ if (j : ℕ) = 0 then x.1 j else (1 - x.2) * x.1 j) ?_
            (hs'.prodMk hu)
        σ.family.intervals.isOpen_box |>.congr σ.family.intervals.isOpen_box fun z _ ↦
          funext fun j ↦ ?_
      · exact contDiff_pi.2 fun j ↦ by split_ifs <;> fun_prop
      · by_cases hj : (j : ℕ) = 0 <;> simp [hj, sheetHeight]
    · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
      obtain ⟨R, hR⟩ := ((Bornology.forall_isBounded_image_eval_iff.2 hG.bounded) j).exists_norm_le
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, ?_⟩
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hv := hR _ (mem_image_of_mem _ (mem_image_of_mem _ hz))
      rw [mem_closedBall_zero_iff]
      simp only [Function.eval] at hv ⊢
      by_cases hj : j = 0
      · subst hj
        rwa [if_pos rfl]
      · rw [if_neg hj, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hv
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (u z.2).2.2)]
        linarith [(u z.2).2.1]
  continuousOn_times := by
    have hs := (isSmoothAlongFibres_sheetHeight h).1
    have hF := hs.continuousOn
    have hd : ∀ i, ContinuousOn (fun z ↦ timeSlope i (sheetHeight σ) z) σ.family.intervals.box :=
      fun i ↦ (hs.fibreDeriv σ.family.intervals.isOpen_box).continuousOn.clm_apply
        continuousOn_const
    exact continuousOn_timesPath hF (hd 0) (hd 1)
      ((continuous_subtype_val.comp (u.continuous.comp continuous_snd)).continuousOn)
      (h.continuousOn_sheetTimes ⟨0, fun _ _ ↦ rfl⟩)
      (fun z hz ↦ (isSheetHeight_sheetHeight hσ h hl).rises z hz)
      fun z hz ↦ isGoodTimes_sheetTimes hσ h hl hz
  linearIndependent z hz := by
    have hd := (isGoodTimes_timesPath ((isSheetHeight_sheetHeight hσ h hl).rises z hz)
      (isGoodTimes_sheetTimes hσ h hl hz) (u z.2)).det_pos
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    set A := timesPath (sheetHeight σ z) (timeSlope 0 (sheetHeight σ) z)
      (timeSlope 1 (sheetHeight σ) z) (u z.2) (sheetTimes unitTimes σ z)
    have e₀ := congrFun hc 0
    have e₁ := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e₀ e₁
    have k₀ : c 0 * (A 0 0 * A 1 1 - A 1 0 * A 0 1) = 0 := by
      linear_combination (A 1 1) * e₀ - (A 1 0) * e₁
    have k₁ : c 1 * (A 0 0 * A 1 1 - A 1 0 * A 0 1) = 0 := by
      linear_combination (A 0 0) * e₁ - (A 0 1) * e₀
    fin_cases i
    · exact (mul_eq_zero.1 k₀).resolve_right hd.ne'
    · exact (mul_eq_zero.1 k₁).resolve_right hd.ne'

variable (hσ : IsAdmissible risingPlanarSide σ) (h : IsSheet σ) (hl : (sheetLabel σ).isSome)

/-- The straightening stays among sheets with rising walls. -/
theorem isRisingData_straightenData (u : C(TopologicalSimplex b.len, unitInterval)) :
    IsRisingData (straightenData hσ h hl u) := by
  have e : (fun z ↦ (straightenData hσ h hl u).map z 0) = sheetHeight σ :=
    funext fun z ↦ by simp [straightenData]
  have hF := isSheetHeight_sheetHeight hσ h hl
  refine ⟨by rw [e]; exact hF, fun z hz ↦ ?_⟩
  rw [e, congrFun e z]
  exact isGoodTimes_timesPath (hF.rises z hz) (isGoodTimes_sheetTimes hσ h hl hz) _

/-- The straightening starts at the sheet. -/
theorem bordism_straightenData_zero {u : C(TopologicalSimplex b.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 0) : (straightenData hσ h hl u).bordism = σ := by
  refine Eq.trans (GraphData.bordism_ext _ (E := unitData h) rfl rfl fun z _ _ ↦ ⟨?_, ?_⟩)
    (h.bordism_data _ _)
  · funext j
    by_cases hj : j = 0
    · subst hj
      rfl
    · simp [straightenData, IsSheet.data, hj, hu]
  · simp [straightenData, IsSheet.data, hu, timesPath_zero]

/-- The straightening ends at the standard sheet of the height. -/
theorem bordism_straightenData_one {u : C(TopologicalSimplex b.len, unitInterval)}
    (hu : ∀ s, (u s : ℝ) = 1) :
    (straightenData hσ h hl u).bordism = (standardData (isSheetHeight_sheetHeight hσ h hl)
      (isSmoothAlongFibres_sheetHeight h).2 (sheetLabel σ)).bordism :=
  GraphData.bordism_ext _ rfl rfl fun z _ _ ↦
    ⟨funext fun j ↦ by by_cases hj : j = 0 <;> simp [straightenData, standardData,
      axisPoint, hj, hu],
      by simp [straightenData, standardData, hu, timesPath_one]; rfl⟩

/-- The height of a pulled back sheet is the pulled back height. -/
theorem sheetHeight_reindex (h : IsSheet σ) (hl : (sheetLabel σ).isSome) (f : a ⟶ b) :
    EqOn (sheetHeight (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f))
      (fun z ↦ sheetHeight σ (z.1, TopologicalSimplex.map f z.2))
      (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) f).box := fun _ hz ↦
  congrFun (h.sheetValues_reindex f (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩ linearIndependent_unitTimes
    hl hz).1 0

/-- **The straightening is natural in the parameters.** -/
theorem reindex_straightenData (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b)
    (hσ' : IsAdmissible risingPlanarSide
      (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f))
    (h' : IsSheet (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f))
    (hl' : (sheetLabel (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f)).isSome) :
    StructuredFamily.reindex (straightenData hσ h hl u).bordism some (fun _ ↦ OrderHom.id) f =
      (straightenData hσ' h' hl' (u.comp (TopologicalSimplex.map f))).bordism := by
  rw [GraphData.reindex_bordism]
  refine GraphData.bordism_ext _ rfl ?_ fun z hz _ ↦ ?_
  · change (sheetLabel σ).bind some = sheetLabel _
    rw [h.sheetLabel_reindex]
    cases sheetLabel σ <;> rfl
  obtain ⟨hG, hA⟩ := h.sheetValues_reindex f (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩
    linearIndependent_unitTimes hl hz
  have hH := sheetHeight_reindex h hl f
  have hsl : ∀ i, timeSlope i (sheetHeight (StructuredFamily.reindex σ some
      (fun _ ↦ OrderHom.id) f)) z =
      timeSlope i (sheetHeight σ) (z.1, TopologicalSimplex.map f z.2) := fun i ↦
    timeSlope_congr (IntervalGrid.isOpen_box _) hH i hz
  refine ⟨funext fun j ↦ ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      exact (hH hz).symm
    · simp [straightenData, GraphData.reindex, hj, hG]
  · simp [straightenData, GraphData.reindex, hA, hH hz, hsl]

end CobordismProgram.Walls.Planar
