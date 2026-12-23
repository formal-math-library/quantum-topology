import Canon.CobordismProgram.Chains.Proofs.Basic
import Canon.CobordismProgram.Wall.Proofs.Planar.RisingRegion
import Canon.CobordismProgram.Wall.Proofs.Planar.SheetReading
import Canon.CobordismProgram.Wall.Proofs.Planar.SheetSections

/-!
# Sheets with rising walls read as chains

The first coordinate of a sheet with a rising wall, as a function of times and parameters over the
box, is a height: at its zeros the slopes are the rise and the slope along the wall of the frame,
each over the determinant of the times.  So a sheet reads as the chain of its height with the
label of the sheet, or as nothing when it is empty, naturally in the index and the simplex.

## Main definitions

* `CobordismProgram.Walls.Planar.sheetHeight σ`: the first coordinate of a sheet over the box.
* `CobordismProgram.Walls.Planar.sheetElement`: the chain with a label read from a sheet.
* `CobordismProgram.Walls.Planar.sheetsToChains`: the map to the diagram of chains.

## Main results

* `CobordismProgram.Walls.Planar.isSheetHeight_sheetHeight`, `sheetElement_bordism`.
* `CobordismProgram.Walls.Planar.sheetElement_reindex`: naturality.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value Local.Index)
open CobordismLow.DimensionOne.Lists (labelMap)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (IsAdmissible sideSub)
open CobordismProgram.Chains (Chain Element chainsDiagram)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {m m' : ℕ} {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} {a b : SimplexCategory}

/-- The unit times. -/
def unitTimes (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

/-- The unit times are independent. -/
theorem linearIndependent_unitTimes : LinearIndependent ℝ unitTimes :=
  Pi.linearIndependent_single_one (Fin 2) ℝ

/-- The first coordinate of a sheet over times and parameters. -/
def sheetHeight {k : Fin 2 → ℕ} (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a)
    (z : (Fin 2 → ℝ) × TopologicalSimplex a.len) : ℝ :=
  sheetMap 0 σ z 0

variable {σ : StructuredFamily (fieldStructure (frameType 2 2)) m (fun i ↦ (q.unop i).len) a}

/-- A family with independent positive times determined by them is a sheet. -/
theorem isSheet_of_timesPositive (hdet : ∀ p : σ.family.total, timesPositive σ p)
    (hinj : InjOn timeParam σ.family.total) : IsSheet σ where
  linearIndependent p := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have h : 0 < timesDet (Opens.value σ p) := hdet p
    have e₀ := congrFun hc 0
    have e₁ := congrFun hc 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      frameTimes] at e₀ e₁
    simp only [timesDet] at h
    have k₀ : c 0 * timesDet (Opens.value σ p) = 0 := by
      simp only [timesDet]
      linear_combination ((Opens.value σ p 1).2 1) * e₀ - ((Opens.value σ p 1).2 0) * e₁
    have k₁ : c 1 * timesDet (Opens.value σ p) = 0 := by
      simp only [timesDet]
      linear_combination ((Opens.value σ p 0).2 0) * e₁ - ((Opens.value σ p 0).2 1) * e₀
    have hne : timesDet (Opens.value σ p) ≠ 0 := by
      simp only [timesDet]
      exact h.ne'
    fin_cases i
    · exact (mul_eq_zero.1 k₀).resolve_right hne
    · exact (mul_eq_zero.1 k₁).resolve_right hne
  injOn := hinj

/-- A sheet with a rising wall is a sheet. -/
theorem isSheet_of_mem_risingSheets {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    {x : ((Opens.fieldBord (frameType 2 2)).obj d).obj L} (hx : risingSheets.Mem x) :
    IsSheet (x : StructuredFamily (fieldStructure (frameType 2 2)) d.1
      (fun i ↦ (d.2.unop i).len) L.unop) :=
  isSheet_of_timesPositive (fun p ↦ (hx.2.1 p).1.2.1)
    ((mem_singleSub_sheetParts_iff isPointProperty_risingPlanarPoint
      exists_mem_of_risingPlanarPoint).1 hx.1).2

/-- The first coordinates of a frame of a sheet are the slopes of its height along its times. -/
theorem wallDiff_value_eq (h : IsSheet σ) (p : σ.family.total) (i : Fin 2) :
    wallDiff (Opens.value σ p) i =
      (Opens.value σ p i).2 0 * timeSlope 0 (sheetHeight σ) (timeParam p.1) +
        (Opens.value σ p i).2 1 * timeSlope 1 (sheetHeight σ) (timeParam p.1) := by
  have hl : (sheetLabel σ).isSome := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    simp [h.sheetLabel_eq_some_iff.2 ⟨p.1, hβ⟩]
  have hG := h.isGraphMap (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩
  have hv := ((σ.str : TangentField _ σ.family.total).isAdmissible p).2 i
  rw [congrArg (fun T ↦ verticalTangent T p.1) (h.total_eq (x₀ := 0) hl),
    hG.mem_verticalTangent_iff ((h.total_eq (x₀ := 0) hl) ▸ p.2)] at hv
  have e : (Opens.value σ p i).1 0 =
      fibreDeriv (sheetHeight σ) (timeParam p.1) (Opens.value σ p i).2 := congrArg (·.1 0) hv
  change (Opens.value σ p i).1 0 = _
  rw [e]
  conv_lhs => rw [pi_eq_sum_univ' (Opens.value σ p i).2]
  simp [Fin.sum_univ_two, timeSlope]

/-- The rise and the slope along the wall of the frame of a sheet. -/
theorem planeDet_value_eq (h : IsSheet σ) (p : σ.family.total) :
    planeDet (timesRow 0 (Opens.value σ p)) (wallDiff (Opens.value σ p)) =
        timeSlope 1 (sheetHeight σ) (timeParam p.1) * timesDet (Opens.value σ p) ∧
      wallSlope (Opens.value σ p) =
        -timeSlope 0 (sheetHeight σ) (timeParam p.1) * timesDet (Opens.value σ p) := by
  refine ⟨?_, ?_⟩
  · simp only [planeDet, timesRow, wallDiff_value_eq h p, timesDet]
    ring
  · simp only [wallSlope, wallDiff_value_eq h p, timesDet, lastTimes,
      show Fin.last 1 = (1 : Fin 2) from rfl]
    ring

/-- A sheet with a label is over each time and parameter of its box. -/
theorem exists_point_sheetHeight (h : IsSheet σ) (hl : (sheetLabel σ).isSome)
    {z : (Fin 2 → ℝ) × TopologicalSimplex a.len} (hz : z ∈ σ.family.intervals.box) :
    ∃ p : σ.family.total, timeParam p.1 = z ∧ sheetHeight σ z = p.1.1.1 0 := by
  obtain ⟨p, rfl⟩ := h.exists_overPoint hl hz
  exact ⟨p, rfl, congrFun (h.sheetMap_timeParam p) 0⟩

/-- The height of a sheet is smooth along the times and bounded. -/
theorem isSmoothAlongFibres_sheetHeight (h : IsSheet σ) :
    IsSmoothAlongFibres (sheetHeight σ) σ.family.intervals.box ∧
      Bornology.IsBounded (sheetHeight σ '' σ.family.intervals.box) := by
  obtain ⟨⟨N, hN, hs⟩, hb⟩ := h.isGraphMap (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩
  refine ⟨?_, ((Bornology.forall_isBounded_image_eval_iff.2 hb) 0).subset ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hpos
    · exact (IsSmoothAlongFibres.of_contDiff (g := fun _ : Fin 2 → ℝ ↦
        (0 : ℝ)) contDiff_const).congr
        σ.family.intervals.isOpen_box fun z hz ↦ hN z hz 0 le_rfl
    · exact hs.comp_left (ContinuousLinearMap.proj ⟨0, hpos⟩ : (Fin N → ℝ) →L[ℝ] ℝ)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mem_image_of_mem _ hz, rfl⟩

/-- **The height of a sheet with a rising wall is a sheet height.** -/
theorem isSheetHeight_sheetHeight (hσ : IsAdmissible risingPlanarSide σ)
    (h : IsSheet σ) (hl : (sheetLabel σ).isSome) :
    IsSheetHeight σ.family.intervals (sheetHeight σ) where
  smooth := (isSmoothAlongFibres_sheetHeight h).1
  rises z hz h0 := by
    obtain ⟨p, rfl, e⟩ := exists_point_sheetHeight h hl hz
    have := (hσ.1 p).2 (e ▸ h0)
    rw [(planeDet_value_eq h p).1] at this
    exact (mul_pos_iff_of_pos_right (hσ.1 p).1.2.1).1 this
  cut₀ z hz i hi h0 := by
    obtain ⟨p, rfl, e⟩ := exists_point_sheetHeight h hl hz
    exact not_surjectsOntoWallTimesFrom_zero p (hσ.2 0 i p hi (e ▸ h0))
  cut₁ z hz j hj h0 := by
    obtain ⟨p, rfl, e⟩ := exists_point_sheetHeight h hl hz
    have := (surjectsOntoWallTimesFrom_one_iff p).1 (hσ.2 1 j p hj (e ▸ h0))
    rw [(planeDet_value_eq h p).2] at this
    exact neg_ne_zero.1 (left_ne_zero_of_mul this)

/-- Heights equal over the box have equal chains. -/
theorem readHeight_congr {I J : IntervalGrid (fun i ↦ (q.unop i).len) a.len}
    {F G : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ} (hI : IsSheetHeight I F)
    (hJ : IsSheetHeight J G) (e : I = J) (heq : EqOn F G I.box) (s : TopologicalSimplex a.len) :
    readHeight hI s = readHeight hJ s := by
  subst e
  have hv : ∀ t, (t, s) ∈ timeSpan I → levelValues I F (t, s) = levelValues I G (t, s) :=
    fun t ht ↦ funext fun j ↦ heq (levelPoint_mem I ht j)
  refine CobordismProgram.Chains.Chain.ext_of_val ?_ fun i ↦ ?_
  · change decide _ = decide _
    rw [hv _ (mem_timeSpan I (left_mem_Icc.2 le_rfl))]
  · refine readBetween_congr (slabAt_le _ s) (slabAt_le _ s) (fun t ht ↦ ?_)
      (hI.isReadable_centre s (Fin.zero_le i))
    simp only [slabAt, hv t (mem_timeSpan I ht)]

open Classical in
/-- **The chain with a label of a sheet**, none for the empty one. -/
def sheetElement (σ : StructuredFamily (fieldStructure (frameType 2 2)) m
    (fun i ↦ (q.unop i).len) a) : Option (Fin m × Chain q) :=
  if h : IsSheetHeight σ.family.intervals (sheetHeight σ) then
    (sheetLabel σ).map (·, readHeight h (stdSimplex.vertex 0))
  else none

/-- A sheet with a height reads as the chain of the height. -/
theorem sheetElement_eq (h : IsSheetHeight σ.family.intervals (sheetHeight σ))
    (s : TopologicalSimplex a.len) :
    sheetElement σ = (sheetLabel σ).map (·, readHeight h s) := by
  rw [sheetElement, dif_pos h, h.readHeight_eq _ s]

/-- No label, no chain. -/
theorem sheetElement_of_none (h : sheetLabel σ = none) : sheetElement σ = none := by
  unfold sheetElement
  split <;> simp [h]

/-- **Reading the bordism of graph data.** -/
theorem sheetElement_bordism (D : GraphData 2 m (fun i ↦ (q.unop i).len) a)
    {F : (Fin 2 → ℝ) × TopologicalSimplex a.len → ℝ} (hF : IsSheetHeight D.grid F)
    (he : ∀ z ∈ D.grid.box, D.label.isSome → D.map z 0 = F z)
    (s : TopologicalSimplex a.len) :
    sheetElement D.bordism = D.label.map (·, readHeight hF s) := by
  by_cases hl : D.label.isSome
  · have heq : EqOn (sheetHeight D.bordism) F D.grid.box := fun z hz ↦
      (congrFun (D.sheetValues_bordism 0 unitTimes hl hz).1 0).trans (he z hz hl)
    have hsl : ∀ z ∈ D.grid.box, ∀ i,
        timeSlope i (sheetHeight D.bordism) z = timeSlope i F z := fun z hz i ↦
      congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
        (eventuallyEq_slice_of_eqOn D.grid.isOpen_box heq hz).fderiv_eq
    have h : IsSheetHeight D.bordism.family.intervals (sheetHeight D.bordism) :=
      { smooth := hF.smooth.congr D.grid.isOpen_box heq
        rises := fun z hz h0 ↦ by rw [hsl z hz]; exact hF.rises z hz (heq hz ▸ h0)
        cut₀ := fun z hz i hi h0 ↦ hF.cut₀ z hz i hi (heq hz ▸ h0)
        cut₁ := fun z hz j hj h0 ↦ by rw [hsl z hz]; exact hF.cut₁ z hz j hj (heq hz ▸ h0) }
    rw [sheetElement_eq h s, D.sheetLabel_bordism, readHeight_congr h hF rfl heq s]
  · rw [Option.not_isSome_iff_eq_none] at hl
    rw [sheetElement_of_none (D.sheetLabel_bordism.trans hl), hl]
    rfl

/-- A sheet as the bordism of graph data. -/
abbrev unitData (h : IsSheet σ) : GraphData 2 m (fun i ↦ (q.unop i).len) a :=
  h.data (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩ linearIndependent_unitTimes

/-- **Reading is natural.** -/
theorem sheetElement_reindex {σ : StructuredFamily (fieldStructure (frameType 2 2)) m
    (fun i ↦ (q.unop i).len) b} (hσ : IsAdmissible risingPlanarSide σ) (h : IsSheet σ)
    (φ : Fin m → Option (Fin m')) (g : q ⟶ q') (f : a ⟶ b) :
    sheetElement (StructuredFamily.reindex σ φ (fun i ↦ (g.unop i).toOrderHom) f) =
      (sheetElement σ).bind fun x ↦ (φ x.1).map (·, x.2.pull g) := by
  have hb : StructuredFamily.reindex σ φ (fun i ↦ (g.unop i).toOrderHom) f =
      ((unitData h).reindex φ (fun i ↦ (g.unop i).toOrderHom) f).bordism := by
    conv_lhs => rw [← h.bordism_data (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩ linearIndependent_unitTimes,
      GraphData.reindex_bordism]
  rcases Option.eq_none_or_eq_some (sheetLabel σ) with hl | ⟨β, hl⟩
  · rw [sheetElement_of_none hl, hb]
    refine sheetElement_of_none ((GraphData.sheetLabel_bordism _).trans ?_)
    change (sheetLabel σ).bind φ = none
    simp [hl]
  · have hH := isSheetHeight_sheetHeight hσ h (by simp [hl])
    let s : TopologicalSimplex a.len := stdSimplex.vertex 0
    rw [sheetElement_eq hH (TopologicalSimplex.map f s), hb]
    refine (sheetElement_bordism _ (hH.pull g f) (fun z hz _ ↦ rfl) s).trans ?_
    erw [hH.readHeight_pull g f s]
    change Option.map _ ((sheetLabel σ).bind φ) = _
    simp [hl]

/-- The reading of the sheets with rising walls at an index, constant along the simplices. -/
theorem sheetElement_map {d : Local.Index 2} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    {x : ((Opens.fieldBord (frameType 2 2)).obj d).obj L} (hx : risingSheets.Mem x) :
    sheetElement (q := d.2) (((Opens.fieldBord (frameType 2 2)).obj d).map f x :
        StructuredFamily (fieldStructure (frameType 2 2)) d.1 (fun i ↦ (d.2.unop i).len) L'.unop) =
      sheetElement (q := d.2) (x : StructuredFamily (fieldStructure (frameType 2 2)) d.1
        (fun i ↦ (d.2.unop i).len) L.unop) := by
  refine (sheetElement_reindex hx.2 (isSheet_of_mem_risingSheets hx) some (𝟙 d.2) f.unop).trans ?_
  obtain _ | ⟨β, c⟩ := sheetElement (q := d.2) (x : StructuredFamily
    (fieldStructure (frameType 2 2)) d.1 (fun i ↦ (d.2.unop i).len) L.unop)
  · rfl
  · simp [Chain.pull_id]

/-- **Sheets with rising walls as chains.** -/
def sheetsToChains : risingSheets.toDiagram ⟶ chainsDiagram where
  app d :=
    { app := fun L ↦ ↾fun x ↦ (sheetElement (q := d.2) (Subtype.val x : StructuredFamily
        (fieldStructure (frameType 2 2)) d.1 (fun i ↦ (d.2.unop i).len) L.unop) : Element d)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ sheetElement_map f x.2 }
  naturality d d' u := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    change sheetElement (q := d'.2) (((Opens.fieldBord (frameType 2 2)).map u).app L x.1 :
      StructuredFamily (fieldStructure (frameType 2 2)) d'.1 (fun i ↦ (d'.2.unop i).len) L.unop) =
        Element.pull u _
    refine (congrArg (sheetElement (q := d'.2) (a := L.unop))
      (Opens.fieldBord_map_apply u x.1)).trans ?_
    exact sheetElement_reindex x.2.2 (isSheet_of_mem_risingSheets x.2) (labelMap u.1) u.2 (𝟙 _)

end CobordismProgram.Walls.Planar
