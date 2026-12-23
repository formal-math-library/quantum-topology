/-
The points of a normal crossings divisor with a choice of some of the branches.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Branch
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# Multiple points of a normal crossings divisor

The points of a normal crossings divisor `D` of a complex manifold `M` with `m` ordered distinct
branches of `D` through them form a complex manifold of dimension `d - m`.  Over a crossing chart it
is the disjoint union of the intersections of `m` coordinate hyperplanes.

## Main definitions

* `FurtherNotions.DeligneWeight.MultiplePoint d D m`: the points with `m` ordered distinct branches.
* `FurtherNotions.DeligneWeight.Sheet d D m`: a crossing chart with an ordered choice of `m` coordinate
  hyperplanes.
* `FurtherNotions.DeligneWeight.Sheet.toPartialEquiv`: the chart that a sheet gives.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure CommutesWithCharts)

noncomputable section

namespace FurtherNotions.DeligneWeight

section Coordinates

variable {d m : ℕ} (J : Fin m ↪ Fin d)

/-- The coordinates that do not belong to the family `J`. -/
def otherEquiv : Fin (d - m) ≃ {k // k ∉ range J} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      ← Fintype.card_congr (Equiv.ofInjective J J.injective), Fintype.card_fin])

/-- The other coordinates of a point. -/
def restrictCoord : (Fin d → ℂ) →L[ℂ] (Fin (d - m) → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (otherEquiv J i : Fin d)

open Classical in
/-- The point with given other coordinates and with the coordinates in the family `J` zero. -/
def extendCoord : (Fin (d - m) → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => if h : k ∈ range J then 0 else
    ContinuousLinearMap.proj ((otherEquiv J).symm ⟨k, h⟩)

/-- The coordinates in the family `J` of an extended point are zero. -/
theorem extendCoord_apply_column (w : Fin (d - m) → ℂ) (i : Fin m) :
    extendCoord J w (J i) = 0 := by
  show (dite _ _ _ : (Fin (d - m) → ℂ) →L[ℂ] ℂ) w = 0
  rw [dif_pos (mem_range_self i)]
  rfl

/-- The other coordinates of an extended point are the given ones. -/
theorem extendCoord_apply_other (w : Fin (d - m) → ℂ) (i : Fin (d - m)) :
    extendCoord J w (otherEquiv J i) = w i := by
  show (dite _ _ _ : (Fin (d - m) → ℂ) →L[ℂ] ℂ) w = w i
  rw [dif_neg (otherEquiv J i).2]
  exact congrArg w ((otherEquiv J).symm_apply_apply i)

/-- The other coordinates of an extended point. -/
theorem restrictCoord_extendCoord (w : Fin (d - m) → ℂ) : restrictCoord J (extendCoord J w) = w :=
  funext fun i => extendCoord_apply_other J w i

/-- A point whose coordinates in the family `J` are zero is determined by the others. -/
theorem extendCoord_restrictCoord {z : Fin d → ℂ} (hz : ∀ i, z (J i) = 0) :
    extendCoord J (restrictCoord J z) = z := by
  funext k
  by_cases h : k ∈ range J
  · obtain ⟨i, rfl⟩ := h
    rw [extendCoord_apply_column, hz]
  · obtain ⟨i, hi⟩ := (otherEquiv J).surjective ⟨k, h⟩
    obtain rfl : (otherEquiv J i : Fin d) = k := congrArg Subtype.val hi
    exact extendCoord_apply_other J _ i

end Coordinates

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

variable (d) in
/-- A **sheet** over a set `D` is a crossing chart for `D` with an ordered choice of `m` of the
coordinate hyperplanes whose union is `D`. -/
structure Sheet (D : Set M) (m : ℕ) where
  /-- The crossing chart. -/
  chart : OpenPartialHomeomorph M (Fin d → ℂ)
  /-- The indices of the hyperplanes whose union is `D`. -/
  index : Finset (Fin d)
  isCrossingChart : IsCrossingChart D chart index
  /-- The indices of the chosen hyperplanes. -/
  column : Fin m ↪ Fin d
  column_mem : ∀ i, column i ∈ index

/-- The sheet `S` passes through `x`, where its branches have the germs `F`. -/
structure Sheet.Contains (S : Sheet d D m) (x : M) (F : Fin m → Filter M) : Prop where
  mem_source : x ∈ S.chart.source
  apply_column : ∀ i, S.chart x (S.column i) = 0
  germ_eq : ∀ i, F i = branch S.chart (S.column i) x

variable (d) in
/-- A **multiple point** of `D` is a point of `M` with `m` ordered distinct branches of `D` through
it, given by their germs. -/
structure MultiplePoint (D : Set M) (m : ℕ) where
  /-- The point of `M`. -/
  point : M
  /-- The germs of the branches. -/
  germ : Fin m → Filter M
  exists_sheet : ∃ S : Sheet d D m, S.Contains point germ

namespace Sheet

variable (S : Sheet d D m)

/-- The multiple point with the coordinates `z` on the sheet `S`. -/
def pointAt {z : Fin d → ℂ} (hz : z ∈ S.chart.target) (h : ∀ i, z (S.column i) = 0) :
    MultiplePoint d D m where
  point := S.chart.symm z
  germ i := branch S.chart (S.column i) (S.chart.symm z)
  exists_sheet := ⟨S, S.chart.map_target hz, fun i => by rw [S.chart.right_inv hz, h],
    fun _ => rfl⟩

/-- The multiple point with given coordinates on a sheet lies on the sheet. -/
theorem contains_pointAt {z : Fin d → ℂ} (hz : z ∈ S.chart.target) (h : ∀ i, z (S.column i) = 0) :
    S.Contains (S.pointAt hz h).point (S.pointAt hz h).germ :=
  ⟨S.chart.map_target hz, fun i => by
    show S.chart (S.chart.symm z) _ = 0
    rw [S.chart.right_inv hz, h], fun _ => rfl⟩

/-- The point of `ℂ^d` with given real coordinates in the intersection of the chosen coordinate
hyperplanes. -/
def extend (w : EuclideanSpace ℝ (Fin (2 * (d - m)))) : Fin d → ℂ :=
  extendCoord S.column ((realCoordinates (d - m)).symm w)

/-- The point depends continuously on the coordinates. -/
theorem continuous_extend : Continuous S.extend :=
  (extendCoord S.column).continuous.comp (realCoordinates (d - m)).symm.continuous

/-- The chosen coordinates are zero. -/
theorem extend_column (w : EuclideanSpace ℝ (Fin (2 * (d - m)))) (i : Fin m) :
    S.extend w (S.column i) = 0 :=
  extendCoord_apply_column _ _ i

/-- The real coordinates of a point of `ℂ^d` in the intersection of the chosen coordinate
hyperplanes. -/
def coord (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin (2 * (d - m))) :=
  realCoordinates (d - m) (restrictCoord S.column z)

/-- The real coordinates depend continuously on the point. -/
theorem continuous_coord : Continuous S.coord :=
  (realCoordinates (d - m)).continuous.comp (restrictCoord S.column).continuous

/-- The coordinates of the point with given coordinates. -/
theorem coord_extend (w : EuclideanSpace ℝ (Fin (2 * (d - m)))) : S.coord (S.extend w) = w := by
  rw [coord, extend, restrictCoord_extendCoord, ContinuousLinearEquiv.apply_symm_apply]

/-- A point of the intersection of the hyperplanes is given by its coordinates. -/
theorem extend_coord {z : Fin d → ℂ} (hz : ∀ i, z (S.column i) = 0) : S.extend (S.coord z) = z := by
  rw [coord, extend, ContinuousLinearEquiv.symm_apply_apply, extendCoord_restrictCoord _ hz]

open Classical in
/-- The **chart of a sheet**: the multiple points on the sheet, with the coordinates that are not
zero on it. The point `p₀` is the value of the inverse outside the chart. -/
def toPartialEquiv (p₀ : MultiplePoint d D m) :
    PartialEquiv (MultiplePoint d D m) (EuclideanSpace ℝ (Fin (2 * (d - m)))) where
  toFun p := S.coord (S.chart p.point)
  invFun w := if h : S.extend w ∈ S.chart.target then S.pointAt h (S.extend_column w) else p₀
  source := {p | S.Contains p.point p.germ}
  target := {w | S.extend w ∈ S.chart.target}
  map_source' p hp := by
    show S.extend (S.coord _) ∈ S.chart.target
    rw [S.extend_coord hp.apply_column]
    exact S.chart.map_source hp.mem_source
  map_target' w hw := by
    rw [dif_pos (show S.extend w ∈ S.chart.target from hw)]
    exact S.contains_pointAt hw _
  left_inv' p hp := by
    have h : S.extend (S.coord (S.chart p.point)) = S.chart p.point :=
      S.extend_coord hp.apply_column
    have h' : S.extend (S.coord (S.chart p.point)) ∈ S.chart.target := by
      rw [h]
      exact S.chart.map_source hp.mem_source
    rw [dif_pos h']
    obtain ⟨x, F, hF⟩ := p
    have hx : S.chart.symm (S.extend (S.coord (S.chart x))) = x := by
      rw [h, S.chart.left_inv hp.mem_source]
    have hF' : F = fun i => branch S.chart (S.column i) x := funext hp.germ_eq
    simp only [pointAt, MultiplePoint.mk.injEq]
    rw [hx]
    exact ⟨rfl, hF'.symm⟩
  right_inv' w hw := by
    rw [dif_pos (show S.extend w ∈ S.chart.target from hw)]
    show S.coord (S.chart (S.chart.symm (S.extend w))) = w
    rw [S.chart.right_inv hw, S.coord_extend]

variable {S}
variable {S' : Sheet d D m} {p₀ p₁ : MultiplePoint d D m} {w : EuclideanSpace ℝ (Fin (2 * (d - m)))}

/-- The multiple point with coordinates `w` in the chart of a sheet. -/
theorem toPartialEquiv_symm_apply (hw : S.extend w ∈ S.chart.target) :
    (S.toPartialEquiv p₀).symm w = S.pointAt hw (S.extend_column w) :=
  dif_pos hw

/-- The points where one can change from the chart of a sheet to that of another one. -/
theorem mem_source_trans : w ∈ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)).source ↔
    S.extend w ∈ S.chart.target ∧ S'.Contains (S.chart.symm (S.extend w))
      fun i => branch S.chart (S.column i) (S.chart.symm (S.extend w)) := by
  rw [PartialEquiv.trans_source]
  refine and_congr_right fun hw => ?_
  show S'.Contains ((S.toPartialEquiv p₀).symm w).point ((S.toPartialEquiv p₀).symm w).germ ↔ _
  rw [toPartialEquiv_symm_apply hw]
  rfl

/-- If two sheets have the same branches at a point, they have so at the points nearby. -/
theorem Contains.eventually {x : M} {F : Fin m → Filter M} (h : S.Contains x F)
    (h' : S'.Contains x F) : ∀ᶠ y in 𝓝 x, (∀ i, S.chart y (S.column i) = 0) →
      S'.Contains y fun i => branch S.chart (S.column i) y := by
  have hb : ∀ᶠ y in 𝓝 x, ∀ i, (branch S.chart (S.column i) y = branch S'.chart (S'.column i) y) ∧
      ((y ∈ S.chart.source ∧ S.chart y (S.column i) = 0) ↔
        (y ∈ S'.chart.source ∧ S'.chart y (S'.column i) = 0)) :=
    eventually_all.2 fun i => by
      have hi : branch S.chart (S.column i) x = branch S'.chart (S'.column i) x :=
        (h.germ_eq i).symm.trans (h'.germ_eq i)
      exact (eventually_branch_eq hi).and (branch_eq_iff.1 hi)
  filter_upwards [hb, S.chart.open_source.mem_nhds h.mem_source,
    S'.chart.open_source.mem_nhds h'.mem_source] with y hy hyS hyS' h0
  exact ⟨hyS', fun i => ((hy i).2.1 ⟨hyS, h0 i⟩).2, fun i => (hy i).1⟩

/-- The domain of a change of charts is open. -/
theorem isOpen_source_trans :
    IsOpen ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)).source := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  obtain ⟨hw, hS'⟩ := mem_source_trans.1 hw
  have hS : S.Contains (S.pointAt hw (S.extend_column w)).point _ := S.contains_pointAt hw _
  have hc : Tendsto (fun w => S.chart.symm (S.extend w)) (𝓝 w) (𝓝 (S.chart.symm (S.extend w))) :=
    (S.chart.continuousAt_symm hw).comp S.continuous_extend.continuousAt
  filter_upwards [hc.eventually (hS.eventually hS'),
    S.continuous_extend.continuousAt.eventually (S.chart.open_target.mem_nhds hw)] with v h1 h2
  exact mem_source_trans.2 ⟨h2, h1 fun i => by rw [S.chart.right_inv h2, S.extend_column]⟩

/-- The change of charts in complex coordinates. -/
def transition (S S' : Sheet d D m) (u : Fin (d - m) → ℂ) : Fin (d - m) → ℂ :=
  restrictCoord S'.column (S'.chart (S.chart.symm (extendCoord S.column u)))

/-- The changes of charts are holomorphic in complex coordinates. -/
theorem differentiableOn_transition : DifferentiableOn ℂ (transition S S')
    (extendCoord S.column ⁻¹' (S.chart.target ∩ S.chart.symm ⁻¹' S'.chart.source)) :=
  (restrictCoord S'.column).differentiable.comp_differentiableOn
    ((S.isCrossingChart.differentiableOn S'.isCrossingChart.toIsComplexChart).comp
      (extendCoord S.column).differentiable.differentiableOn fun _ h => h)

/-- The change of charts is the holomorphic one in real coordinates. -/
theorem trans_apply (hw : w ∈ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)).source) :
    (S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁) w =
      (realCoordinates (d - m) ∘ transition S S' ∘ (realCoordinates (d - m)).symm) w := by
  have h := (mem_source_trans.1 hw).1
  show S'.coord (S'.chart ((S.toPartialEquiv p₀).symm w).point) = _
  rw [toPartialEquiv_symm_apply h]
  rfl

/-- The changes of charts are smooth, with complex linear derivatives. -/
theorem contDiffAt_trans
    (hw : w ∈ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)).source) :
    ContDiffAt ℝ ∞ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)) w ∧
      ∀ v, fderiv ℝ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)) w
        (complexStructure _ v) = complexStructure _
          (fderiv ℝ ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁)) w v) := by
  have hev : ((S.toPartialEquiv p₀).symm.trans (S'.toPartialEquiv p₁) : _ → _) =ᶠ[𝓝 w]
      realCoordinates (d - m) ∘ transition S S' ∘ (realCoordinates (d - m)).symm :=
    eventually_of_mem (isOpen_source_trans.mem_nhds hw) fun v hv => trans_apply hv
  have hO : IsOpen (extendCoord S.column ⁻¹'
      (S.chart.target ∩ S.chart.symm ⁻¹' S'.chart.source)) :=
    (S.chart.isOpen_inter_preimage_symm S'.chart.open_source).preimage
      (extendCoord S.column).continuous
  have h := contDiffAt_realCoordinates hO differentiableOn_transition (w := w)
    ⟨(mem_source_trans.1 hw).1, (mem_source_trans.1 hw).2.mem_source⟩
  rw [hev.fderiv_eq]
  exact ⟨h.1.congr_of_eventuallyEq hev, h.2⟩

end Sheet

namespace MultiplePoint

/-- A sheet through a multiple point. -/
def sheet (p : MultiplePoint d D m) : Sheet d D m :=
  p.exists_sheet.choose

/-- A multiple point lies on the sheet through it. -/
theorem contains_sheet (p : MultiplePoint d D m) : p.sheet.Contains p.point p.germ :=
  p.exists_sheet.choose_spec

variable (d D m) in
/-- The charts that the sheets give. -/
def chartedSpaceCore : ChartedSpaceCore (EuclideanSpace ℝ (Fin (2 * (d - m))))
    (MultiplePoint d D m) where
  atlas := {f | ∃ (S : Sheet d D m) (p₀ : MultiplePoint d D m), f = S.toPartialEquiv p₀}
  chartAt p := p.sheet.toPartialEquiv p
  mem_chart_source p := p.contains_sheet
  chart_mem_atlas p := ⟨p.sheet, p, rfl⟩
  open_source := by
    rintro _ _ ⟨S, p₀, rfl⟩ ⟨S', p₁, rfl⟩
    exact Sheet.isOpen_source_trans
  continuousOn_toFun := by
    rintro _ _ ⟨S, p₀, rfl⟩ ⟨S', p₁, rfl⟩ w hw
    exact (Sheet.contDiffAt_trans hw).1.continuousAt.continuousWithinAt

instance : TopologicalSpace (MultiplePoint d D m) :=
  (chartedSpaceCore d D m).toTopologicalSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin (2 * (d - m)))) (MultiplePoint d D m) :=
  (chartedSpaceCore d D m).toChartedSpace

/-- The chart of a sheet as an open partial homeomorphism. -/
def sheetChart (S : Sheet d D m) (p₀ : MultiplePoint d D m) :
    OpenPartialHomeomorph (MultiplePoint d D m) (EuclideanSpace ℝ (Fin (2 * (d - m)))) :=
  (chartedSpaceCore d D m).openPartialHomeomorph (S.toPartialEquiv p₀) ⟨S, p₀, rfl⟩

/-- The charts of the manifold are those of the sheets. -/
theorem exists_eq_sheetChart {f : OpenPartialHomeomorph (MultiplePoint d D m)
    (EuclideanSpace ℝ (Fin (2 * (d - m))))}
    (hf : f ∈ atlas (EuclideanSpace ℝ (Fin (2 * (d - m)))) (MultiplePoint d D m)) :
    ∃ S p₀, f = sheetChart S p₀ := by
  obtain ⟨_, ⟨f', rfl⟩, hf'⟩ := hf
  obtain ⟨_, ⟨⟨S, p₀, rfl⟩, rfl⟩, hf''⟩ := hf'
  exact ⟨S, p₀, hf''⟩

/-- The multiple points are a smooth manifold. -/
instance : IsManifold (𝓡 (2 * (d - m))) ∞ (MultiplePoint d D m) := by
  refine isManifold_of_contDiffOn _ _ _ fun f f' hf hf' => ?_
  obtain ⟨S, p₀, rfl⟩ := exists_eq_sheetChart hf
  obtain ⟨S', p₁, rfl⟩ := exists_eq_sheetChart hf'
  rintro w ⟨hw, -⟩
  exact (Sheet.contDiffAt_trans hw).1.contDiffWithinAt

/-- The changes of charts are holomorphic. -/
theorem commutesWithCharts :
    CommutesWithCharts (complexStructure (d - m)) (MultiplePoint d D m) := by
  intro p q r hp hq v
  rw [extChartAt_source] at hp hq
  have hw : chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) p r ∈
      ((p.sheet.toPartialEquiv p).symm.trans (q.sheet.toPartialEquiv q)).source := by
    rw [PartialEquiv.trans_source]
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) p).map_source hp, ?_⟩
    show (chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) p).symm
      (chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) p r) ∈
        (chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) q).source
    rwa [(chartAt (EuclideanSpace ℝ (Fin (2 * (d - m)))) p).left_inv hp]
  have h := (Sheet.contDiffAt_trans hw).2 v
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact h

end MultiplePoint

end FurtherNotions.DeligneWeight
