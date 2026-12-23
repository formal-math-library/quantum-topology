/-
The chart of space around the field of a bulk insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Shapes
import Canon.DGGPR.Proofs.Local.CubeFamily

/-!
# The space chart around a bulk field

A cube is carried into the region over a frame: its second coordinate runs along the first axis,
its third along the levels, and its first upwards, lifted so that the two standard vertical
ribbons run in its middle plane, straight up from its bottom.

## Main definitions

* `DefectTQFT.FRS.chartSpace`: the map of the cube to the coordinates of a frame and the height.
* `DefectTQFT.FRS.BulkFrame.fragmentMap`: the chart.

## Main results

* `DefectTQFT.FRS.BulkFrame.isSpaceMap_fragmentMap`: it is a positive embedding near the column.
-/

open CategoryTheory Set
open RibbonGraphB (spaceOrientation spaceCoord)
open DGGPR.Spanning (column)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The plane of the cube: from `-1` to `right`, and along the levels to `top`. -/
def chartPlane (right top : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-1 + (right + 1) * q.1, chartLevel top q.2)

/-- The coordinates and height of a point of the cube. -/
def chartSpace (right top m : ℝ) (p : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (warp (chartPlane right top p.2),
    m * (p.1 - 1 / 2) +
      m * liftProfile (chartPlane right top p.2).2 * liftWeight (chartPlane right top p.2).1)

theorem contDiff_chartPlane (right top : ℝ) : ContDiff ℝ ∞ (chartPlane right top) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    ((contDiff_chartLevel top).comp contDiff_snd)

theorem chartPlane_injective {right top : ℝ} (hr : -1 < right) (htop : 1 ≤ top) :
    Function.Injective (chartPlane right top) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (mul_left_cancel₀ (by linarith) (add_left_cancel h1))
    ((strictMono_chartLevel htop).injective h2)

theorem chartSpace_injective {right top m : ℝ} (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m) :
    Function.Injective (chartSpace right top m) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have e := chartPlane_injective hr htop (warp_injective h1)
  rw [e] at h2
  exact Prod.ext (by nlinarith [add_right_cancel h2]) e

theorem contDiff_chartSpace (right top m : ℝ) : ContDiff ℝ ∞ (chartSpace right top m) := by
  have hq := (contDiff_chartPlane right top).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ))
  exact (contDiff_warp.comp hq).prodMk ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).add
    ((contDiff_const.mul (contDiff_liftProfile.comp hq.snd)).mul
      (contDiff_liftWeight.comp hq.fst)))

/-- The derivative keeps orientation and sends the first axis upwards. -/
theorem exists_hasFDerivAt_chartSpace {right top m : ℝ} (hr : -1 < right) (htop : 1 ≤ top)
    (hm : 0 < m) (p : ℝ × ℝ × ℝ) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt (chartSpace right top m) L p ∧
      (∀ a, L (a, 0, 0) = ((0, 0), m * a)) ∧
      0 < LinearMap.det ((((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ :
        (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ).comp L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) :
          ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  obtain ⟨dz, hdz, hz⟩ := hasDerivAt_chartLevel htop p.2.2
  obtain ⟨dw, hdw, hw⟩ := hasDerivAt_warp (chartPlane right top p.2).2 (chartPlane right top p.2).1
  have hd : DifferentiableAt ℝ (chartSpace right top m) p :=
    (contDiff_chartSpace right top m).differentiable (by simp) p
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (chartSpace right top m) L p := ⟨_, hd.hasFDerivAt⟩
  -- the three axes
  have h1 : L (1, 0, 0) = ((0, 0), m) := by
    have h := hL.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ), (0 : ℝ)) |>.const_add p) (by simp)
    rw [one_smul] at h
    refine h.unique (((hasDerivAt_const (0 : ℝ) (warp (chartPlane right top p.2))).prodMk
      ((((hasDerivAt_id' (0 : ℝ)).const_add p.1).sub_const (1 / 2)).const_mul m |>.add_const
        (m * liftProfile (chartPlane right top p.2).2 *
          liftWeight (chartPlane right top p.2).1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp; rfl))
    simp [chartSpace, Prod.mk_zero_zero]
  have h2 : (L (0, 1, 0)).1 = ((right + 1) * dw, 0) := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) (hL.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ), (0 : ℝ)) |>.const_add p) (by simp))
    rw [one_smul] at h
    refine h.unique ((((hw.comp_of_eq (0 : ℝ) ((((hasDerivAt_id' (0 : ℝ)).const_add p.2.1).const_mul
      (right + 1)).const_add (-1)) (by simp [chartPlane])).prodMk
        (hasDerivAt_const (0 : ℝ) (chartPlane right top p.2).2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [mul_comm]))
    simp [chartSpace, chartPlane, warp]
  have h3 : (L (0, 0, 1)).1.2 = dz := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hL.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) |>.const_add p) (by simp))
    rw [one_smul] at h
    refine h.unique ((hz.comp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add p.2.2)
      (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv
        (by simp))
    simp [chartSpace, chartPlane]
  refine ⟨L, hL, fun a => ?_, ?_⟩
  · rw [show ((a, 0, 0) : ℝ × ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul, h1]
    simp [mul_comm]
  · rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    have h1' : L (1, 0) = ((0, 0), m) := by simpa [Prod.mk_zero_zero] using h1
    simp [LinearMap.toMatrix_apply, spaceCoord, h1', h2, h3, Prod.mk_zero_zero]
    have : 0 < right + 1 := by linarith
    positivity

/-- Over the column the chart stays in the rectangle of the frame. -/
theorem chartSpace_mem_frameRect {right top : ℝ} (hr : right ∈ Icc (-1 : ℝ) 11)
    (htop : top ∈ Icc (1 : ℝ) 9) (m : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (chartSpace right top m p).1 ∈ frameRect := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  have hy : chartLevel top p.2.2 ∈ Icc (1 - 7 * chartEps) (top + chartEps) := by
    have hmo := (strictMono_chartLevel htop.1).monotone
    have h1 := hmo hp.2.1
    have h2 := hmo hp.2.2
    rw [chartLevel_of_nonpos top (by norm_num : (-1 : ℝ) ≤ 0)] at h1
    rw [chartLevel_of_one_le top (by norm_num : (1 : ℝ) ≤ 2)] at h2
    exact ⟨by linarith, by linarith⟩
  have hx : (chartPlane right top p.2).1 ∈ Icc (-1 : ℝ) 11 := by
    obtain ⟨h1, h2⟩ := hp.1.2
    exact ⟨by simp only [chartPlane]; nlinarith [hr.1],
      by simp only [chartPlane]; nlinarith [hr.1, hr.2]⟩
  have hw : |warpWeight (chartPlane right top p.2).1| ≤ 4 := by
    obtain ⟨a1, a2⟩ := plateau_mem_Icc 1 (chartPlane right top p.2).1
    obtain ⟨a3, a4⟩ := plateau_mem_Icc 3 (chartPlane right top p.2).1
    rw [warpWeight, abs_of_nonneg (by positivity)]
    linarith
  have hg := abs_warpGain_le (chartPlane right top p.2).2
  have hgw : |warpGain (chartPlane right top p.2).2 * warpWeight (chartPlane right top p.2).1| ≤
      8 * chartEps * 4 := by
    rw [abs_mul]
    exact mul_le_mul hg hw (abs_nonneg _) (by linarith)
  obtain ⟨g1, g2⟩ := abs_le.1 hgw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [chartSpace, warp, chartPlane] at * <;>
    linarith [hx.1, hx.2, hy.1, hy.2, htop.2]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {b : X.Bulk}

namespace BulkFrame

variable (F : BulkFrame X b)

omit [RightRigidCategory C]

/-- **The chart of space around the field.** -/
def fragmentMap (right top m : ℝ) (p : ℝ × ℝ × ℝ) : X.carrier × ℝ :=
  (F (chartSpace right top m p).1, (chartSpace right top m p).2)

/-- Its domain: where it stays in the frame and inside the connecting manifold. -/
def fragmentDom (D : Double X) (right top m : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (chartSpace right top m p).1 ∈ F.dom} ∩
    {p | (chartSpace right top m p).2 ^ 2 < D.height (F.fragmentMap right top m p).1}

theorem isOpen_fragmentDom (right top m : ℝ) : IsOpen (F.fragmentDom D right top m) := by
  have hs := (contDiff_chartSpace right top m).continuous
  have ho : IsOpen {p : ℝ × ℝ × ℝ | (chartSpace right top m p).1 ∈ F.dom} :=
    F.isOpen_dom.preimage hs.fst
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.height (F.fragmentMap right top m p).1 -
      (chartSpace right top m p).2 ^ 2) {p | (chartSpace right top m p).1 ∈ F.dom} := fun p hp =>
    ((D.isBoundaryDefining.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun p => (chartSpace right top m p).1)
        (F.contMDiffOn.continuousOn.continuousAt (F.isOpen_dom.mem_nhds hp))
        hs.fst.continuousAt)).sub (hs.snd.continuousAt.pow 2)).continuousWithinAt
  convert hc.isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ))) using 1
  ext p
  simp [fragmentDom, fragmentMap]

theorem contMDiffOn_fragmentMap (right top m : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (F.fragmentMap right top m)
      (F.fragmentDom D right top m) := fun p hp => by
  have h := (contDiff_chartSpace right top m).contDiffAt (x := p)
  exact (((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hp.1)).comp p
    h.fst.contMDiffAt).prodMk h.snd.contMDiffAt).contMDiffWithinAt

theorem injOn_fragmentMap {right top m : ℝ} (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m) :
    InjOn (F.fragmentMap right top m) (F.fragmentDom D right top m) := by
  intro p hp p' hp' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact chartSpace_injective hr htop hm (Prod.ext (F.injOn hp.1 hp'.1 h1) h2)

/-- It preserves orientation. -/
theorem preservesAt_fragmentMap {right top m : ℝ} (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ F.fragmentDom D right top m) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) (F.fragmentMap right top m) p := by
  obtain ⟨L, hL, -, hdet⟩ := exists_hasFDerivAt_chartSpace hr htop hm p
  set e := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ)
  set q : ℝ × ℝ × ℝ := e (chartSpace right top m p) with hq
  set ψ : ℝ × ℝ × ℝ → X.carrier × ℝ := fun z => (F (z.1, z.2.1), z.2.2) with hψ
  set P := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hP
  have hF := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hp.1)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hψd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
      (((F.diff (chartSpace right top m p).1).comp P).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) :=
    (hF.comp q (P.hasFDerivAt (x := q)).hasMFDerivAt).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.hasMFDerivAt
  have hd : ∀ v : ℝ × ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (F.diff (chartSpace right top m p).1 (v.1, v.2.1), v.2.2) :=
    fun v => by
      rw [hψd.mfderiv]
      rfl
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) ψ q :=
    preservesAt_slab (u := F.diff (chartSpace right top m p).1 (1, 0))
      (v := F.diff (chartSpace right top m p).1 (0, 1)) (a := 0) (b := 0) (β := 1)
      (F.positive _ hp.1) one_pos (hd _) (hd _)
      ((hd _).trans (by simp [Prod.mk_zero_zero]; rfl))
  have hP' : HasFDerivAt (fun p => e (chartSpace right top m p)) (e.comp L) p :=
    e.hasFDerivAt.comp p hL
  refine Manifold.Orientation.PreservesAt.comp (f := fun p => e (chartSpace right top m p))
    hψo (Manifold.Orientation.preservesAt_ofModel_of_det_pos spaceOrientation
    (by rw [hP'.fderiv]; exact hdet)) hψd.mdifferentiableAt
    hP'.differentiableAt.mdifferentiableAt

/-- **The chart covers the column.** -/
theorem column_subset_fragmentDom {right top m : ℝ} (hr : right ∈ Icc (-1 : ℝ) 11)
    (htop : top ∈ Icc (1 : ℝ) 9) (hm : 0 < m) (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F q)) :
    column ⊆ F.fragmentDom D right top m := fun p hp => by
  have hq := chartSpace_mem_frameRect hr htop m hp
  refine ⟨F.rect_subset hq, lt_trans ?_ (hbelow _ hq)⟩
  obtain ⟨hl2, hl1⟩ := liftProfile_mem (chartPlane right top p.2).2
  have hw := abs_liftWeight_le (chartPlane right top p.2).1
  have ht : |(chartSpace right top m p).2| < m := by
    show |m * (p.1 - 1 / 2) + m * liftProfile _ * liftWeight _| < m
    have hp1 : |m * (p.1 - 1 / 2)| ≤ m * (1 / 2) := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩) hm.le
    have hp2 : |m * liftProfile (chartPlane right top p.2).2 *
        liftWeight (chartPlane right top p.2).1| ≤
          m * liftProfile (chartPlane right top p.2).2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hm.le hl2 : 0 ≤ m * liftProfile _)]
      exact mul_le_of_le_one_right (mul_nonneg hm.le hl2) hw
    calc |m * (p.1 - 1 / 2) + m * liftProfile _ * liftWeight _|
        ≤ m * (1 / 2) + m * liftProfile (chartPlane right top p.2).2 :=
          (abs_add_le _ _).trans (add_le_add hp1 hp2)
      _ < m := by nlinarith [hl1]
  exact sq_lt_sq' (abs_lt.1 ht).1 (abs_lt.1 ht).2

/-- The point of a frame and the point of the plane over it. -/
theorem fragmentMap_apply (right top m : ℝ) (p : ℝ × ℝ × ℝ) :
    F.fragmentMap right top m p = (F (chartSpace right top m p).1, (chartSpace right top m p).2) :=
  rfl

/-- The point of the plane over which a standard vertical ribbon passes the level `y`. -/
theorem warp_slot (above : Bool) {y : ℝ} (hy : y ∈ Icc (1 - 8 * chartEps) 1) :
    warp (columnSlot above * (y - warpGain y), y) = (columnSlot above * y, y) ∧
      liftWeight (columnSlot above * (y - warpGain y)) = columnSide above := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  obtain ⟨g1, g2⟩ := warpGain_mem hy.2
  have hs : columnSlot above ∈ Icc (1 : ℝ) 3 := by cases above <;> norm_num [columnSlot]
  obtain ⟨hw, hl⟩ := columnWeights_of_near above (x := columnSlot above * (y - warpGain y))
    (abs_le.2 ⟨by nlinarith [hs.1, hs.2, hy.1], by nlinarith [hs.1, hs.2, hy.1]⟩)
  refine ⟨Prod.ext ?_ rfl, hl⟩
  show _ + warpGain y * warpWeight _ = _
  rw [hw]
  ring

/-- Near the field the time is beyond three quarters. -/
theorem three_quarters_le_columnTime {y : ℝ} (hy : y ∈ Icc (1 - 8 * chartEps) 1) :
    3 / 4 ≤ columnTime y := by
  have hε := chartEps_le
  have h0 : 0 < y := by linarith [hy.1]
  have hl : Real.log y ≤ 0 := Real.log_nonpos h0.le hy.2
  have hl' := Real.one_sub_inv_le_log_of_pos h0
  have : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith [hy.1]
  have h1 : 1 / 2 ≤ 1 / (1 - Real.log y) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]
    linarith
  rw [columnTime]
  linarith

end BulkFrame

variable {k' : Type v} [Field k'] {C' : Type (v + 1)} [Category.{v} C'] [Preadditive C']
  [Linear k' C'] [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear k' C']
  [BraidedCategory C'] {A' : C'} [FrobeniusObj A'] {X' : WorldSheet k' A'}
  {D' : Double X'} {b' : X'.Bulk}

/-- **The chart is a positive embedding near the column.** -/
theorem BulkFrame.isSpaceMap_fragmentMap (F : BulkFrame X' b') {right top m : ℝ}
    (hr : right ∈ Ioc (-1 : ℝ) 11) (htop : top ∈ Icc (1 : ℝ) 9) (hm : 0 < m)
    (hbelow : ∀ q ∈ frameRect, m ^ 2 < D'.height (F q)) :
    IsSpaceMap D' (F.fragmentMap right top m) (F.fragmentDom D' right top m) :=
  ⟨F.isOpen_fragmentDom _ _ _, F.column_subset_fragmentDom (Ioc_subset_Icc_self hr) htop hm hbelow,
    F.contMDiffOn_fragmentMap _ _ _, F.injOn_fragmentMap hr.1 htop.1 hm,
    fun _ hp => F.preservesAt_fragmentMap hr.1 htop.1 hm hp,
    fun _ hp => ⟨F.mapsTo_interior hp.1, hp.2⟩⟩

end DefectTQFT.FRS

end
