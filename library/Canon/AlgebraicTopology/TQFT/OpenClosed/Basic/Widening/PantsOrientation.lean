import Canon.AlgebraicTopology.TQFT.OpenClosed.Basic.Widening.PantsAtlas

open Set Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace OpenClosedPants

attribute [local instance] pantsChartedSpace

/-- `z` lies on one of the three boundary circles of the pants.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants.
See more: none printed; plumbing for the closed pants. -/
def OnCircle (z : ℂ) : Prop := ‖z‖ = 1 ∨ ‖z - 1 / 2‖ = 1 / 4 ∨ ‖z + 1 / 2‖ = 1 / 4

/-- Off `1`, `cay u` is real exactly on the unit circle.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem im_cay_eq_zero_iff {u : ℂ} (hu : u ≠ 1) : (cay u).im = 0 ↔ ‖u‖ = 1 := by
  have hden : Complex.normSq (1 - u) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]; exact Ne.symm hu
  rw [cay_im, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg u]
  · intro h
    rw [h]; norm_num

/-- The value of the chart at a point.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem extChartAt_pants_apply (z y : PantsU.{u}) :
    extChartAt (𝓡∂ 2) z y = toE ((chartAtP (z.down : ℂ)).f y.down) := by
  rw [extChartAt_coe]
  rfl

/-- Boundary points are the points where the chart is real.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem mem_boundary_iff_im (z : PantsU.{u}) :
    z ∈ (𝓡∂ 2).boundary PantsU.{u} ↔ ((chartAtP (z.down : ℂ)).f z.down).im = 0 := by
  show extChartAt (𝓡∂ 2) z z ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_pants_apply]
  show 0 = (toE _) 0 ↔ _
  rw [toE_zero, eq_comm]

/-- The chart at `z` is real at `z` exactly when `z` lies on a boundary circle.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem im_chartAtP_eq_zero_iff {z : ℂ} (hz : z ∈ Pants) :
    ((chartAtP z).f z).im = 0 ↔ OnCircle z := by
  have hfar1 : 1 / 4 ≤ ‖z - 1 / 2‖ := hz.2.1
  have hfar2 : 1 / 4 ≤ ‖z + 1 / 2‖ := hz.2.2
  have tri1 := norm_sub_norm_le z (1 / 2)
  have tri2 := norm_sub_norm_le z (-(1 / 2))
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one]; norm_num
  have n2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  have n3 : ‖(z - 1 / 2) - (z + 1 / 2)‖ = 1 := by
    rw [show (z - 1 / 2) - (z + 1 / 2) = -1 by ring]; norm_num
  have tri3 := norm_sub_le (z - 1 / 2) (z + 1 / 2)
  rw [sub_neg_eq_add] at tri2
  rw [n3] at tri3
  unfold chartAtP OnCircle
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [h2]
    exact iff_of_true (by show (cay (-1 * 1)).im = 0; rw [cay_im]; norm_num) (Or.inl (by norm_num))
  · show (cay (1 * z)).im = 0 ↔ _
    rw [one_mul, im_cay_eq_zero_iff h2]
    constructor
    · exact Or.inl
    · rintro (h | h | h)
      · exact h
      · linarith
      · linarith
  · rw [h4]
    refine iff_of_true ?_ (Or.inr (Or.inl (by norm_num)))
    show (cay (-1 / (4 * (1 / 2 + 1 / 4 - 1 / 2)))).im = 0
    rw [cay_im]; norm_num
  · show (cay (1 / (4 * (z - 1 / 2)))).im = 0 ↔ _
    have hzc : z - 1 / 2 ≠ 0 := by
      intro h; rw [h, norm_zero] at hfar1; norm_num at hfar1
    have hne : (1 : ℂ) / (4 * (z - 1 / 2)) ≠ 1 := by
      intro h
      apply h4
      rw [div_eq_iff (mul_ne_zero four_ne hzc)] at h
      linear_combination -h / 4
    rw [im_cay_eq_zero_iff hne, norm_inner (Or.inl rfl)]
    have hpos : 0 < ‖z - 1 / 2‖ := norm_pos_iff.2 hzc
    constructor
    · intro h
      refine Or.inr (Or.inl ?_)
      rw [div_eq_one_iff_eq (by positivity)] at h
      linarith
    · rintro (h | h | h)
      · linarith
      · rw [h]; norm_num
      · linarith
  · rw [h6]
    refine iff_of_true ?_ (Or.inr (Or.inr (by norm_num)))
    show (cay (-1 / (4 * (-(1 / 2) + 1 / 4 - -(1 / 2))))).im = 0
    rw [cay_im]; norm_num
  · show (cay (1 / (4 * (z - -(1 / 2))))).im = 0 ↔ _
    rw [sub_neg_eq_add] at h5 ⊢
    have hzc : z + 1 / 2 ≠ 0 := by
      intro h; rw [h, norm_zero] at hfar2; norm_num at hfar2
    have hne : (1 : ℂ) / (4 * (z + 1 / 2)) ≠ 1 := by
      intro h
      apply h6
      rw [div_eq_iff (mul_ne_zero four_ne hzc)] at h
      linear_combination -h / 4
    rw [im_cay_eq_zero_iff hne, norm_inner (Or.inl rfl)]
    have hpos : 0 < ‖z + 1 / 2‖ := norm_pos_iff.2 hzc
    constructor
    · intro h
      refine Or.inr (Or.inr ?_)
      rw [div_eq_one_iff_eq (by positivity)] at h
      linarith
    · rintro (h | h | h)
      · linarith
      · linarith
      · rw [h]; norm_num
  · push Not at h1 h3 h5
    rw [sub_neg_eq_add] at h5
    have him : (z + 2 * Complex.I).im = z.im + 2 := by
      simp [Complex.add_im, Complex.mul_im]
    have habs : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    show (z + 2 * Complex.I).im = 0 ↔ _
    rw [him]
    constructor
    · intro h; linarith [neg_abs_le z.im]
    · rintro (h | h | h) <;> linarith

/-- A point of the pants is a boundary point iff it lies on one of the three circles.
See more: Lazaroiu, §3, figure 4; circle
directions are the library's choice.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem mem_boundary_iff_onCircle (z : PantsU.{u}) :
    z ∈ (𝓡∂ 2).boundary PantsU.{u} ↔ OnCircle (z.down : ℂ) :=
  (mem_boundary_iff_im z).trans (im_chartAtP_eq_zero_iff z.down.2)

/-- `ofE` as a continuous linear map.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def ofEL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := ofE
      map_add' := fun x y => by
        apply Complex.ext <;> simp only [ofE_re, ofE_im, PiLp.add_apply, Complex.add_re,
          Complex.add_im]
      map_smul' := fun c x => by
        apply Complex.ext <;> simp only [ofE_re, ofE_im, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] }

/-- `toE` as a continuous linear map.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants.
See more: none printed; plumbing for the closed pants. -/
noncomputable def toEL : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := toE
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [toE]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [toE] }

/-- The determinant of `v ↦ toE (ofE v * c)` against the standard basis is `|c|²`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem det_mulC (c : ℂ) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => toE (ofE (EuclideanSpace.basisFun (Fin 2) ℝ i) * c)) = Complex.normSq c := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, ofE, toE, Complex.normSq_apply]

/-- The tangent coordinate change between two charts of the pants is, at the first
order, multiplication by a complex number.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem tangentCoordChange_eq_mul {x₀ x : PantsU.{u}}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) : ∃ d : ℂ,
    ∀ v, tangentCoordChange (𝓡∂ 2) x₀ x x v = toE (ofE v * d) := by
  set A := chartAtP (x₀.down : ℂ)
  set B := chartAtP (x.down : ℂ)
  have hxA : (x.down : ℂ) ∈ A.U := hx
  set p := extChartAt (𝓡∂ 2) x₀ x with hpdef
  have hofp : ofE p = A.f x.down := by rw [hpdef, extChartAt_pants_apply, ofE_toE]
  have hpV : ofE p ∈ A.V := by rw [hofp]; exact A.mem_V _ x.down.2 hxA
  have hg : A.g (ofE p) = x.down := by rw [hofp]; exact A.left _ x.down.2 hxA
  have hgB : A.g (ofE p) ∈ B.U := by rw [hg]; exact mem_chartAtP x.down.2
  have hh : HasDerivAt (fun w => B.f (A.g w))
      (deriv B.f (A.g (ofE p)) * deriv A.g (ofE p)) (ofE p) :=
    (B.diff_f _ hgB).hasDerivAt.comp (ofE p) (A.diff_g _ hpV).hasDerivAt
  set d := deriv B.f (A.g (ofE p)) * deriv A.g (ofE p)
  have hF : HasFDerivAt (fun q => toE (B.f (A.g (ofE q))))
      (toEL.comp ((((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).comp ofEL)) p := by
    have hf := hh.hasFDerivAt.restrictScalars ℝ
    exact toEL.hasFDerivAt.comp p (hf.comp p ofEL.hasFDerivAt)
  have hp : p ∈ range (𝓡∂ 2) := ⟨_, rfl⟩
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) p := (𝓡∂ 2).uniqueDiffOn p hp
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | ofE q ∈ A.V} :=
    A.isOpen_V.preimage contDiff_ofE.continuous
  have hev : (extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) x₀).symm) =ᶠ[𝓝[range (𝓡∂ 2)] p]
      fun q => toE (B.f (A.g (ofE q))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hpV)]
      with q hq hqV
    have hqI : ((𝓡∂ 2).symm q).1 = q := (𝓡∂ 2).right_inv hq
    have h0 : 0 ≤ (ofE q).im := by rw [← hqI, ofE_im]; exact ((𝓡∂ 2).symm q).2
    rw [Function.comp_apply, extChartAt_pants_apply, extChartAt_coe_symm]
    show toE (B.f ((A.inv ((𝓡∂ 2).symm q).1).down : ℂ)) = _
    rw [hqI, A.inv_down (A.mem_pants _ hqV h0)]
  refine ⟨d, fun v => ?_⟩
  rw [tangentCoordChange_def, (hF.hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin hp)).fderivWithin hU]
  rfl

/-- The tangent coordinate change maps the standard frame to a positive one.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem det_tangentCoordChange_pos {x₀ x : PantsU.{u}}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => tangentCoordChange (𝓡∂ 2) x₀ x x (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  obtain ⟨d, hd⟩ := tangentCoordChange_eq_mul hx
  simp only [hd]
  rw [det_mulC]
  refine Complex.normSq_pos.2 fun h0 => ?_
  have hback : tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [tangentCoordChange_comp ⟨⟨(extChartAt_source (𝓡∂ 2) x₀).symm ▸ hx,
      mem_extChartAt_source x⟩, (extChartAt_source (𝓡∂ 2) x₀).symm ▸ hx⟩,
      tangentCoordChange_self ((extChartAt_source (𝓡∂ 2) x₀).symm ▸ hx)]
  rw [hd, h0, mul_zero] at hback
  have hz : toE 0 = 0 := by ext i; fin_cases i <;> rfl
  rw [hz, map_zero] at hback
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hback
  simp at this

end OpenClosedPants
