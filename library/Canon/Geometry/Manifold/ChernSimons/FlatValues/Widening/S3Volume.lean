import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.S3Orient
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped Manifold ContDiff Real ENNReal Pointwise
open ThreeSphere MeasureTheory

noncomputable section

namespace ChernSimons.FlatValuesS3

/-- The determinant form `form x (J x)` at a point of `S³`, as a continuous alternating map. -/
def nuS3 (x : S3) : E3 [⋀^Fin 3]→L[ℝ] ℝ :=
  { form (x : E4) (J x) with
    cont := by
      show Continuous fun v : Fin 3 → E3 ↦ form (x : E4) (J x) v
      simp only [form_apply]
      apply continuous_D4_comp
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [Fin.cons_zero]
        exact continuous_const
      · simp only [Fin.cons_succ]
        exact (J x).continuous.comp (continuous_apply i) }

/-- `nuS3` is `form x (J x)` on every frame. -/
theorem nuS3_apply (x : S3) (v : Fin 3 → E3) : nuS3 x v = form (x : E4) (J x) v := rfl

/-- The standard basis of `E3`, as a frame, is the standard frame `e_i = single i 1`. -/
theorem coe_e3Basis : (⇑e3Basis : Fin 3 → E3) = fun i ↦ EuclideanSpace.single i 1 := by
  funext i
  simp [e3Basis]

/-- The target of every chart of `S³` is the whole model space. -/
theorem extChartAt_target_S3 (x : S3) : (extChartAt (𝓡 3) x).target = Set.univ := by
  rw [extChartAt_target]
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have h : (chartAt E3 x).target = Set.univ := stereographic'_target _
  simp [h]

/-- Every point of the chart target comes from the chart source. -/
theorem symm_mem_source (x : S3) (y : E3) :
    (extChartAt (𝓡 3) x).symm y ∈ (chartAt E3 x).source := by
  rw [← extChartAt_source (𝓡 3)]
  exact (extChartAt (𝓡 3) x).map_target (by rw [extChartAt_target_S3]; trivial)

/-- The chart at `x` undoes its inverse on the whole model space. -/
theorem chart_symm (x : S3) (y : E3) :
    extChartAt (𝓡 3) x ((extChartAt (𝓡 3) x).symm y) = y :=
  (extChartAt (𝓡 3) x).right_inv (by rw [extChartAt_target_S3]; trivial)

/-- The chart coefficient of `nuS3` in the chart at `x` is `eta x` on the standard frame. -/
theorem nuS3_chart (x : S3) (y : E3) :
    nuS3 ((extChartAt (𝓡 3) x).symm y) (fun i ↦ tangentCoordChange (𝓡 3) x
      ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
        (EuclideanSpace.single i 1)) = eta x y (fun i ↦ EuclideanSpace.single i 1) := by
  set z := (extChartAt (𝓡 3) x).symm y with hz
  have hzs := symm_mem_source x y
  have hJ := J_comp_tangentCoordChange x z hzs
  rw [nuS3_apply, form_apply, eta, form_apply]
  have hG : G x y = (z : E4) := by
    rw [← G_chart x z hzs, hz, chart_symm]
  have hD : ∀ i : Fin 3, J z (tangentCoordChange (𝓡 3) x z z (EuclideanSpace.single i 1)) =
      fderiv ℝ (G x) y (EuclideanSpace.single i 1) := by
    intro i
    have := congrArg (fun L : E3 →L[ℝ] E4 ↦ L (EuclideanSpace.single i 1)) hJ
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this, hz, chart_symm]
  simp only [hD, hG]

/-- The chart coefficient of `nuS3` is continuous on every chart target. -/
theorem continuousOn_nuS3_chart (x : S3) :
    ContinuousOn (fun y ↦ nuS3 ((extChartAt (𝓡 3) x).symm y) (fun i ↦ tangentCoordChange (𝓡 3) x
      ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
        (EuclideanSpace.single i 1))) (extChartAt (𝓡 3) x).target := by
  simp only [nuS3_chart]
  exact (continuous_eta x _).continuousOn

/-- `nuS3` is positive on the standard frame for the sign of `s3Orientation`. -/
theorem pos_nuS3 (x : S3) :
    0 < ((s3Orientation.sign x : ℤ) : ℝ) * nuS3 x fun i ↦ EuclideanSpace.single i 1 := by
  rw [nuS3_apply, ← coe_e3Basis]
  have h0 := form_basis_ne_zero x e3Basis
  have hs : s3Orientation.sign x = if 0 < form (x : E4) (J x) e3Basis then 1 else -1 := rfl
  rw [hs]
  split_ifs with h
  · simpa using h
  · push_cast
    have : form (x : E4) (J x) e3Basis < 0 := lt_of_le_of_ne (not_lt.1 h) h0
    linarith

/-- The last three coordinates of `ℝ⁴`. -/
def piTail : E4 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (i.succ : Fin 4)

/-- The `i`-th coordinate of `piTail w` is the `(i + 1)`-th coordinate of `w`. -/
@[simp] theorem piTail_apply (w : E4) (i : Fin 3) : piTail w i = w i.succ := rfl

/-- The first coordinate of `ℝ⁴`. -/
def piHead : E4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)

/-- `piHead w` is the first coordinate of `w`. -/
@[simp] theorem piHead_apply (w : E4) : piHead w = w 0 := rfl

/-- `ℝ⁴ ≃ ℝ × ℝ³`, first coordinate and the last three, as a measurable equivalence. -/
def splitE4 : E4 ≃ᵐ ℝ × E3 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

/-- `splitE4 w` is the pair of the first coordinate and the last three. -/
theorem splitE4_apply (w : E4) : splitE4 w = (piHead w, piTail w) := rfl

/-- The split `ℝ⁴ ≃ ℝ × ℝ³` preserves volume. -/
theorem measurePreserving_splitE4 : MeasurePreserving splitE4 volume volume := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))

/-- The radial map `Φ_x(w) = w₀ • G_x(w₁, w₂, w₃)`. -/
def radial (x : S3) (w : E4) : E4 := piHead w • G x (piTail w)

/-- The derivative of `radial x`. -/
def radialD (x : S3) (w : E4) : E4 →L[ℝ] E4 :=
  piHead w • ((fderiv ℝ (G x) (piTail w)).comp piTail) + piHead.smulRight (G x (piTail w))

/-- `radialD x w` is the derivative of `radial x` at `w`. -/
theorem hasFDerivAt_radial (x : S3) (w : E4) : HasFDerivAt (radial x) (radialD x w) w := by
  have hG : HasFDerivAt (G x) (fderiv ℝ (G x) (piTail w)) (piTail w) :=
    ((G_contDiff x).differentiable (by simp) _).hasFDerivAt
  exact piHead.hasFDerivAt.smul (hG.comp w piTail.hasFDerivAt)

/-- The Jacobian of the radial map: `det DΦ_x(w) = w₀³ · eta x (w₁, w₂, w₃)`. -/
theorem det_radialD (x : S3) (w : E4) :
    LinearMap.det (radialD x w : E4 →ₗ[ℝ] E4) =
      piHead w ^ 3 * eta x (piTail w) (fun i ↦ EuclideanSpace.single i 1) := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdet := b.det_comp (radialD x w : E4 →ₗ[ℝ] E4) b
  rw [Module.Basis.det_self, mul_one] at hdet
  rw [← hdet]
  have hcols : (fun j ↦ radialD x w (b j)) = fun j ↦
      (Fin.cons (1 : ℝ) (fun _ : Fin 3 ↦ piHead w) : Fin 4 → ℝ) j •
        (Fin.cons (G x (piTail w)) (fun i : Fin 3 ↦
          fderiv ℝ (G x) (piTail w) (EuclideanSpace.single i 1)) : Fin 4 → E4) j := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · have h1 : piTail (b 0) = 0 := by
        ext k
        simp [b, Fin.succ_ne_zero]
      have h2 : piHead (b 0) = 1 := by simp [b]
      simp [radialD, h1, h2]
    · have h1 : piTail (b i.succ) = EuclideanSpace.single i 1 := by
        ext k
        simp [b, Fin.succ_inj]
      have h2 : piHead (b i.succ) = 0 := by simp [b, (Fin.succ_ne_zero i).symm]
      simp [radialD, h1, h2]
  show D4 (fun j ↦ radialD x w (b j)) = _
  rw [hcols, D4.map_smul_univ, eta, form_apply, Fin.prod_univ_succ]
  simp [smul_eq_mul]

/-- `G x` (the inverse of the chart at `x`, into `ℝ⁴`) is injective. -/
theorem G_injective (x : S3) : Function.Injective (G x) := by
  intro u v h
  have h' : (extChartAt (𝓡 3) x).symm u = (extChartAt (𝓡 3) x).symm v := Subtype.ext h
  rw [← chart_symm x u, ← chart_symm x v, h']

/-- `G x` takes values on the unit sphere. -/
theorem norm_G (x : S3) (w : E3) : ‖G x w‖ = 1 := by
  unfold G
  exact mem_sphere_zero_iff_norm.1 ((extChartAt (𝓡 3) x).symm w).2

/-- The set `{w | w₀ ∈ (0, 1), (w₁, w₂, w₃) ∈ B}` of `ℝ⁴`. -/
def coneSet (B : Set E3) : Set E4 := splitE4 ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B)

/-- Membership in `coneSet B`, coordinate by coordinate. -/
theorem mem_coneSet {B : Set E3} {w : E4} :
    w ∈ coneSet B ↔ piHead w ∈ Set.Ioo (0 : ℝ) 1 ∧ piTail w ∈ B := by
  rw [coneSet, Set.mem_preimage, splitE4_apply, Set.mem_prod]

/-- The radial map is injective on `coneSet B`. -/
theorem injOn_radial (x : S3) (B : Set E3) : Set.InjOn (radial x) (coneSet B) := by
  intro u hu v hv h
  rw [mem_coneSet] at hu hv
  have hu0 : 0 < piHead u := hu.1.1
  have hv0 : 0 < piHead v := hv.1.1
  have hn : piHead u = piHead v := by
    have := congrArg norm h
    simp only [radial, norm_smul, norm_G, mul_one, Real.norm_eq_abs, abs_of_pos hu0,
      abs_of_pos hv0] at this
    exact this
  have hG : G x (piTail u) = G x (piTail v) := by
    simp only [radial, hn] at h
    exact smul_right_injective E4 hv0.ne' h
  have ht := G_injective x hG
  apply splitE4.injective
  rw [splitE4_apply, splitE4_apply, hn, ht]

/-- The radial map carries `coneSet B` onto the cone `(0, 1) • G_x(B)`. -/
theorem radial_image (x : S3) (B : Set E3) :
    radial x '' coneSet B =
      Set.Ioo (0 : ℝ) 1 • ((↑) '' ((extChartAt (𝓡 3) x).symm '' B) : Set E4) := by
  ext z
  rw [Set.mem_smul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_coneSet] at hw
    exact ⟨piHead w, hw.1, G x (piTail w),
      ⟨(extChartAt (𝓡 3) x).symm (piTail w), ⟨piTail w, hw.2, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨r, hr, y, ⟨s, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    have h := splitE4.apply_symm_apply (r, b)
    rw [splitE4_apply, Prod.mk.injEq] at h
    refine ⟨splitE4.symm (r, b), ?_, ?_⟩
    · rw [mem_coneSet, h.1, h.2]
      exact ⟨hr, hb⟩
    · simp only [radial, h.1, h.2]
      rfl

/-- `∫₀¹ r³ dr = 1/4`, as a lower integral. -/
theorem lintegral_Ioo_abs_cube :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|r| ^ 3) = ENNReal.ofReal (1 / 4) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by rw [abs_of_pos hr.1]),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  · exact ((continuous_abs.pow 3).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · exact ae_of_all _ (fun r ↦ by positivity)

/-- The volume of `Φ_x(coneSet B)` is `¼ ∫_B |eta x|`. -/
theorem volume_radial_image (x : S3) {B : Set E3} (hB : MeasurableSet B) :
    volume (radial x '' coneSet B) = ENNReal.ofReal (1 / 4) *
      ∫⁻ y in B, ENNReal.ofReal |eta x y (fun i ↦ EuclideanSpace.single i 1)| := by
  have hs : MeasurableSet (coneSet B) := splitE4.measurable (measurableSet_Ioo.prod hB)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun w _ ↦ (hasFDerivAt_radial x w).hasFDerivWithinAt) (injOn_radial x B)]
  have hF : ∀ w, ENNReal.ofReal |(radialD x w).det| =
      (fun p : ℝ × E3 ↦ ENNReal.ofReal (|p.1| ^ 3) *
        ENNReal.ofReal |eta x p.2 (fun i ↦ EuclideanSpace.single i 1)|) (splitE4 w) := by
    intro w
    show _ = ENNReal.ofReal (|piHead w| ^ 3) *
      ENNReal.ofReal |eta x (piTail w) (fun i ↦ EuclideanSpace.single i 1)|
    rw [← ENNReal.ofReal_mul (by positivity), ← abs_pow, ← abs_mul]
    exact congrArg (fun t ↦ ENNReal.ofReal |t|) (det_radialD x w)
  have key := measurePreserving_splitE4.setLIntegral_comp_preimage_emb
    splitE4.measurableEmbedding (fun p : ℝ × E3 ↦ ENNReal.ofReal (|p.1| ^ 3) *
        ENNReal.ofReal |eta x p.2 (fun i ↦ EuclideanSpace.single i 1)|)
      (Set.Ioo (0 : ℝ) 1 ×ˢ B)
  calc ∫⁻ w in coneSet B, ENNReal.ofReal |(radialD x w).det|
      = ∫⁻ w in splitE4 ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B), (fun p : ℝ × E3 ↦
          ENNReal.ofReal (|p.1| ^ 3) *
            ENNReal.ofReal |eta x p.2 (fun i ↦ EuclideanSpace.single i 1)|) (splitE4 w) :=
        lintegral_congr (fun w ↦ hF w)
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ B, ENNReal.ofReal (|p.1| ^ 3) *
          ENNReal.ofReal |eta x p.2 (fun i ↦ EuclideanSpace.single i 1)| := key
    _ = _ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_mul (f := fun r : ℝ ↦ ENNReal.ofReal (|r| ^ 3))
          (g := fun y : E3 ↦ ENNReal.ofReal |eta x y (fun i ↦ EuclideanSpace.single i 1)|)
          ((continuous_abs.pow 3).measurable.ennreal_ofReal.aemeasurable)
          ((continuous_eta x _).abs.measurable.ennreal_ofReal.aemeasurable),
        lintegral_Ioo_abs_cube]

/-- The surface measure of the image of `B` under the inverse of the chart at `x` is
`∫_B |eta x|`. -/
theorem toSphere_symm_image (x : S3) {B : Set E3} (hB : MeasurableSet B) :
    (volume : Measure E4).toSphere ((extChartAt (𝓡 3) x).symm '' B) =
      ∫⁻ y in B, ENNReal.ofReal |eta x y (fun i ↦ EuclideanSpace.single i 1)| := by
  have ht : B ⊆ (extChartAt (𝓡 3) x).target := by
    rw [extChartAt_target_S3]
    exact Set.subset_univ B
  have hm : MeasurableSet ((extChartAt (𝓡 3) x).symm '' B) :=
    hB.image_of_continuousOn_injOn ((continuousOn_extChartAt_symm x).mono ht)
      ((extChartAt (𝓡 3) x).symm.injOn.mono ht)
  rw [Measure.toSphere_apply' _ hm, ← radial_image, volume_radial_image x hB,
    finrank_euclideanSpace_fin, ← mul_assoc]
  have h4 : ((4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h4, one_mul]

/-- The chart at `x` is almost everywhere measurable for the surface measure on its source. -/
theorem aemeasurable_extChartAt_S3 (x : S3) : AEMeasurable (extChartAt (𝓡 3) x)
    (((volume : Measure E4).toSphere).restrict (chartAt E3 x).source) := by
  have hc : ContinuousOn (extChartAt (𝓡 3) x) (chartAt E3 x).source := by
    have h := continuousOn_extChartAt (I := 𝓡 3) x
    rwa [extChartAt_source] at h
  have hs : MeasurableSet (chartAt E3 x).source := (chartAt E3 x).open_source.measurableSet
  exact ContinuousOn.aemeasurable (μ := (volume : Measure E4).toSphere) hc hs

/-- The points of the chart source at `x` whose chart point lies in `B` are the image of `B`
under the inverse chart. -/
theorem preimage_inter_source_S3 (x : S3) (B : Set E3) :
    (extChartAt (𝓡 3) x) ⁻¹' B ∩ (chartAt E3 x).source = (extChartAt (𝓡 3) x).symm '' B := by
  have ht : B ⊆ (extChartAt (𝓡 3) x).target := by
    rw [extChartAt_target_S3]
    exact Set.subset_univ B
  rw [(extChartAt (𝓡 3) x).symm_image_eq_source_inter_preimage ht, extChartAt_source,
    Set.inter_comm]

/-- The surface measure, read in the chart at `x`, is `|eta x|` times Lebesgue measure. -/
theorem map_chart_eta (x : S3) :
    (((volume : Measure E4).toSphere).restrict (chartAt E3 x).source).map (extChartAt (𝓡 3) x) =
      (volume : Measure E3).withDensity fun y ↦
        ENNReal.ofReal |eta x y (fun i ↦ EuclideanSpace.single i 1)| := by
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_extChartAt_S3 x) hB,
    Measure.restrict_apply' (chartAt E3 x).open_source.measurableSet, withDensity_apply _ hB,
    preimage_inter_source_S3, toSphere_symm_image x hB]

/-- The clause `map_chart` for the surface measure and `nuS3`, at every chart. -/
theorem map_chart_S3 (x : S3) :
    (((volume : Measure E4).toSphere).restrict (chartAt E3 x).source).map (extChartAt (𝓡 3) x) =
      (volume.restrict (extChartAt (𝓡 3) x).target).withDensity fun y ↦
        ENNReal.ofReal |nuS3 ((extChartAt (𝓡 3) x).symm y) fun i ↦ tangentCoordChange (𝓡 3) x
          ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
            (EuclideanSpace.single i 1)| := by
  have h : (fun y ↦
        ENNReal.ofReal |nuS3 ((extChartAt (𝓡 3) x).symm y) fun i ↦ tangentCoordChange (𝓡 3) x
          ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
            (EuclideanSpace.single i 1)|) =
      fun y ↦ ENNReal.ofReal |eta x y (fun i ↦ EuclideanSpace.single i 1)| :=
    funext fun y ↦ by rw [nuS3_chart]
  rw [h, extChartAt_target_S3, Measure.restrict_univ]
  exact map_chart_eta x

/-- The surface measure of `S³` is `2π²`. -/
theorem toSphere_univ_S3 :
    (volume : Measure E4).toSphere Set.univ = ENNReal.ofReal (2 * π ^ 2) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball, finrank_euclideanSpace_fin,
    Fintype.card_fin]
  have hΓ : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hs : √π ^ 4 = π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  rw [hΓ, hs, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The round oriented volume of `(S³, s3Orientation)`: the surface measure of the unit sphere
of `ℝ⁴` and the determinant form `form x (J x)`. -/
def roundVolume : OrientedVolume S3 s3Orientation :=
  { μ := (volume : Measure E4).toSphere
    ν := nuS3
    pos := pos_nuS3
    map_chart := map_chart_S3
    continuousOn_chart := continuousOn_nuS3_chart }

/-- The mass of the round oriented volume is `2π²`. -/
theorem roundVolume_mass : roundVolume.μ Set.univ = ENNReal.ofReal (2 * π ^ 2) :=
  toSphere_univ_S3

end ChernSimons.FlatValuesS3
