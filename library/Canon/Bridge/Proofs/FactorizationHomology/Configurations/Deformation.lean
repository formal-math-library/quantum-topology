/-
Small embeddings of a plane deformed into round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Straightening

/-!
# Deforming a small embedding into a round disc

Read in the coordinate of the disc, an embedding of the plane shrunk by a small factor `u` is
deformed, through small embeddings, into the disc whose factor is `u` times the complex linear part
of the derivative at the origin: the dilations at the origin tend to the derivative, while its
antilinear part is removed. An embedding that is round to start with is not moved.

## Main definitions

* `FactorizationHomology.Bridge.shrinkMap`: the shrinking of the disc, read on the plane.
* `FactorizationHomology.Bridge.deformMap`: the deformation.

## Main results

* `FactorizationHomology.Bridge.deformMap_zero`, `FactorizationHomology.Bridge.deformMap_one`,
  `FactorizationHomology.Bridge.deformMap_round`: its ends, and round discs are fixed.
* `FactorizationHomology.Bridge.exists_deform_scale`: one factor serves a compact family.
-/

open Set Metric Topology
open scoped unitInterval ContDiff ComplexConjugate

noncomputable section

namespace FactorizationHomology.Bridge

/-- A map with positive Jacobian that is injective on the image of an embedding gives an
embedding after it. -/
theorem IsPlaneEmbedding.comp_of_injOn {g h : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hdet : ∀ z, 0 < LinearMap.det (fderiv ℝ g z : ℂ →ₗ[ℝ] ℂ)) (hh : IsPlaneEmbedding h)
    (hinj : InjOn g (range h)) : IsPlaneEmbedding (g ∘ h) where
  contDiff := hg.comp hh.contDiff
  injective x y e := hh.injective (hinj (mem_range_self x) (mem_range_self y) e)
  det_pos z := by
    rw [fderiv_comp z (hg.differentiable (by simp) _) (hh.differentiable _)]
    show 0 < LinearMap.det ((fderiv ℝ g (h z) : ℂ →ₗ[ℝ] ℂ).comp (fderiv ℝ h z : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    exact mul_pos (hdet _) (hh.det_pos _)

theorem contDiff_uncurry_squeeze : ContDiff ℝ ∞ fun q : ℝ × ℂ => squeeze q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => 1 + ‖q.1 • q.2‖ ^ 2 :=
    contDiff_const.add ((contDiff_fst.smul contDiff_snd).norm_sq ℝ)
  exact ((h.sqrt fun q => by positivity).inv fun q => by positivity).smul contDiff_snd

theorem continuous_fderiv_squeeze :
    Continuous fun q : ℝ × ℂ => fderiv ℝ (squeeze q.1) q.2 := by
  have h : ∀ q : ℝ × ℂ, fderiv ℝ (squeeze q.1) q.2 =
      (fderiv ℝ (fun p : ℝ × ℂ => squeeze p.1 p.2) q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
    fun q => by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => squeeze p.1 p.2) _ (q.1, q.2) :=
      (contDiff_uncurry_squeeze.differentiable (by simp) (q.1, q.2)).hasFDerivAt
    exact (h1.comp (f := fun z : ℂ => (q.1, z)) q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  simp only [h]
  exact (contDiff_uncurry_squeeze.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The squeeze that goes with shrinking the disc by the factor `w`. -/
def shrinkSqueeze (w : ℝ) : ℝ := √(1 - w ^ 2)

@[fun_prop]
theorem continuous_shrinkSqueeze : Continuous shrinkSqueeze := by
  unfold shrinkSqueeze
  fun_prop

theorem norm_squeeze_le_two {w : ℝ} (hw : |w| ≤ 1 / 2) (v : ℂ) :
    ‖squeeze (shrinkSqueeze w) v‖ ≤ 2 := by
  have hk : (1 / 2 : ℝ) ≤ shrinkSqueeze w := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_abs w, abs_nonneg w]
  have h := norm_squeeze_one_lt (shrinkSqueeze w • v)
  rw [← smul_squeeze, norm_smul, Real.norm_of_nonneg (by linarith)] at h
  nlinarith [norm_nonneg (squeeze (shrinkSqueeze w) v)]

/-- Shrinking the disc by the factor `w`, read on the plane through the squeeze. -/
def shrinkMap (w : ℝ) (v : ℂ) : ℂ := w • squeeze (shrinkSqueeze w) v

@[simp]
theorem shrinkMap_one (v : ℂ) : shrinkMap 1 v = v := by simp [shrinkMap, shrinkSqueeze]

theorem norm_shrinkMap_le {w : ℝ} (hw : |w| ≤ 1 / 2) (v : ℂ) : ‖shrinkMap w v‖ ≤ 2 * |w| := by
  rw [shrinkMap, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_squeeze_le_two hw v) (abs_nonneg w)

theorem squeeze_one_shrinkMap {w : ℝ} (hw : |w| ≤ 1) (v : ℂ) :
    squeeze 1 (shrinkMap w v) = w • squeeze 1 v := by
  have h0 : 0 ≤ 1 - w ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
  have hA : 0 < 1 + (1 - w ^ 2) * ‖v‖ ^ 2 := by positivity
  have hn : ∀ x : ℂ, √(1 + ‖shrinkSqueeze w • x‖ ^ 2) = √(1 + (1 - w ^ 2) * ‖x‖ ^ 2) := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, shrinkSqueeze, Real.sq_sqrt h0]
  have hB : 1 + ‖(√(1 + (1 - w ^ 2) * ‖v‖ ^ 2))⁻¹ • w • v‖ ^ 2 =
      (1 + ‖v‖ ^ 2) / (1 + (1 - w ^ 2) * ‖v‖ ^ 2) := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hA.le]
    field_simp
    ring
  simp only [shrinkMap, squeeze, hn, one_smul, smul_comm w]
  rw [hB, Real.sqrt_div' _ hA.le, inv_div, smul_smul, div_mul_eq_mul_div,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hA).ne', one_div, smul_comm]

theorem isPlaneEmbedding_shrinkMap {w : ℝ} (hw : w ≠ 0) : IsPlaneEmbedding (shrinkMap w) :=
  (isPlaneEmbedding_real_smul hw).comp (isPlaneEmbedding_squeeze _)

theorem continuous_uncurry_shrinkMap : Continuous fun q : ℝ × ℂ => shrinkMap q.1 q.2 := by
  have h : Continuous fun q : ℝ × ℂ => squeeze (shrinkSqueeze q.1) q.2 :=
    continuous_squeeze (by fun_prop) continuous_snd
  unfold shrinkMap
  exact continuous_fst.smul h

theorem continuous_fderiv_shrinkMap :
    Continuous fun q : ℝ × ℂ => fderiv ℝ (shrinkMap q.1) q.2 := by
  have h : ∀ q : ℝ × ℂ, fderiv ℝ (shrinkMap q.1) q.2 =
      q.1 • fderiv ℝ (squeeze (shrinkSqueeze q.1)) q.2 := fun q =>
    (((isPlaneEmbedding_squeeze _).differentiable q.2).hasFDerivAt.const_smul q.1).fderiv
  have h' : Continuous fun q : ℝ × ℂ => fderiv ℝ (squeeze (shrinkSqueeze q.1)) q.2 :=
    continuous_fderiv_squeeze.comp (f := fun q : ℝ × ℂ => (shrinkSqueeze q.1, q.2)) (by fun_prop)
  simp only [h]
  exact continuous_fst.smul h'

section dilation

variable {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
include hf

theorem hasFDerivAt_dilation (w : ℝ) (y : ℂ) :
    HasFDerivAt (dilation f w) (fderiv ℝ f (w • y)) y := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dilation_zero, zero_smul]
    exact (fderiv ℝ f 0).hasFDerivAt
  have e : dilation f w = fun y => w⁻¹ • (f (w • y) - f 0) := funext fun y => by
    rw [← smul_dilation hf, inv_smul_smul₀ hw]
  rw [e]
  refine ((((hf.differentiable (by simp)) (w • y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_smul w)).sub_const (f 0)).const_smul w⁻¹ |>.congr_fderiv ?_
  ext v
  simp [inv_smul_smul₀ hw]

omit hf in
theorem norm_dilation_le_mul {M R w : ℝ} (hM : ∀ z, ‖z‖ ≤ R → ‖fderiv ℝ f z‖ ≤ M) {y : ℂ}
    (h : |w| * ‖y‖ ≤ R) : ‖dilation f w y‖ ≤ M * ‖y‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖y‖) fun θ hθ => ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hθ
  refine (fderiv ℝ f _).le_of_opNorm_le (hM _ ?_) y
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ.1, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hθ.2).trans h

end dilation

/-- The dilation at the origin of a map, in the coordinate of the disc. -/
def straightMap (f : ℂ → ℂ) (w : ℝ) : ℂ → ℂ := dilation f w ∘ squeeze (shrinkSqueeze w)

theorem straightMap_zero (f : ℂ → ℂ) (v : ℂ) : straightMap f 0 v = fderiv ℝ f 0 (squeeze 1 v) := by
  simp [straightMap, dilation_zero, shrinkSqueeze]

section straightMap

variable {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
include hf

theorem smul_straightMap (w : ℝ) (v : ℂ) :
    w • straightMap f w v = f (shrinkMap w v) - f 0 :=
  smul_dilation hf w _

theorem fderiv_straightMap (w : ℝ) (v : ℂ) :
    fderiv ℝ (straightMap f w) v = (fderiv ℝ f (shrinkMap w v)).comp
      (fderiv ℝ (squeeze (shrinkSqueeze w)) v) :=
  ((hasFDerivAt_dilation hf w _).comp v
    ((isPlaneEmbedding_squeeze _).differentiable v).hasFDerivAt).fderiv

theorem isPlaneEmbedding_straightMap
    (hdet : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) {δ w : ℝ} (hw : |w| ≤ 1 / 2)
    (hδ : 2 * |w| ≤ δ) (hinj : InjOn f (closedBall 0 δ)) : IsPlaneEmbedding (straightMap f w) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [funext (straightMap_zero f)]
    exact (IsPlaneEmbedding.of_linear _ (hdet 0)).comp isPlaneEmbedding_squeeze_one
  have e : straightMap f w = (fun z : ℂ => w⁻¹ • z) ∘ fun v => f (shrinkMap w v) - f 0 :=
    funext fun v => by rw [Function.comp_apply, ← smul_straightMap hf, inv_smul_smul₀ hw0]
  rw [e]
  refine (isPlaneEmbedding_real_smul (inv_ne_zero hw0)).comp
    ((IsPlaneEmbedding.comp_of_injOn hf hdet (isPlaneEmbedding_shrinkMap hw0)
      (hinj.mono ?_)).sub_const (f 0))
  rintro _ ⟨v, rfl⟩
  exact mem_closedBall_zero_iff.2 ((norm_shrinkMap_le hw v).trans hδ)

omit hf in
theorem norm_straightMap_le {M w : ℝ} (hM : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ f z‖ ≤ M)
    (hw : |w| ≤ 1 / 2) (v : ℂ) : ‖straightMap f w v‖ ≤ 2 * M := by
  have h2 := norm_squeeze_le_two hw v
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine (norm_dilation_le_mul hM (R := 1) ?_).trans ?_
  · nlinarith [abs_nonneg w, norm_nonneg (squeeze (shrinkSqueeze w) v)]
  · rw [mul_comm 2 M]
    exact mul_le_mul_of_nonneg_left h2 hM0

end straightMap

/-- The dilations of a round map are all the map. -/
theorem straightMap_round (c a : ℂ) {w : ℝ} (hw : |w| ≤ 1) (v : ℂ) :
    straightMap (fun z => c + a * squeeze 1 z) w v = a * squeeze 1 v := by
  set f : ℂ → ℂ := fun z => c + a * squeeze 1 z with hf'
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add (contDiff_const.mul isPlaneEmbedding_squeeze_one.contDiff)
  have hne : ∀ w : ℝ, w ≠ 0 → |w| ≤ 1 → straightMap f w v = a * squeeze 1 v := fun w hw0 hw1 => by
    refine smul_right_injective ℂ hw0 ?_
    show w • straightMap f w v = w • (a * squeeze 1 v)
    rw [smul_straightMap hf, hf']
    simp [squeeze_one_shrinkMap hw1, mul_left_comm]
  rcases eq_or_ne w 0 with rfl | hw0
  · have hc : Continuous fun w : ℝ => straightMap f w v :=
      Continuous.comp (g := fun q : ℝ × ℂ => dilation f q.1 q.2)
        ((continuous_dilation (T := Unit) (f := fun _ => f)
          ((hf.continuous_fderiv (by simp)).comp continuous_snd)).comp
            (f := fun q : ℝ × ℂ => ((), q.1, q.2)) (by fun_prop))
        (continuous_id.prodMk (continuous_squeeze continuous_shrinkSqueeze continuous_const))
    refine tendsto_nhds_unique ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) one_pos)]
      with x hx hx1
    exact (hne x hx (by simpa using (mem_ball_zero_iff.1 hx1).le)).symm
  · exact hne w hw0 hw

/-- The complex linear part of a real linear map of the plane. -/
def complexPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - Complex.I * L Complex.I) / 2

/-- The antilinear part of a real linear map of the plane. -/
def antiPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + Complex.I * L Complex.I) / 2

theorem normSq_antiPart_lt {L : ℂ →L[ℝ] ℂ} (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) :
    Complex.normSq (antiPart L) < Complex.normSq (complexPart L) := by
  rw [← realLinear_eq L, det_realLinear] at hL
  exact sub_pos.1 hL

theorem complexPart_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) :
    complexPart L ≠ 0 := fun e => by
  have := normSq_antiPart_lt hL
  rw [e, map_zero] at this
  exact this.not_ge (Complex.normSq_nonneg _)

/-- The linear map that takes `L` to `L` with its antilinear part multiplied by `1 - s`. -/
def linearFix (L : ℂ →L[ℝ] ℂ) (s : ℝ) : ℂ →L[ℝ] ℂ :=
  realLinear (1 + s * Complex.normSq (antiPart L) /
      (Complex.normSq (complexPart L) - Complex.normSq (antiPart L) : ℝ))
    (-(s * complexPart L * antiPart L) /
      (Complex.normSq (complexPart L) - Complex.normSq (antiPart L) : ℝ))

theorem linearFix_comp {L : ℂ →L[ℝ] ℂ} (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) (s : ℝ) (z : ℂ) :
    linearFix L s (L z) = realLinear (complexPart L) ((1 - s : ℝ) * antiPart L) z := by
  have h := sub_pos.2 (normSq_antiPart_lt hL)
  conv_lhs => rw [show L z = realLinear (complexPart L) (antiPart L) z from
    (congrArg (fun M : ℂ →L[ℝ] ℂ => M z) (realLinear_eq L)).symm]
  simp only [linearFix, realLinear_apply, map_add, map_mul, Complex.conj_conj]
  set a := complexPart L
  set b := antiPart L
  have h' : (Complex.normSq a - Complex.normSq b : ℂ) ≠ 0 := by
    exact_mod_cast h.ne'
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self] at h'
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem det_linearFix_pos {L : ℂ →L[ℝ] ℂ} (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < LinearMap.det (linearFix L s : ℂ →ₗ[ℝ] ℂ) := by
  have e : (linearFix L s : ℂ →ₗ[ℝ] ℂ) ∘ₗ (L : ℂ →ₗ[ℝ] ℂ) =
      (realLinear (complexPart L) ((1 - s : ℝ) * antiPart L) : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun z => linearFix_comp hL s z
  have h := congrArg LinearMap.det e
  rw [LinearMap.det_comp, det_realLinear, map_mul, Complex.normSq_ofReal] at h
  refine pos_of_mul_pos_left ?_ hL.le
  rw [h]
  have h1 : (1 - s) * (1 - s) ≤ 1 :=
    mul_le_one₀ (sub_le_self _ hs.1) (sub_nonneg.2 hs.2) (sub_le_self _ hs.1)
  nlinarith [normSq_antiPart_lt hL,
    mul_le_of_le_one_left (Complex.normSq_nonneg (antiPart L)) h1]

/-- The deformation of `f`, shrunk by `u`, into a round disc: its displacement from `f 0` at the
time `s`. -/
def deformMap (f : ℂ → ℂ) (u : ℝ) (s : I) (v : ℂ) : ℂ :=
  u • linearFix (fderiv ℝ f 0) s (straightMap f ((1 - s) * u) v)

section deformMap

variable {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
  (hdet : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ))

include hf in
theorem deformMap_zero (u : ℝ) (v : ℂ) : deformMap f u 0 v = f (shrinkMap u v) - f 0 := by
  simp [deformMap, linearFix, smul_straightMap hf]

include hdet in
theorem deformMap_one (u : ℝ) (v : ℂ) :
    deformMap f u 1 v = (u : ℂ) * complexPart (fderiv ℝ f 0) * squeeze 1 v := by
  simp [deformMap, straightMap_zero, linearFix_comp (hdet 0), mul_assoc]

include hf hdet in
theorem isPlaneEmbedding_deformMap {δ u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) (hδ : 2 * u ≤ δ)
    (hinj : InjOn f (closedBall 0 δ)) (s : I) : IsPlaneEmbedding (deformMap f u s) := by
  have hw : |(1 - (s : ℝ)) * u| ≤ u := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_of_pos hu.1]
    exact mul_le_of_le_one_left hu.1.le (sub_le_self _ s.2.1)
  exact (isPlaneEmbedding_real_smul hu.1.ne').comp
    ((IsPlaneEmbedding.of_linear _ (det_linearFix_pos (hdet 0) s.2)).comp
      (isPlaneEmbedding_straightMap hf hdet (hw.trans hu.2) (by linarith) hinj))

include hf in
theorem fderiv_deformMap (u : ℝ) (s : I) (v : ℂ) :
    fderiv ℝ (deformMap f u s) v = u • (linearFix (fderiv ℝ f 0) s).comp
      (fderiv ℝ (straightMap f ((1 - s) * u)) v) := by
  have h : DifferentiableAt ℝ (straightMap f ((1 - (s : ℝ)) * u)) v :=
    ((hasFDerivAt_dilation hf _ _).comp v
      ((isPlaneEmbedding_squeeze _).differentiable v).hasFDerivAt).differentiableAt
  exact (((linearFix (fderiv ℝ f 0) s).hasFDerivAt.comp v h.hasFDerivAt).const_smul u).fderiv

end deformMap

/-- A round map is not moved. -/
theorem deformMap_round (c a : ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : I)
    (v : ℂ) :
    deformMap (fun z => c + a * squeeze 1 z) u s v = (u : ℂ) * a * squeeze 1 v := by
  set f : ℂ → ℂ := fun z => c + a * squeeze 1 z
  have hL : fderiv ℝ f 0 = realLinear a 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [realLinear_apply, zero_mul, add_zero]
    -- the derivative at `z` is read on the dilation at the squeezed point
    have h : ∀ y : ℂ, fderiv ℝ f 0 (squeeze 1 y) = a * squeeze 1 y := fun y =>
      (straightMap_zero f y).symm.trans (straightMap_round c a (by simp) y)
    obtain ⟨y, hy⟩ : ∃ y, squeeze 1 y = (2 * (1 + ‖z‖))⁻¹ • z := by
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm ((2 * (1 + ‖z‖))⁻¹ • z), ?_⟩
      rw [squeeze_one_eq]
      refine (OpenPartialHomeomorph.univUnitBall (E := ℂ)).right_inv (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg z]
    have h2 := h y
    rw [hy, map_smul, mul_smul_comm] at h2
    exact smul_right_injective ℂ (by positivity : (2 * (1 + ‖z‖))⁻¹ ≠ 0) h2
  have hb : antiPart (realLinear a 0) = 0 := by simp [antiPart, mul_left_comm]
  have hw : |(1 - (s : ℝ)) * u| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_of_nonneg hu.1]
    exact mul_le_one₀ (sub_le_self _ s.2.1) hu.1 hu.2
  rw [deformMap, straightMap_round c a hw]
  simp [linearFix, hL, hb, mul_assoc]

section family

variable {T : Type*} [TopologicalSpace T] {f : T → ℂ → ℂ} (hf : ∀ t, ContDiff ℝ ∞ (f t))
  (hdet : ∀ t z, 0 < LinearMap.det (fderiv ℝ (f t) z : ℂ →ₗ[ℝ] ℂ))
  (hc : Continuous fun q : T × ℂ => fderiv ℝ (f q.1) q.2)
include hdet hc

theorem continuous_linearFix :
    Continuous fun q : T × ℝ => linearFix (fderiv ℝ (f q.1) 0) q.2 := by
  have hL : Continuous fun q : T × ℝ => fderiv ℝ (f q.1) 0 :=
    hc.comp (continuous_fst.prodMk continuous_const)
  have hd : ∀ q : T × ℝ, ((Complex.normSq (complexPart (fderiv ℝ (f q.1) 0)) -
      Complex.normSq (antiPart (fderiv ℝ (f q.1) 0)) : ℝ) : ℂ) ≠ 0 := fun q =>
    Complex.ofReal_ne_zero.2 (sub_pos.2 (normSq_antiPart_lt (hdet q.1 0))).ne'
  unfold linearFix realLinear complexPart antiPart at *
  fun_prop (disch := exact hd)

theorem continuous_deformMap (u : ℝ) :
    Continuous fun q : (T × I) × ℂ => deformMap (f q.1.1) u q.1.2 q.2 := by
  have h1 : Continuous fun q : (T × I) × ℂ => straightMap (f q.1.1) ((1 - q.1.2) * u) q.2 :=
    (continuous_dilation hc).comp (f := fun q : (T × I) × ℂ =>
      (q.1.1, (1 - (q.1.2 : ℝ)) * u, squeeze (shrinkSqueeze ((1 - (q.1.2 : ℝ)) * u)) q.2))
      ((continuous_fst.comp continuous_fst).prodMk ((by fun_prop : Continuous
          fun q : (T × I) × ℂ => (1 - (q.1.2 : ℝ)) * u).prodMk
        (continuous_squeeze (by fun_prop) continuous_snd)))
  exact (((continuous_linearFix hdet hc).comp
    (f := fun q : (T × I) × ℂ => (q.1.1, (q.1.2 : ℝ))) (by fun_prop)).clm_apply h1).const_smul u

include hf in
theorem continuous_fderiv_deformMap (u : ℝ) :
    Continuous fun q : (T × I) × ℂ => fderiv ℝ (deformMap (f q.1.1) u q.1.2) q.2 := by
  simp only [fderiv_deformMap (hf _), fderiv_straightMap (hf _)]
  have h1 : Continuous fun q : (T × I) × ℂ =>
      fderiv ℝ (f q.1.1) (shrinkMap ((1 - q.1.2) * u) q.2) :=
    hc.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_uncurry_shrinkMap.comp
        (f := fun q : (T × I) × ℂ => ((1 - (q.1.2 : ℝ)) * u, q.2)) (by fun_prop)))
  have h2 : Continuous fun q : (T × I) × ℂ =>
      fderiv ℝ (squeeze (shrinkSqueeze ((1 - q.1.2) * u))) q.2 :=
    continuous_fderiv_squeeze.comp
      (f := fun q : (T × I) × ℂ => (shrinkSqueeze ((1 - (q.1.2 : ℝ)) * u), q.2)) (by fun_prop)
  exact (((continuous_linearFix hdet hc).comp
    (f := fun q : (T × I) × ℂ => (q.1.1, (q.1.2 : ℝ))) (by fun_prop)).clm_comp
      (h1.clm_comp h2)).const_smul u

include hf in
/-- Over a compact family one factor makes all the deformations as small as wanted, and keeps
the maps near the origin as close as wanted to their values there. -/
theorem exists_deform_scale [CompactSpace T] {R : ℝ} (hR : 0 < R) :
    ∃ u ∈ Ioc (0 : ℝ) (1 / 2), (∀ t s v, ‖deformMap (f t) u s v‖ < R) ∧
      ∀ t, ∀ z ∈ closedBall (0 : ℂ) (2 * u), ‖f t z - f t 0‖ < R := by
  obtain ⟨M, hM'⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
    (f := fun q : T × ℂ => fderiv ℝ (f q.1) q.2) hc.continuousOn
  obtain ⟨K, hK'⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun q : T × ℝ => linearFix (fderiv ℝ (f q.1) 0) q.2) (continuous_linearFix hdet hc).continuousOn
  set B : ℝ := 2 * (|M| + 1) * (|K| + 1)
  set u := min (1 / 2) (R / (2 * B))
  have hB : 2 ≤ B := by nlinarith [abs_nonneg M, abs_nonneg K]
  have hu : 0 < u := lt_min one_half_pos (by positivity)
  have hu' : u * B < R := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hM : ∀ t z, ‖z‖ ≤ 1 → ‖fderiv ℝ (f t) z‖ ≤ |M| + 1 := fun t z hz =>
    (hM' (t, z) ⟨trivial, mem_closedBall_zero_iff.2 hz⟩).trans (by linarith [le_abs_self M])
  refine ⟨u, ⟨hu, min_le_left _ _⟩, fun t s v => ?_, fun t z hz => ?_⟩
  · have hw : |(1 - (s : ℝ)) * u| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_of_pos hu]
      exact (mul_le_of_le_one_left hu.le (sub_le_self _ s.2.1)).trans (min_le_left _ _)
    have hL : ‖linearFix (fderiv ℝ (f t) 0) (s : ℝ)‖ ≤ |K| + 1 :=
      (hK' (t, (s : ℝ)) ⟨trivial, s.2⟩).trans (by linarith [le_abs_self K])
    refine lt_of_le_of_lt ?_ hu'
    rw [deformMap, norm_smul, Real.norm_of_nonneg hu.le]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    refine ((linearFix _ _).le_of_opNorm_le hL _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_straightMap_le (hM t) hw v)
      (by positivity)).trans_eq ?_
    ring
  · rw [mem_closedBall_zero_iff] at hz
    have hball : (2 * u) ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (R / (2 * B))]
    have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hf t).differentiable (by simp) x)
      (fun x hx => hM t x (mem_closedBall_zero_iff.1 hx))
      (mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 (hz.trans hball))
    rw [sub_zero] at h
    nlinarith [norm_nonneg z, abs_nonneg K, abs_nonneg M]

end family

end FactorizationHomology.Bridge

end
