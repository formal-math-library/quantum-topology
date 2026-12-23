/-
The trefoil as the zero set of a function on the 3-sphere, with an exact tube.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.CassonGordon.Trefoil.Sections
import Canon.Lemmas.CassonGordon.Trefoil.WeightedScaling
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeShrink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The trefoil on the 3-sphere

The zeros of `z² + w³` on the 3-sphere are the orbit of one point under the rotations of weights
three and two.  Rotating a small slice gives a tube in which a positive multiple of
`-(z² + w³)` is exactly `w e^{6it}` near the core, so this multiple cuts out the knot.

## Main definitions

* `Knot.CassonGordon.Hex.knot`, `Knot.CassonGordon.Hex.tube`,
  `Knot.CassonGordon.Hex.cutOut`: the knot, its tube and the function.
* `Knot.CassonGordon.Hex.weight`: the positive factor of the function.

## Main results

* `Knot.CassonGordon.Hex.mem_carrier_iff`: the knot is the zero set.
* `Knot.CassonGordon.Hex.preservesOrientation_tube`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot.CassonGordon.Hex

/-- A cube root of `1 - η` near one, on a small disc. -/
theorem exists_slice : ∃ (r : ℝ) (W : ℂ → ℂ), 0 < r ∧ r < 1 ∧ AnalyticOnNhd ℂ W (ball 0 r) ∧
    W 0 = 1 ∧ (∀ η ∈ ball (0 : ℂ) r, W η ^ 3 = 1 - η) ∧ deriv W 0 = -(1 / 3) := by
  have hf : AnalyticAt ℂ (fun v : ℂ => 1 - v ^ 3) 1 := analyticAt_const.sub (analyticAt_id.pow 3)
  have hd : HasDerivAt (fun v : ℂ => 1 - v ^ 3) (-3) 1 := by
    simpa using (hasDerivAt_pow 3 (1 : ℂ)).const_sub 1
  obtain ⟨-, r, W, -, hr, h0, hWa, hW, -⟩ :=
    exists_inverse hf (by rw [hd.deriv]; norm_num) (by norm_num)
  refine ⟨min r (1 / 2), W, lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    hWa.mono (ball_subset_ball (min_le_left _ _)), h0,
    fun η hη => by linear_combination -(hW η (ball_subset_ball (min_le_left _ _) hη)), ?_⟩
  have hWd : HasDerivAt W (deriv W 0) 0 :=
    (hWa 0 (mem_ball_self hr)).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun v : ℂ => 1 - v ^ 3) (-3) (W 0) := by rwa [h0]
  have h1 := (hd'.comp 0 hWd).unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv using hW v hv))
  linear_combination (-1 / 3 : ℂ) * h1

/-- The radius of the slice. -/
def sliceRadius : ℝ := exists_slice.choose

/-- The cube root of the slice. -/
def sliceRoot : ℂ → ℂ := exists_slice.choose_spec.choose

theorem sliceRadius_pos : 0 < sliceRadius := exists_slice.choose_spec.choose_spec.1

theorem sliceRadius_lt_one : sliceRadius < 1 := exists_slice.choose_spec.choose_spec.2.1

theorem analyticOnNhd_sliceRoot : AnalyticOnNhd ℂ sliceRoot (ball 0 sliceRadius) :=
  exists_slice.choose_spec.choose_spec.2.2.1

theorem sliceRoot_zero : sliceRoot 0 = 1 := exists_slice.choose_spec.choose_spec.2.2.2.1

theorem sliceRoot_pow_three {η : ℂ} (h : η ∈ ball (0 : ℂ) sliceRadius) :
    sliceRoot η ^ 3 = 1 - η :=
  exists_slice.choose_spec.choose_spec.2.2.2.2.1 η h

theorem deriv_sliceRoot_zero : deriv sliceRoot 0 = -(1 / 3) :=
  exists_slice.choose_spec.choose_spec.2.2.2.2.2

/-- The slice parameter of a disc coordinate. -/
def sliceEta (w : ℂ) : ℂ := (sliceRadius : ℂ) * radialShrink 4 w

theorem norm_radialShrink_four_lt (w : ℂ) : ‖radialShrink 4 w‖ < 1 / 2 := by
  have h := mul_normSq_radialShrink_lt (s := 4) (by norm_num) w
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (radialShrink 4 w)]

theorem norm_sliceEta_lt (w : ℂ) :
    ‖sliceEta w‖ < 1 / 2 ∧ sliceEta w ∈ ball (0 : ℂ) sliceRadius := by
  rw [mem_ball_zero_iff, sliceEta, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg sliceRadius_pos.le]
  have h := norm_radialShrink_four_lt w
  constructor <;> nlinarith [sliceRadius_pos, sliceRadius_lt_one, norm_nonneg (radialShrink 4 w)]

theorem contDiff_sliceEta : ContDiff ℝ ∞ sliceEta :=
  contDiff_const.mul (contDiff_radialShrink (g := fun _ : ℂ => (4 : ℝ)) contDiff_const contDiff_id
    fun _ => by norm_num)

/-- The root at a disc coordinate. -/
def sliceW (w : ℂ) : ℂ := sliceRoot (sliceEta w)

theorem sliceW_pow_three (w : ℂ) : sliceW w ^ 3 = 1 - sliceEta w :=
  sliceRoot_pow_three (norm_sliceEta_lt w).2

theorem sliceW_zero : sliceW 0 = 1 := by simp [sliceW, sliceEta, sliceRoot_zero]

theorem sliceW_ne_zero (w : ℂ) : sliceW w ≠ 0 := fun h => by
  have h1 := sliceW_pow_three w
  rw [h, zero_pow (by norm_num), eq_comm, sub_eq_zero] at h1
  have h2 := (norm_sliceEta_lt w).1
  rw [← h1, norm_one] at h2
  norm_num at h2

theorem contDiff_sliceW : ContDiff ℝ ∞ sliceW := contDiff_iff_contDiffAt.2 fun w =>
  (((analyticOnNhd_sliceRoot _ (norm_sliceEta_lt w).2).contDiffAt).restrict_scalars ℝ).comp w
    contDiff_sliceEta.contDiffAt

/-- The weight of the slice at a disc coordinate. -/
def sliceScale (w : ℂ) : ℝ := scale Complex.I (sliceW w)

theorem sliceScale_pos (w : ℂ) : 0 < sliceScale w := scale_pos (.inl Complex.I_ne_zero)

theorem sliceScale_equation (w : ℂ) :
    sliceScale w ^ 6 + sliceScale w ^ 4 * Complex.normSq (sliceW w) = 1 := by
  simpa [sliceScale] using scale_equation (z := Complex.I) (w := sliceW w) (.inl Complex.I_ne_zero)

theorem contDiff_sliceScale : ContDiff ℝ ∞ sliceScale := contDiff_iff_contDiffAt.2 fun w =>
  (contDiffAt_scale (z := Complex.I) (.inl Complex.I_ne_zero)).comp
    (f := fun v => (Complex.I, sliceW v)) w (contDiffAt_const.prodMk contDiff_sliceW.contDiffAt)

/-- The rotation by `t`. -/
def rotation (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem norm_rotation (t : ℝ) : ‖rotation t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem rotation_ne_zero (t : ℝ) : rotation t ≠ 0 := Complex.exp_ne_zero _

theorem rotation_add_two_pi (t : ℝ) : rotation (t + 2 * π) = rotation t := by
  simp [rotation, add_mul, Complex.exp_add]

theorem contDiff_rotation : ContDiff ℝ ∞ rotation :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- Curves of points are differentiated coordinatewise. -/
theorem hasDerivAt_point {f g : ℝ → ℂ} {a b : ℂ} {x : ℝ} (hf : HasDerivAt f a x)
    (hg : HasDerivAt g b x) : HasDerivAt (fun s => point (f s) (g s)) (point a b) x :=
  let L : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun q => point q.1 q.2
      map_add' := fun q q' => by ext i; fin_cases i <;> rfl
      map_smul' := fun c q => by ext i; fin_cases i <;> simp [point] }
  (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x (hf.prodMk hg)

/-- The rotated slice in four-space. -/
def tubeVal (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  point ((sliceScale q.2 : ℂ) ^ 3 * Complex.I * rotation q.1 ^ 3)
    ((sliceScale q.2 : ℂ) ^ 2 * sliceW q.2 * rotation q.1 ^ 2)

theorem tubeVal_mem (q : ℝ × ℂ) : tubeVal q ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    tubeVal, norm_sq_point]
  simp only [map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
    Complex.normSq_eq_norm_sq (rotation q.1), norm_rotation, one_pow]
  linear_combination sliceScale_equation q.2

theorem contDiff_tubeVal : ContDiff ℝ ∞ tubeVal := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℂ => (sliceScale q.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_sliceScale.comp contDiff_snd)
  exact contDiff_point.comp ((((hs.pow 3).mul contDiff_const).mul
    ((contDiff_rotation.comp contDiff_fst).pow 3)).prodMk
      (((hs.pow 2).mul (contDiff_sliceW.comp contDiff_snd)).mul
        ((contDiff_rotation.comp contDiff_fst).pow 2)))

/-- The slice parameter of a point of four-space. -/
def sliceCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ := 1 + sndC x ^ 3 / fstC x ^ 2

theorem fstC_tubeVal_ne_zero (q : ℝ × ℂ) : fstC (tubeVal q) ≠ 0 := by
  simp [tubeVal, (sliceScale_pos q.2).ne', rotation_ne_zero]

theorem sliceCoord_tubeVal (q : ℝ × ℂ) : sliceCoord (tubeVal q) = sliceEta q.2 := by
  have h1 : (sliceScale q.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sliceScale_pos q.2).ne'
  have h2 := rotation_ne_zero q.1
  simp only [sliceCoord, tubeVal, fstC_point, sndC_point, mul_pow, Complex.I_sq]
  field_simp
  linear_combination -sliceW_pow_three q.2

/-- A left inverse of the rotated slice near a parameter. -/
theorem exists_leftInverse_tubeVal (p : ℝ × ℂ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ,
      DifferentiableAt ℝ Ψ (tubeVal p) ∧ ∀ᶠ q in 𝓝 p, Ψ (tubeVal q) = q := by
  obtain ⟨t₀, w₀⟩ := p
  let θ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    t₀ + (Complex.log (fstC x / (Complex.I * rotation t₀ ^ 3))).im / 3
  refine ⟨fun x => (θ x, radialGrow 4 (sliceCoord x / (sliceRadius : ℂ))), ?_, ?_⟩
  · have hz := fstC_tubeVal_ne_zero (t₀, w₀)
    refine DifferentiableAt.prodMk ?_ ?_
    · have hq : DifferentiableAt ℝ (fun x => fstC x / (Complex.I * rotation t₀ ^ 3))
          (tubeVal (t₀, w₀)) :=
        (contDiff_fstC.div_const (Complex.I * rotation t₀ ^ 3)).differentiable (by simp) _
      have hl : DifferentiableAt ℝ Complex.log
          (fstC (tubeVal (t₀, w₀)) / (Complex.I * rotation t₀ ^ 3)) := by
        refine (Complex.differentiableAt_log ?_).restrictScalars ℝ
        have : fstC (tubeVal (t₀, w₀)) / (Complex.I * rotation t₀ ^ 3) =
            ((sliceScale w₀ ^ 3 : ℝ) : ℂ) := by
          rw [tubeVal, fstC_point]
          push_cast
          field_simp [rotation_ne_zero t₀]
        rw [this]
        exact Complex.ofReal_mem_slitPlane.2 (pow_pos (sliceScale_pos _) _)
      have hlq := DifferentiableAt.comp (g := Complex.log) (tubeVal (t₀, w₀)) hl hq
      have him : DifferentiableAt ℝ
          (fun x => (Complex.log (fstC x / (Complex.I * rotation t₀ ^ 3))).im) (tubeVal (t₀, w₀)) :=
        DifferentiableAt.comp (g := Complex.imCLM) (tubeVal (t₀, w₀))
          Complex.imCLM.differentiableAt hlq
      exact (him.mul_const ((3 : ℝ)⁻¹)).const_add t₀
    · have hinv : ContDiffAt ℝ ∞ (fun x => (fstC x ^ 2)⁻¹) (tubeVal (t₀, w₀)) :=
        (contDiff_fstC.contDiffAt.pow 2).inv (pow_ne_zero 2 hz)
      have hsc : DifferentiableAt ℝ sliceCoord (tubeVal (t₀, w₀)) := by
        have h := (contDiffAt_const (c := (1 : ℂ))).add
          ((contDiff_sndC.contDiffAt.pow 3).mul hinv)
        exact h.differentiableAt (by simp)
      refine (differentiableAt_radialGrow ?_).comp (tubeVal (t₀, w₀))
        (hsc.mul_const ((sliceRadius : ℂ)⁻¹))
      show 4 * Complex.normSq (sliceCoord _ / _) < 1
      rw [sliceCoord_tubeVal, sliceEta,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 sliceRadius_pos.ne')]
      exact mul_normSq_radialShrink_lt (by norm_num) _
  · have hnear : ∀ᶠ q : ℝ × ℂ in 𝓝 (t₀, w₀), |3 * (q.1 - t₀)| < π := by
      have hc : ContinuousAt (fun q : ℝ × ℂ => |3 * (q.1 - t₀)|) (t₀, w₀) := by fun_prop
      refine hc.tendsto.eventually (gt_mem_nhds ?_)
      simpa using Real.pi_pos
    filter_upwards [hnear] with q hq
    refine Prod.ext ?_ ?_
    · show t₀ + _ / 3 = q.1
      have h : fstC (tubeVal q) / (Complex.I * rotation t₀ ^ 3) =
          ((sliceScale q.2 ^ 3 : ℝ) : ℂ) * Complex.exp ((3 * (q.1 - t₀) : ℝ) * Complex.I) := by
        have h2 : rotation q.1 ^ 3 =
            Complex.exp ((3 * (q.1 - t₀) : ℝ) * Complex.I) * rotation t₀ ^ 3 := by
          rw [rotation, rotation, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [tubeVal, fstC_point, h2]
        push_cast
        field_simp [rotation_ne_zero t₀]
      rw [h, Complex.log_im, Complex.arg_real_mul _ (pow_pos (sliceScale_pos _) _),
        Complex.arg_exp_mul_I, toIocMod_eq_self _ |>.2 ⟨by linarith [(abs_lt.1 hq).1],
          by linarith [(abs_lt.1 hq).2]⟩]
      ring
    · show radialGrow 4 _ = q.2
      rw [sliceCoord_tubeVal, sliceEta,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 sliceRadius_pos.ne'),
        radialGrow_radialShrink (by norm_num)]

theorem injective_fderiv_tubeVal (p : ℝ × ℂ) : Function.Injective (fderiv ℝ tubeVal p) := by
  obtain ⟨Ψ, hΨ, hev⟩ := exists_leftInverse_tubeVal p
  have h := (hΨ.hasFDerivAt.comp p
    ((contDiff_tubeVal.differentiable (by simp)) p).hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq hev)
  intro v v' hv
  have h1 := DFunLike.congr_fun h v
  have h2 := DFunLike.congr_fun h v'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hv]

/-- The rotated slice in the sphere. -/
def tubeMap (q : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨tubeVal q, tubeVal_mem q⟩

theorem coe_tubeMap (q : ℝ × ℂ) : (tubeMap q : EuclideanSpace ℝ (Fin 4)) = tubeVal q := rfl

theorem contMDiff_tubeMap_self : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ tubeMap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_tubeVal.contMDiff.codRestrict_sphere tubeVal_mem

theorem contMDiff_tubeMap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tubeMap := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_tubeMap_self

theorem mfderiv_tubeMap_self_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) tubeMap p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp p ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
    (x := tubeMap p)) (contMDiff_tubeMap_self.mdifferentiableAt (by simp))
  rw [show (Subtype.val ∘ tubeMap) = tubeVal from rfl, mfderiv_eq_fderiv] at h
  intro v v' hv
  refine injective_fderiv_tubeVal p ?_
  have h1 := DFunLike.congr_fun h v
  have h2 := DFunLike.congr_fun h v'
  exact h1.trans ((congrArg _ hv).trans h2.symm)

theorem mfderiv_tubeMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) tubeMap p) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_tubeMap_self_injective p

theorem tubeMap_periodic (t : ℝ) (w : ℂ) : tubeMap (t + 2 * π, w) = tubeMap (t, w) :=
  Subtype.ext (by simp [tubeMap, tubeVal, rotation_add_two_pi])

theorem tubeMap_injective {s t : ℝ} {w w' : ℂ} (h : tubeMap (s, w) = tubeMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hv : tubeVal (s, w) = tubeVal (t, w') := congrArg Subtype.val h
  have hη : sliceEta w = sliceEta w' := by
    have := congrArg sliceCoord hv
    rwa [sliceCoord_tubeVal, sliceCoord_tubeVal] at this
  have hw : w = w' := radialShrink_injective (s := 4) (by norm_num)
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 sliceRadius_pos.ne') hη)
  subst hw
  refine ⟨rfl, ?_⟩
  have h1 := congrArg fstC hv
  have h2 := congrArg sndC hv
  have hs : (sliceScale w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sliceScale_pos w).ne'
  simp only [tubeVal, fstC_point, sndC_point] at h1 h2
  have h3 : rotation s ^ 3 = rotation t ^ 3 :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) Complex.I_ne_zero) h1
  have h4 : rotation s ^ 2 = rotation t ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hs) (sliceW_ne_zero w)) h2
  have h5 : rotation s = rotation t := by
    refine mul_right_cancel₀ (pow_ne_zero 2 (rotation_ne_zero t)) ?_
    nth_rw 1 [← h4]
    rw [← pow_succ', h3, pow_succ']
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  refine ⟨k, Complex.ofReal_injective ?_⟩
  push_cast
  exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)

/-- The trefoil, parametrised as the orbit of a point. -/
def knot : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  { toFun := fun _ t => tubeMap (t, 0)
    contMDiff' := fun _ => Tube.contMDiff_comp_curve contMDiff_tubeMap contDiff_id contDiff_const
    periodic' := fun _ t => tubeMap_periodic t 0
    mfderiv_ne_zero' := fun _ t => Tube.mfderiv_comp_ne_zero contMDiff_tubeMap (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_tubeMap_injective _)
    injective' := fun _ _ _ _ h => ⟨Subsingleton.elim _ _, (tubeMap_injective h).2⟩ }

/-- The tube about the trefoil. -/
def tube : Tube knot where
  toFun _ := tubeMap
  contMDiff' _ := contMDiff_tubeMap
  periodic' _ := tubeMap_periodic
  mfderiv_injective' _ := mfderiv_tubeMap_injective
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, tubeMap_injective h⟩
  core' _ _ := rfl

/-- The tube preserves orientation. -/
theorem preservesOrientation_tube :
    tube.PreservesOrientation (Manifold.sphereOrientation 3) := by
  rw [Tube.preservesOrientation_sphere_iff_forall_exists]
  intro i
  refine ⟨(0, 0), ?_⟩
  have hd : DifferentiableAt ℝ tubeVal (0, 0) := contDiff_tubeVal.differentiable (by simp) _
  have hcurve : ∀ (v : ℝ × ℂ) (d : EuclideanSpace ℝ (Fin 4)),
      HasDerivAt (fun s : ℝ => tubeVal (s • v)) d 0 → fderiv ℝ tubeVal (0, 0) v = d := by
    intro v d h
    have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h
  set κ := sliceScale 0 with hκdef
  have hκ : 0 < κ := sliceScale_pos 0
  have hκeq : κ ^ 6 + κ ^ 4 = 1 := by simpa [κ, sliceW_zero] using sliceScale_equation 0
  have ht : fderiv ℝ tubeVal (0, 0) (1, 0) =
      point (-(3 * κ ^ 3 : ℝ)) ((2 * κ ^ 2 : ℝ) * Complex.I) := by
    refine hcurve _ _ ?_
    have hr : ∀ n : ℕ, HasDerivAt (fun s : ℝ => rotation s ^ n) ((n : ℂ) * Complex.I) 0 :=
      fun n => by
        have h1 : HasDerivAt (fun s : ℝ => rotation s) Complex.I 0 := by
          simpa [rotation] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
        simpa [rotation] using h1.fun_pow n
    have h3 : HasDerivAt (fun s : ℝ => point ((κ : ℂ) ^ 3 * Complex.I * rotation s ^ 3)
        ((κ : ℂ) ^ 2 * rotation s ^ 2)) (point ((κ : ℂ) ^ 3 * Complex.I * (3 * Complex.I))
        ((κ : ℂ) ^ 2 * (2 * Complex.I))) 0 :=
      hasDerivAt_point (((hr 3).congr_deriv (by simp)).const_mul _)
        (((hr 2).congr_deriv (by simp)).const_mul _)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [tubeVal, κ, sliceW_zero]
    · congr 1
      · push_cast
        linear_combination (3 * (κ : ℂ) ^ 3) * Complex.I_sq
      · push_cast
        ring
  set c := sliceRadius / 3 with hcdef
  have hdisc : ∀ v : ℂ, ∃ a : ℝ, fderiv ℝ tubeVal (0, 0) (0, v) =
      point ((3 * κ ^ 3 * a : ℝ) * Complex.I) ((2 * κ ^ 2 * a : ℝ) - (c * κ ^ 2 : ℝ) * v) ∧
        3 * κ ^ 6 * a + 2 * κ ^ 4 * a = c * κ ^ 4 * v.re := by
    intro v
    have hη : HasDerivAt (fun s : ℝ => sliceEta ((s : ℂ) * v)) ((sliceRadius : ℂ) * v) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (√(1 + 4 * (s ^ 2 * Complex.normSq v)))⁻¹) 0 0 := by
        simpa using ((((((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const
          (Complex.normSq v)).const_mul 4).const_add 1).sqrt (by simp)).fun_inv (by simp)
      have h2 := ((h1.ofReal_comp).mul ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v)).const_mul
        (sliceRadius : ℂ)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [sliceEta, radialShrink, Complex.real_smul, map_mul, sq]
      · simp
    have hW : HasDerivAt (fun s : ℝ => sliceW ((s : ℂ) * v)) (-(c : ℂ) * v) 0 := by
      have h0 : HasDerivAt sliceRoot (-(1 / 3)) (sliceEta ((0 : ℝ) * v)) := by
        rw [Complex.ofReal_zero, zero_mul,
          show sliceEta 0 = 0 by simp [sliceEta], ← deriv_sliceRoot_zero]
        exact (analyticOnNhd_sliceRoot 0
          (mem_ball_self sliceRadius_pos)).differentiableAt.hasDerivAt
      exact (h0.comp (0 : ℝ) hη).congr_deriv (by simp [c]; ring)
    have hS : HasDerivAt (fun s : ℝ => sliceScale ((s : ℂ) * v))
        (fderiv ℝ sliceScale 0 v) 0 :=
      (contDiff_sliceScale.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v) (by simp)
    set a' := fderiv ℝ sliceScale 0 v
    refine ⟨a' / κ, hcurve _ _ ?_, ?_⟩
    · have hS' : HasDerivAt (fun s : ℝ => (sliceScale ((s : ℂ) * v) : ℂ)) (a' : ℂ) 0 :=
        hS.ofReal_comp
      have h3 : HasDerivAt (fun s : ℝ => point ((sliceScale ((s : ℂ) * v) : ℂ) ^ 3 * Complex.I)
          ((sliceScale ((s : ℂ) * v) : ℂ) ^ 2 * sliceW ((s : ℂ) * v)))
          (point ((3 * (κ : ℂ) ^ 2 * a') * Complex.I)
            ((2 * (κ : ℂ) * a') + (κ : ℂ) ^ 2 * (-(c : ℂ) * v))) 0 :=
        hasDerivAt_point (((hS'.fun_pow 3).congr_deriv (by simp [κ])).mul_const _)
          (((hS'.fun_pow 2).fun_mul hW).congr_deriv (by simp [κ, sliceW_zero]))
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [tubeVal, rotation, Complex.real_smul]
      · have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
        congr 1 <;> · push_cast; field_simp; try ring
    · have h1 := (hS.fun_pow 6).fun_add ((hS.fun_pow 4).fun_mul (hW.norm_sq))
      have h4 := h1.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by
          simp only [← Complex.normSq_eq_norm_sq]; exact sliceScale_equation _))
      simp [sliceW_zero, Complex.inner] at h4
      rw [show 3 * κ ^ 6 * (a' / κ) + 2 * κ ^ 4 * (a' / κ) = 3 * κ ^ 5 * a' + 2 * κ ^ 3 * a' by
        field_simp]
      linarith
  obtain ⟨a, ha, hae⟩ := hdisc 1
  obtain ⟨b, hb, -⟩ := hdisc Complex.I
  have hc0 : 0 < c := div_pos sliceRadius_pos three_pos
  have hca : 0 < c + a := by
    have : 0 < c := hc0
    have h1 : 0 ≤ a := by
      simp only [Complex.one_re, mul_one] at hae
      nlinarith [pow_pos hκ 6, pow_pos hκ 4, mul_pos this (pow_pos hκ 4)]
    positivity
  show 0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) => (![tubeVal (0, 0),
    fderiv ℝ tubeVal (0, 0) (1, 0), fderiv ℝ tubeVal (0, 0) (0, 1),
    fderiv ℝ tubeVal (0, 0) (0, Complex.I)] a) b).det
  rw [ht, ha, hb]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, point, tubeVal, rotation,
    sliceW_zero, ← hκdef, pow_succ]
  nlinarith [mul_pos (mul_pos (pow_pos hκ 10) hc0) hca]

/-- The polynomial of the trefoil, negated. -/
def cusped (x : EuclideanSpace ℝ (Fin 4)) : ℂ := -(fstC x ^ 2 + sndC x ^ 3)

/-- A positive function which is `|z|²` where this is at least a quarter. -/
def denominator (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Complex.normSq (fstC x) + Real.smoothTransition (1 - 4 * Complex.normSq (fstC x))

/-- The squared modulus of the normalised polynomial, cut off below a quarter. -/
def cutoff (x : ℝ) : ℝ := x * Real.smoothTransition (5 - 32 * x)

theorem denominator_pos (x : EuclideanSpace ℝ (Fin 4)) : 0 < denominator x := by
  rcases (Complex.normSq_nonneg (fstC x)).eq_or_lt with h | h
  · rw [denominator, ← h, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  · exact add_pos_of_pos_of_nonneg h (Real.smoothTransition.nonneg _)

theorem four_mul_cutoff_lt {x : ℝ} (hx : 0 ≤ x) : 4 * cutoff x < 1 := by
  rcases le_or_gt (5 / 32 : ℝ) x with h | h
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have := mul_le_of_le_one_right hx (Real.smoothTransition.le_one (5 - 32 * x))
    rw [cutoff]
    linarith

/-- The positive factor of the function. -/
def weight (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (√(1 - 4 * cutoff (Complex.normSq (cusped x) / (denominator x * sliceRadius) ^ 2)) *
    (denominator x * sliceRadius))⁻¹

theorem weight_pos (x : EuclideanSpace ℝ (Fin 4)) : 0 < weight x := by
  refine inv_pos.2 (mul_pos (Real.sqrt_pos.2 ?_) (mul_pos (denominator_pos x) sliceRadius_pos))
  have := four_mul_cutoff_lt (x := Complex.normSq (cusped x) / (denominator x * sliceRadius) ^ 2)
    (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
  linarith

theorem contDiff_cusped : ContDiff ℝ ∞ cusped :=
  ((contDiff_fstC.pow 2).add (contDiff_sndC.pow 3)).neg

theorem contDiff_weight : ContDiff ℝ ∞ weight := by
  have hden : ContDiff ℝ ∞ denominator :=
    (contDiff_normSq.comp contDiff_fstC).add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_normSq.comp contDiff_fstC))))
  have hd : ∀ x, denominator x * sliceRadius ≠ 0 := fun x =>
    (mul_pos (denominator_pos x) sliceRadius_pos).ne'
  have hx : ContDiff ℝ ∞
      fun x => Complex.normSq (cusped x) / (denominator x * sliceRadius) ^ 2 :=
    (contDiff_normSq.comp contDiff_cusped).div ((hden.mul contDiff_const).pow 2)
      fun x => pow_ne_zero _ (hd x)
  have hp : ∀ x,
      (1 - 4 * cutoff (Complex.normSq (cusped x) / (denominator x * sliceRadius) ^ 2)) ≠ 0 := by
    intro x
    have := four_mul_cutoff_lt (x := Complex.normSq (cusped x) / (denominator x * sliceRadius) ^ 2)
      (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
    linarith
  refine ContDiff.inv (((contDiff_const.sub (contDiff_const.mul (hx.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hx)))))).sqrt
      hp).mul (hden.mul contDiff_const)) fun x => ?_
  exact (inv_pos.1 (weight_pos x)).ne'

/-- The function cutting out the trefoil. -/
def definingFunction (x : EuclideanSpace ℝ (Fin 4)) : ℂ := (weight x : ℂ) * cusped x

theorem contDiff_definingFunction : ContDiff ℝ ∞ definingFunction :=
  (Complex.ofRealCLM.contDiff.comp contDiff_weight).mul contDiff_cusped

theorem definingFunction_eq_zero_iff {x : EuclideanSpace ℝ (Fin 4)} :
    definingFunction x = 0 ↔ fstC x ^ 2 + sndC x ^ 3 = 0 := by
  rw [definingFunction, cusped, mul_eq_zero, Complex.ofReal_eq_zero, neg_eq_zero]
  exact or_iff_right (weight_pos x).ne'

theorem cusped_tubeVal (q : ℝ × ℂ) : cusped (tubeVal q) =
    ((sliceScale q.2 ^ 6 : ℝ) : ℂ) * sliceEta q.2 * rotation q.1 ^ 6 := by
  simp only [cusped, tubeVal, fstC_point, sndC_point, mul_pow, Complex.I_sq]
  push_cast
  linear_combination (-(sliceScale q.2 : ℂ) ^ 6 * rotation q.1 ^ 6) * sliceW_pow_three q.2

theorem normSq_fstC_tubeVal (q : ℝ × ℂ) :
    Complex.normSq (fstC (tubeVal q)) = sliceScale q.2 ^ 6 := by
  simp [tubeVal, Complex.normSq_eq_norm_sq (rotation q.1), norm_rotation]
  ring

theorem quarter_le_scale (w : ℂ) : 1 / 4 ≤ sliceScale w ^ 6 := by
  by_contra! h
  have he := sliceScale_equation w
  set A := sliceScale w ^ 4 * Complex.normSq (sliceW w) with hA
  have h1 : Complex.normSq (sliceW w) ^ 3 ≤ 9 / 4 := by
    rw [← map_pow, sliceW_pow_three, Complex.normSq_eq_norm_sq]
    have := norm_sub_le (1 : ℂ) (sliceEta w)
    rw [norm_one] at this
    nlinarith [(norm_sliceEta_lt w).1, norm_nonneg (1 - sliceEta w)]
  have h2 : A ^ 3 = (sliceScale w ^ 6) ^ 2 * Complex.normSq (sliceW w) ^ 3 := by rw [hA]; ring
  have h3 : A ^ 3 ≤ 1 / 16 * (9 / 4) := by
    rw [h2]
    have : (sliceScale w ^ 6) ^ 2 ≤ 1 / 16 := by nlinarith [pow_pos (sliceScale_pos w) 6]
    exact mul_le_mul this h1 (pow_nonneg (Complex.normSq_nonneg _) _) (by norm_num)
  have h4 : 3 / 4 < A := by linarith
  nlinarith [pow_lt_pow_left₀ h4 (by norm_num) (n := 3) (by norm_num)]

/-- The exact form in the tube, up to a positive factor which is one near the core. -/
theorem exists_definingFunction_tube (t : ℝ) (w : ℂ) :
    ∃ c : ℝ, 0 < c ∧ (‖w‖ < 1 / 2 → c = 1) ∧
      definingFunction (tubeMap (t, w) : EuclideanSpace ℝ (Fin 4)) =
        (c : ℂ) * (w * Complex.exp ((6 : ℤ) * t * Complex.I)) := by
  have hden : denominator (tubeVal (t, w)) = sliceScale w ^ 6 := by
    rw [denominator, normSq_fstC_tubeVal, Real.smoothTransition.zero_of_nonpos
      (by linarith [quarter_le_scale w]), add_zero]
  have hs := pow_pos (sliceScale_pos w) 6
  have hq : Complex.normSq (cusped (tubeVal (t, w))) /
      (denominator (tubeVal (t, w)) * sliceRadius) ^ 2 = Complex.normSq (radialShrink 4 w) := by
    rw [hden, cusped_tubeVal]
    simp only [sliceEta, map_mul, map_pow, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq (rotation t), norm_rotation, one_pow, mul_one]
    field_simp [sliceRadius_pos.ne', (sliceScale_pos w).ne']
  set s := Complex.normSq (radialShrink 4 w) with hsdef
  have hb := four_mul_cutoff_lt (Complex.normSq_nonneg (radialShrink 4 w))
  rw [← hsdef] at hb
  refine ⟨(√(1 - 4 * cutoff s))⁻¹ * (√(1 + 4 * Complex.normSq w))⁻¹,
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith)))
      (inv_pos.2 (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg w]))), fun hw => ?_, ?_⟩
  · have hn : Complex.normSq w < 1 / 4 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have hn0 := Complex.normSq_nonneg w
    have hse : s = Complex.normSq w / (1 + 4 * Complex.normSq w) :=
      normSq_radialShrink (by norm_num) w
    have hs8 : s ≤ 1 / 8 := by
      rw [hse, div_le_iff₀ (by linarith)]
      linarith
    rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith), mul_one, hse,
      show 1 - 4 * (Complex.normSq w / (1 + 4 * Complex.normSq w)) =
        (1 + 4 * Complex.normSq w)⁻¹ by field_simp; ring, Real.sqrt_inv, inv_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne']
  · rw [coe_tubeMap, definingFunction, weight, hq, hden, cusped_tubeVal]
    simp only [sliceEta, radialShrink, Complex.real_smul]
    rw [rotation, ← Complex.exp_nat_mul]
    have hr : (sliceRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sliceRadius_pos.ne'
    have hS : (sliceScale w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sliceScale_pos w).ne'
    push_cast
    field_simp

/-- **The trefoil is the zero set.** -/
theorem mem_carrier_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ knot.carrier ↔ fstC (x : EuclideanSpace ℝ (Fin 4)) ^ 2 + sndC x.1 ^ 3 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    rw [← definingFunction_eq_zero_iff]
    obtain ⟨c, -, -, hc⟩ := exists_definingFunction_tube t 0
    exact hc.trans (by simp)
  · intro h
    set z := fstC (x : EuclideanSpace ℝ (Fin 4))
    set v := sndC (x : EuclideanSpace ℝ (Fin 4))
    have hx : Complex.normSq z + Complex.normSq v = 1 := by
      rw [← norm_sq_point, point_fstC_sndC, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    have hnorm : Complex.normSq z ^ 2 = (Complex.normSq v) ^ 3 := by
      rw [← map_pow, ← map_pow, eq_neg_of_add_eq_zero_left h, Complex.normSq_neg]
    have hv : v ≠ 0 := fun hv => by simp [hv] at hnorm hx; simp [hnorm] at hx
    have hz : z ≠ 0 := fun hz => by
      rw [hz, map_zero, zero_pow two_ne_zero] at hnorm
      exact hv (Complex.normSq_eq_zero.1 (eq_zero_of_pow_eq_zero hnorm.symm))
    -- the unit `e` with `e² = v / |v|` and `e³ = z / (i |z|)`
    set e₂ := v / (‖v‖ : ℂ)
    set e₃ := z / (Complex.I * (‖z‖ : ℂ))
    have hnv : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
    have hnz : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
    have hzn : ‖z‖ ^ 2 = ‖v‖ ^ 3 := by
      rw [← norm_pow, ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg]
    have he : e₂ ^ 3 = e₃ ^ 2 := by
      simp only [e₂, e₃, div_pow, mul_pow, Complex.I_sq]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hzn]
      push_cast
      field_simp
      linear_combination h
    have he₂ : ‖e₂‖ = 1 := by simp [e₂, hv]
    have he₂0 : e₂ ≠ 0 := fun h' => by simp [h'] at he₂
    set s := e₃ / e₂ with hs
    have hs2 : s ^ 2 = e₂ := by rw [hs, div_pow, ← he]; field_simp
    have hs3 : s ^ 3 = e₃ := by rw [pow_succ, hs2, hs]; field_simp
    have hsn : ‖s‖ = 1 := by
      have := congrArg norm hs2
      rw [norm_pow, he₂] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    refine mem_iUnion.2 ⟨0, Complex.arg s, Subtype.ext ?_⟩
    show tubeVal (Complex.arg s, 0) = (x : EuclideanSpace ℝ (Fin 4))
    have hrot : rotation (Complex.arg s) = s := by
      have := Complex.norm_mul_exp_arg_mul_I s
      rwa [hsn, Complex.ofReal_one, one_mul] at this
    have hsc : sliceScale 0 = √‖v‖ := by
      refine scale_eq (Real.sqrt_pos.2 (norm_pos_iff.2 hv)) ?_
      have h2 := Real.sq_sqrt (norm_nonneg v)
      rw [sliceW_zero, Complex.normSq_I, map_one, mul_one, mul_one]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hzn] at hx
      rw [show √‖v‖ ^ 6 = (√‖v‖ ^ 2) ^ 3 by ring, show √‖v‖ ^ 4 = (√‖v‖ ^ 2) ^ 2 by ring, h2]
      exact hx
    have hμ2 : (√‖v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    have hμ3 : (√‖v‖ : ℂ) ^ 3 = (‖z‖ : ℂ) := by
      rw [← Complex.ofReal_pow]
      refine congrArg _ ((pow_left_inj₀ (by positivity) (norm_nonneg z) two_ne_zero).1 ?_)
      rw [hzn, ← pow_mul, show √‖v‖ ^ (3 * 2) = (√‖v‖ ^ 2) ^ 3 by ring,
        Real.sq_sqrt (norm_nonneg _)]
    rw [tubeVal, hrot, hsc, sliceW_zero, hμ2, hμ3, hs2, hs3, mul_one]
    conv_rhs => rw [← point_fstC_sndC (x : EuclideanSpace ℝ (Fin 4))]
    congr 1
    · simp only [e₃]; field_simp; rfl
    · simp only [e₂]; field_simp; rfl

theorem definingFunction_ne_zero (x : knot.complement) :
    definingFunction (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 ≠ 0 := fun h => by
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((mem_carrier_iff _).2 (definingFunction_eq_zero_iff.1 h))
  exact (knot.mem_complement _).1 x.2 i t ht

/-- The phase of the function. -/
def cutPhase : C(↥knot.complement, Circle) :=
  ⟨fun x => ⟨definingFunction (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 /
      ‖definingFunction (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1‖,
    mem_sphere_zero_iff_norm.2 (by simp [definingFunction_ne_zero x])⟩,
  ((contDiff_definingFunction.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).div
    (Complex.continuous_ofReal.comp (contDiff_definingFunction.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).norm)
    fun x => by simpa using definingFunction_ne_zero x).subtype_mk _⟩

theorem cutPhase_torusLoop (s : unitInterval) :
    Circle.exp (2 * π * (s : ℝ)) = cutPhase (tube.torusLoop 0 1 0 s) := by
  refine Circle.ext ?_
  rw [Circle.coe_exp]
  show _ = definingFunction (tubeMap _ : EuclideanSpace ℝ (Fin 4)) /
    ‖definingFunction (tubeMap _ : EuclideanSpace ℝ (Fin 4))‖
  obtain ⟨c, hc, -, hcv⟩ := exists_definingFunction_tube
    ((0 : ℤ) * (2 * π * (s : ℝ))) (Complex.exp (((1 : ℤ) : ℂ) * (2 * π * (s : ℝ)) * Complex.I))
  push_cast at hcv ⊢
  rw [hcv]
  simp [Complex.norm_exp, abs_of_pos hc, hc.ne']

/-- The trefoil cut out by the function. -/
def cutOut : CutOut knot where
  g := definingFunction
  T := tube
  k := 6
  u := cutPhase
  contDiff := contDiff_definingFunction
  zero_iff x := definingFunction_eq_zero_iff.trans (mem_carrier_iff x).symm
  preserves := preservesOrientation_tube
  near_core t w hw := by
    obtain ⟨c, -, hc, hcv⟩ := exists_definingFunction_tube t w
    rw [hc hw, Complex.ofReal_one, one_mul] at hcv
    exact hcv
  phase _ := rfl
  winding := knot.map_meridian_eq_of_tube cutPhase tube preservesOrientation_tube
    ((Circle.fundamentalGroupEquiv_apply_eq_iff ((tube.torusLoop 0 1 0).map cutPhase.continuous)
      ⟨fun s => 2 * π * (s : ℝ), by fun_prop⟩ cutPhase_torusLoop 1).2 (by simp))

end Knot.CassonGordon.Hex

end
