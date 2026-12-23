/-
Annuli about the longitude of a handle and about the curve of a junction.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionCurve
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.PlanarBands
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Annuli about the axis curves

In the planar model of the pants the arc between the legs and the imaginary axis thicken to bands
which leave each end along a line of its collar.  Their doubles are annuli of a handle and of a
junction about the longitude and about the curve of the junction.

## Main definitions

* `BordismPresentation.Generation.axisPicture`: a band about a segment of an axis.

## Main results

* `BordismPresentation.Generation.exists_annulus_handleLongitude`: the annulus of the longitude.
* `BordismPresentation.Generation.exists_annulus_junctionCurve`: that of the junction.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

/-- The picture of a band about the segment `u` of the line through `0` in the direction `d`:
at angle `θ` the point over `x` is moved to `d (u x - (1 - cos θ) k x + i r x sin θ)`. -/
def axisPicture (d : ℂ) (u k r : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  d * (((u p.1 - (1 - Real.cos p.2) * k p.1 : ℝ) : ℂ) +
    ((Real.sin p.2 * r p.1 : ℝ) : ℂ) * Complex.I)

/-- The picture is smooth. -/
theorem contDiff_axisPicture {d : ℂ} {u k r : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hk : ContDiff ℝ ∞ k)
    (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (axisPicture d u k r) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp ((hu.comp contDiff_fst).sub
    ((contDiff_const.sub (Real.contDiff_cos.comp contDiff_snd)).mul (hk.comp contDiff_fst)))).add
    ((Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.comp contDiff_snd).mul
      (hr.comp contDiff_fst))).mul contDiff_const))

/-- On the segment the picture is a chart. -/
theorem bijective_fderiv_axisPicture {d : ℂ} (hd : d ≠ 0) {u k r : ℝ → ℝ} {x u' : ℝ}
    (hu : HasDerivAt u u' x) (hu' : u' ≠ 0) (hk : DifferentiableAt ℝ k x)
    (hr : DifferentiableAt ℝ r x) (hr0 : r x ≠ 0) :
    Bijective (fderiv ℝ (axisPicture d u k r) (x, 0)) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => u p.1) ((u' : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (x, 0) := hu.comp_hasFDerivAt (x, (0 : ℝ)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 - Real.cos p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (x, 0) := by
    have h := ((Real.hasDerivAt_cos ((x, (0 : ℝ)).2)).comp_hasFDerivAt (x, (0 : ℝ))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_sub (1 : ℝ)
    simpa using h
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, 0) := by
    have h := (Real.hasDerivAt_sin ((x, (0 : ℝ)).2)).comp_hasFDerivAt (x, (0 : ℝ))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    simpa [Function.comp_def] using h
  have hA : HasFDerivAt (fun p : ℝ × ℝ => u p.1 - (1 - Real.cos p.2) * k p.1)
      ((u' : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, 0) := by
    simpa using h1.fun_sub
      (h2.fun_mul (hk.hasDerivAt.comp_hasFDerivAt (x, (0 : ℝ)) hasFDerivAt_fst))
  have hB : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.2 * r p.1)
      ((r x : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0) := by
    simpa using h3.fun_mul (hr.hasDerivAt.comp_hasFDerivAt (x, (0 : ℝ)) hasFDerivAt_fst)
  have hP : HasFDerivAt (axisPicture d u k r)
      (d • (Complex.ofRealCLM.comp ((u' : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        Complex.I • Complex.ofRealCLM.comp ((r x : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (x, 0) :=
    ((Complex.ofRealCLM.hasFDerivAt.comp (x, (0 : ℝ)) hA).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (x, (0 : ℝ)) hB).mul_const Complex.I)).const_mul d
  rw [hP.fderiv]
  refine ⟨?_, ?_⟩
  · intro p q h
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Complex.ofRealCLM_apply] at h
    have h' := mul_left_cancel₀ hd h
    refine Prod.ext ?_ ?_
    · simpa [hu'] using congrArg Complex.re h'
    · simpa [hr0] using congrArg Complex.im h'
  · intro z
    refine ⟨((z / d).re / u', (z / d).im / r x), ?_⟩
    simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Complex.ofRealCLM_apply]
    rw [mul_div_cancel₀ _ hu', mul_div_cancel₀ _ hr0, mul_comm Complex.I, Complex.re_add_im,
      mul_div_cancel₀ _ hd]

/-- The height of a line of a band: `tan` at a small multiple of the length. -/
theorem isLocalDiffeomorphAt_tan_mul {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x => Real.tan (a * x)) 0 := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos (a * x) ≠ 0 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).eventually_ne
      (by simp)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' _) (hev.mono fun x hx => ?_) ?_
  · exact ((Real.contDiffAt_tan.2 hx).comp x (contDiffAt_const.mul contDiffAt_id)).contMDiffAt
  · have h : HasDerivAt (fun x => Real.tan (a * x)) a 0 := by
      have := (Real.hasDerivAt_tan (x := a * 0) (by simp)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul a)
      have e : 1 / Real.cos (a * 0) ^ 2 * (a * 1) = a := by simp
      rw [e] at this
      exact this
    rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ a
    have hb : Bijective L := ⟨fun p q e => mul_right_cancel₀ ha (by simpa [L] using e),
      fun z => ⟨z / a, by simp [L, ha]⟩⟩
    exact hb

/-- The inside of the planar model of the pants. -/
def pantsInside : Set ℂ :=
  {z | ‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖}

theorem isOpen_pantsInside : IsOpen pantsInside :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_id.add continuous_const).norm).inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

theorem pantsInside_subset_range (hW : IsStandardPants W ι) : pantsInside ⊆ range ι := by
  rw [hW.2.1]
  exact fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

/-- A circle about the centre of a leg of radius between `1 / 12` and `1 / 8` lies inside. -/
theorem add_mul_mem_pantsInside {a r : ℝ} (ha : a = 1 / 4 ∨ a = -1 / 4) (hr : 1 / 12 < r)
    (hr' : r < 1 / 8) (w : Circle) : (a : ℂ) + (r : ℂ) * (w : ℂ) ∈ pantsInside := by
  have hn : ‖(r : ℂ) * (w : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have far : ∀ b : ℝ, 1 / 2 ≤ |b| → 1 / 12 < ‖(b : ℂ) + (r : ℂ) * (w : ℂ)‖ := fun b hb => by
    have := norm_le_add_norm_add (b : ℂ) ((r : ℂ) * (w : ℂ))
    rw [hn, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  refine ⟨(norm_add_le _ _).trans_lt ?_, ?_, ?_⟩
  · rw [hn, Complex.norm_real, Real.norm_eq_abs]
    rcases ha with rfl | rfl <;> norm_num <;> linarith
  · rcases ha with rfl | rfl
    · have := far (1 / 2) (by norm_num)
      convert this using 2
      push_cast
      ring
    · rw [show ((-1 / 4 : ℝ) : ℂ) + (r : ℂ) * (w : ℂ) + 1 / 4 = (r : ℂ) * (w : ℂ) by
        push_cast; ring, hn]
      exact hr
  · rcases ha with rfl | rfl
    · rw [show ((1 / 4 : ℝ) : ℂ) + (r : ℂ) * (w : ℂ) - 1 / 4 = (r : ℂ) * (w : ℂ) by
        push_cast; ring, hn]
      exact hr
    · have := far (-1 / 2) (by norm_num)
      convert this using 2
      push_cast
      ring

/-- A circle about `0` of radius between `1 / 2` and `1` lies inside. -/
theorem mul_mem_pantsInside {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1) (w : Circle) :
    (r : ℂ) * (w : ℂ) ∈ pantsInside := by
  have hn : ‖(r : ℂ) * (w : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  refine ⟨hn.trans_lt hr', ?_, ?_⟩
  · have := norm_le_add_norm_add ((r : ℂ) * (w : ℂ)) (1 / 4)
    linarith
  · have := norm_sub_norm_le ((r : ℂ) * (w : ℂ)) (1 / 4)
    linarith

/-- `arctan` undoes the height of a line. -/
theorem arctan_halfLineMk_tan {a x : ℝ} (h0 : 0 ≤ a * x) (h1 : a * x < Real.pi / 2) :
    Real.arctan ((halfLineMk (Real.tan (a * x))).1 0) = a * x := by
  rw [show (halfLineMk (Real.tan (a * x))).1 0 = Real.tan (a * x) from
    Manifold.halfLineCoord_mk_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le),
    Real.arctan_tan (by linarith [Real.pi_pos]) h1]

/-- The circle is covered by the exponential of a nonzero linear change of the parameter. -/
theorem isLocalDiffeomorph_exp_affine (b : ℝ) {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun w : ℝ => Circle.exp (b + a * w) := fun w => by
  have h := (isLocalDiffeomorph_add_const (b / a) w).comp (K := 𝓡 1) (P := Circle)
    (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) ha _)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [comp_apply]
  rw [mul_add, mul_div_cancel₀ _ ha, add_comm]

/-- The points of the model near `1` on the axis. -/
theorem smul_cexp (r t : ℝ) : (r : ℂ) * (Circle.exp t : ℂ) =
    ((r * Real.cos t : ℝ) : ℂ) + ((r * Real.sin t : ℝ) : ℂ) * Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- **The band about the arc between the legs.** -/
theorem exists_band_legArc (hW : IsStandardPants W ι) :
    ∃ (T : ℝ → ℝ) (z₀ z₁ : ℝ → (circle.sum circle).carrier) (ρ : ℝ) (F : ℝ × ℝ → W.carrier),
      IsSeamBand (S := W) W.inCollar T z₀ z₁ ρ F ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ x, T (-x) = -T x) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T 0 ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₀ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₁ ∧
      (∀ x ∈ Ioc (0 : ℝ) ρ, 0 < T x) ∧
      (fun x => F (x, 0)) '' Icc (0 : ℝ) 1 = legArc ι := by
  let u : ℝ → ℝ := fun x => (x - 1 / 2) / 3
  let σ : ℝ → ℝ := fun x => 1 - 2 * Real.smoothTransition (3 * x - 1)
  let k : ℝ → ℝ := fun x => u x + σ x / 4
  let r : ℝ → ℝ := fun x => 1 / 4 + σ x * u x
  have hu : ContDiff ℝ ∞ u := (contDiff_id.sub contDiff_const).div_const 3
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hk : ContDiff ℝ ∞ k := hu.add (hσ.div_const 4)
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (hσ.mul hu)
  let P := axisPicture 1 u k r
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < r x := fun x hx => by
    have h1 := Real.smoothTransition.nonneg (3 * x - 1)
    have h2 := Real.smoothTransition.le_one (3 * x - 1)
    have hσ' : |σ x| ≤ 1 := abs_le.2 ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
    have hu' : |u x| ≤ 1 / 6 := abs_le.2
      ⟨by simp only [u]; linarith [hx.1], by simp only [u]; linarith [hx.2]⟩
    have := abs_le.1 ((abs_mul (σ x) (u x)).trans_le
      (mul_le_mul hσ' hu' (abs_nonneg _) zero_le_one))
    simp only [r]
    linarith [this.1]
  have hP0 : ∀ x θ, x ≤ 1 / 3 → P (x, θ) = ((-1 / 4 : ℝ) : ℂ) +
      ((1 / 12 + x / 3 : ℝ) : ℂ) * (Circle.exp θ : ℂ) := fun x θ hx => by
    have e : σ x = 1 := by
      simp only [σ, Real.smoothTransition.zero_of_nonpos (by linarith : 3 * x - 1 ≤ 0)]
      norm_num
    rw [smul_cexp]
    simp only [P, axisPicture, k, r, e, u]
    push_cast
    ring
  have hP1 : ∀ x θ, 2 / 3 ≤ x → P (x, θ) = ((1 / 4 : ℝ) : ℂ) +
      ((1 / 12 + (1 - x) / 3 : ℝ) : ℂ) * (Circle.exp (Real.pi + -1 * θ) : ℂ) := fun x θ hx => by
    have e : σ x = -1 := by
      simp only [σ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * x - 1)]
      norm_num
    rw [smul_cexp, neg_one_mul, ← sub_eq_add_neg, Real.cos_pi_sub, Real.sin_pi_sub]
    simp only [P, axisPicture, k, r, e, u]
    push_cast
    ring
  have hline : ∀ x, P (x, 0) = (u x : ℂ) := fun x => by simp [P, axisPicture]
  have hπ := Real.pi_pos
  have hc : ∀ x ∈ Icc (0 : ℝ) (1 / 16), Real.arctan ((halfLineMk (Real.tan (4 * Real.pi * x))).1 0)
      = 4 * Real.pi * x := fun x hx =>
    arctan_halfLineMk_tan (mul_nonneg (by positivity) hx.1) (by nlinarith [hx.2])
  obtain ⟨δ, F, hδ, hF, hFP⟩ := exists_isSeamBand (S := W) hW.1 isOpen_pantsInside
    (pantsInside_subset_range hW) (c := W.inCollar) (T := fun x => Real.tan (4 * Real.pi * x))
    (z₀ := fun θ => Sum.inl (Circle.exp θ))
    (z₁ := fun θ => Sum.inr (Circle.exp (Real.pi + -1 * θ))) (ρ := 1 / 16) (by norm_num) (P := P)
    (contDiff_axisPicture hu hk hr)
    (fun x hx => bijective_fderiv_axisPicture one_ne_zero
      (((hasDerivAt_id x).sub_const (1 / 2)).div_const 3) (by norm_num)
      (hk.differentiable (by simp) x) (hr.differentiable (by simp) x) (hpos x hx).ne')
    (fun x _ y _ e => by
      simp only [hline, Complex.ofReal_inj, u] at e
      linarith)
    (fun x hx θ => by
      rw [hP0 x θ (by linarith [hx.2])]
      refine Eq.trans ?_ (hW.2.2.1 (halfLineMk (Real.tan (4 * Real.pi * x)), Circle.exp θ)).symm
      rw [hc x hx]
      push_cast
      field_simp
      ring)
    (fun x hx θ => by
      rw [hP1 x θ (by linarith [hx.1])]
      refine Eq.trans ?_ (hW.2.2.2.1 (halfLineMk (Real.tan (4 * Real.pi * (1 - x))),
        Circle.exp (Real.pi + -1 * θ))).symm
      rw [hc (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      push_cast
      field_simp
      ring)
    (fun x hx θ => by
      rw [hP0 x θ (by linarith [hx.2])]
      exact add_mul_mem_pantsInside (.inr rfl) (by linarith [hx.1]) (by linarith [hx.2]) _)
    (fun x hx θ => by
      rw [hP1 x θ (by linarith [hx.1])]
      exact add_mul_mem_pantsInside (.inl rfl) (by linarith [hx.2]) (by linarith [hx.1]) _)
    (fun x hx => by
      rw [hline]
      have h1 : -1 / 6 < u x := by simp only [u]; linarith [hx.1]
      have h2 : u x < 1 / 6 := by simp only [u]; linarith [hx.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      · rw [show (u x : ℂ) + 1 / 4 = ((u x + 1 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · rw [show (u x : ℂ) - 1 / 4 = ((u x - 1 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith)
  refine ⟨_, _, _, _, F, hF, by norm_num, by norm_num, fun x => ?_,
    isLocalDiffeomorphAt_tan_mul (by positivity), fun w => ?_, fun w => ?_, fun x hx => ?_, ?_⟩
  · rw [mul_neg, Real.tan_neg]
  · have h := (isLocalDiffeomorph_exp_affine 0 hδ.ne' w).comp (K := 𝓡 1)
      (P := (circle.sum circle).carrier) (g := Sum.inl) (isLocalDiffeomorphAt_inl (Circle.exp _))
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
      (Filter.Eventually.of_forall fun t => by simp; rfl)
  · have h := (isLocalDiffeomorph_exp_affine Real.pi (neg_ne_zero.2 hδ.ne') w).comp (K := 𝓡 1)
      (P := (circle.sum circle).carrier) (g := Sum.inr) (isLocalDiffeomorphAt_inr (Circle.exp _))
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
      (Filter.Eventually.of_forall fun t => by simp; rfl)
  · exact Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by positivity) hx.1)
      (by nlinarith [hx.2])
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨x, hx, rfl⟩
      show (ι (F (x, 0))).im = 0 ∧ |(ι (F (x, 0))).re| ≤ 1 / 6
      rw [hFP x hx, hline]
      refine ⟨Complex.ofReal_im _, abs_le.2 ⟨?_, ?_⟩⟩ <;>
        simp only [Complex.ofReal_re, u] <;> linarith [hx.1, hx.2]
    · have h := abs_le.1 hp.2
      refine ⟨3 * (ι p).re + 1 / 2, ⟨by linarith, by linarith⟩, hW.1.1 ?_⟩
      rw [hFP _ ⟨by linarith, by linarith⟩, hline]
      refine Complex.ext ?_ ?_
      · simp only [Complex.ofReal_re, u]
        ring
      · simp [hp.1]

/-- **The band about the imaginary axis.** -/
theorem exists_band_imagArc (hW : IsStandardPants W ι) :
    ∃ (T : ℝ → ℝ) (z₀ z₁ : ℝ → circle.carrier) (ρ : ℝ) (F : ℝ × ℝ → W.carrier),
      IsSeamBand (S := W) W.outCollar T z₀ z₁ ρ F ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ x, T (-x) = -T x) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T 0 ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₀ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ z₁ ∧
      (∀ x ∈ Ioc (0 : ℝ) ρ, 0 < T x) ∧
      (fun x => F (x, 0)) '' Icc (0 : ℝ) 1 = imagArc ι := by
  let u : ℝ → ℝ := fun x => 2 * x - 1
  let f₀ : ℝ → ℝ := fun x => 1 - Real.smoothTransition (8 * x - 1)
  let f₁ : ℝ → ℝ := fun x => Real.smoothTransition (8 * x - 6)
  let r : ℝ → ℝ := fun x => 1 + f₀ x * (-u x - 1) + f₁ x * (u x - 1)
  have hu : ContDiff ℝ ∞ u := (contDiff_const.mul contDiff_id).sub contDiff_const
  have hr : ContDiff ℝ ∞ r := (contDiff_const.add ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      (hu.neg.sub contDiff_const))).add
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (hu.sub contDiff_const))
  have hlo : ∀ x, x ≤ 3 / 4 → f₁ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hhi : ∀ x, 1 / 4 ≤ x → f₀ x = 0 := fun x hx => by
    simp only [f₀, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * x - 1), sub_self]
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < r x := fun x hx => by
    rcases le_total x (1 / 4) with h | h
    · have h1 := Real.smoothTransition.nonneg (8 * x - 1)
      have h2 := Real.smoothTransition.le_one (8 * x - 1)
      simp only [r, hlo x (by linarith), f₀, u]
      nlinarith [hx.1]
    · have h1 := Real.smoothTransition.nonneg (8 * x - 6)
      have h2 := Real.smoothTransition.le_one (8 * x - 6)
      rcases le_total x (3 / 4) with h' | h'
      · simp [r, hlo x h', hhi x h]
      · simp only [r, hhi x h, f₁, u]
        nlinarith [hx.2]
  let P := axisPicture Complex.I u u r
  have hP0 : ∀ x θ, x ≤ 1 / 8 → P (x, θ) = ((1 - 2 * x : ℝ) : ℂ) *
      (Circle.exp (-(Real.pi / 2) + -1 * θ) : ℂ) := fun x θ hx => by
    have e : f₀ x = 1 := by
      simp only [f₀, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * x - 1 ≤ 0), sub_zero]
    rw [smul_cexp, show -(Real.pi / 2) + -1 * θ = -(θ + Real.pi / 2) by ring, Real.cos_neg,
      Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [P, axisPicture, r, e, hlo x (by linarith), u]
    generalize Real.sin θ = s, Real.cos θ = c
    push_cast
    linear_combination ((1 - 2 * (x : ℂ)) * (s : ℂ)) * Complex.I_sq
  have hP1 : ∀ x θ, 7 / 8 ≤ x → P (x, θ) = ((2 * x - 1 : ℝ) : ℂ) *
      (Circle.exp (Real.pi / 2 + 1 * θ) : ℂ) := fun x θ hx => by
    have e : f₁ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [smul_cexp, one_mul, add_comm (Real.pi / 2) θ, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    simp only [P, axisPicture, r, e, hhi x (by linarith), u]
    generalize Real.sin θ = s, Real.cos θ = c
    push_cast
    linear_combination ((2 * (x : ℂ) - 1) * (s : ℂ)) * Complex.I_sq
  have hline : ∀ x, P (x, 0) = Complex.I * (u x : ℂ) := fun x => by simp [P, axisPicture]
  have hπ := Real.pi_pos
  have hc : ∀ x ∈ Icc (0 : ℝ) (1 / 16), Real.arctan ((halfLineMk (Real.tan (2 * Real.pi * x))).1 0)
      = 2 * Real.pi * x := fun x hx =>
    arctan_halfLineMk_tan (mul_nonneg (by positivity) hx.1) (by nlinarith [hx.2])
  obtain ⟨δ, F, hδ, hF, hFP⟩ := exists_isSeamBand (S := W) hW.1 isOpen_pantsInside
    (pantsInside_subset_range hW) (c := W.outCollar) (T := fun x => Real.tan (2 * Real.pi * x))
    (z₀ := fun θ => Circle.exp (-(Real.pi / 2) + -1 * θ))
    (z₁ := fun θ => Circle.exp (Real.pi / 2 + 1 * θ)) (ρ := 1 / 16) (by norm_num) (P := P)
    (contDiff_axisPicture hu hu hr)
    (fun x hx => bijective_fderiv_axisPicture Complex.I_ne_zero
      (((hasDerivAt_id x).const_mul 2).sub_const 1) (by norm_num)
      (hu.differentiable (by simp) x) (hr.differentiable (by simp) x) (hpos x hx).ne')
    (fun x _ y _ e => by
      simp only [hline, mul_eq_mul_left_iff, Complex.I_ne_zero, or_false, Complex.ofReal_inj,
        u] at e
      linarith)
    (fun x hx θ => by
      rw [hP0 x θ (by linarith [hx.2])]
      refine Eq.trans ?_ (hW.2.2.2.2 (halfLineMk (Real.tan (2 * Real.pi * x)),
        Circle.exp (-(Real.pi / 2) + -1 * θ))).symm
      rw [hc x hx]
      push_cast
      field_simp)
    (fun x hx θ => by
      rw [hP1 x θ (by linarith [hx.1])]
      refine Eq.trans ?_ (hW.2.2.2.2 (halfLineMk (Real.tan (2 * Real.pi * (1 - x))),
        Circle.exp (Real.pi / 2 + 1 * θ))).symm
      rw [hc (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      push_cast
      field_simp
      ring)
    (fun x hx θ => by
      rw [hP0 x θ (by linarith [hx.2])]
      exact mul_mem_pantsInside (by linarith [hx.2]) (by linarith [hx.1]) _)
    (fun x hx θ => by
      rw [hP1 x θ (by linarith [hx.1])]
      exact mul_mem_pantsInside (by linarith [hx.1]) (by linarith [hx.2]) _)
    (fun x hx => by
      rw [hline]
      have h1 : -1 < u x := by simp only [u]; linarith [hx.1]
      have h2 : u x < 1 := by simp only [u]; linarith [hx.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨h1, h2⟩
      · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
        norm_num
      · refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
        norm_num)
  refine ⟨_, _, _, _, F, hF, by norm_num, by norm_num, fun x => ?_,
    isLocalDiffeomorphAt_tan_mul (by positivity), fun w => ?_, fun w => ?_, fun x hx => ?_, ?_⟩
  · rw [mul_neg, Real.tan_neg]
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorph_exp_affine (-(Real.pi / 2)) (neg_ne_zero.2 hδ.ne') w)
      (Filter.Eventually.of_forall fun t => congrArg Circle.exp (by ring))
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorph_exp_affine (Real.pi / 2) hδ.ne' w)
      (Filter.Eventually.of_forall fun t => congrArg Circle.exp (by ring))
  · exact Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by positivity) hx.1)
      (by nlinarith [hx.2])
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨x, hx, rfl⟩
      show (ι (F (x, 0))).re = 0
      rw [hFP x hx, hline]
      simp
    · have hm : ι p ∈ range ι := mem_range_self p
      rw [hW.2.1] at hm
      have hn : ‖ι p‖ ≤ 1 := hm.1
      have h := abs_le.1 ((Complex.abs_im_le_norm (ι p)).trans hn)
      refine ⟨((ι p).im + 1) / 2, ⟨by linarith, by linarith⟩, hW.1.1 ?_⟩
      rw [hFP _ ⟨by linarith, by linarith⟩, hline]
      refine Complex.ext ?_ ?_
      · simp [show (ι p).re = 0 from hp]
      · simp [u]
        ring

/-- **An annulus of the handle about the longitude.** -/
theorem exists_annulus_handleLongitude (hW : IsStandardPants W ι) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → (glue W.reverse W).carrier, Injective e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (glue W.reverse W).orientation e ∧
      (∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) ∧
      e '' {p | (p.2 : ℝ) = 1 / 2} = handleLongitude W ι := by
  obtain ⟨T, z₀, z₁, ρ, F, hF, hρ, hρ', hT, hTd, hz₀, hz₁, hTp, himg⟩ := exists_band_legArc hW
  have hF' : IsSeamBand (S := W.reverse) W.reverse.outCollar T z₀ z₁ ρ F :=
    ⟨hF.isInteriorPoint, hF.isLocalDiffeomorphAt, hF.start, hF.finish, hF.injOn⟩
  obtain ⟨e, he, hs, ho, hi, hm⟩ :=
    exists_annulus_of_bands hF' hF hρ hT hTd hz₀ hz₁ hTp hρ'
  refine ⟨e, he, hs, ho, hi, hm.trans ?_⟩
  exact congrArg₂ (fun a b => glueL W.reverse W '' a ∪ glueR W.reverse W '' b) himg himg

/-- **An annulus of the junction about its curve.** -/
theorem exists_annulus_junctionCurve (hW : IsStandardPants W ι) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → (glue W W.reverse).carrier, Injective e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (glue W W.reverse).orientation e ∧
      (∀ p, (𝓡∂ 2).IsInteriorPoint (e p)) ∧
      e '' {p | (p.2 : ℝ) = 1 / 2} = junctionCurve W ι := by
  obtain ⟨T, z₀, z₁, ρ, F, hF, hρ, hρ', hT, hTd, hz₀, hz₁, hTp, himg⟩ := exists_band_imagArc hW
  have hF' : IsSeamBand (S := W.reverse) W.reverse.inCollar T z₀ z₁ ρ F :=
    ⟨hF.isInteriorPoint, hF.isLocalDiffeomorphAt, hF.start, hF.finish, hF.injOn⟩
  obtain ⟨e, he, hs, ho, hi, hm⟩ :=
    exists_annulus_of_bands hF hF' hρ hT hTd hz₀ hz₁ hTp hρ'
  refine ⟨e, he, hs, ho, hi, hm.trans ?_⟩
  exact congrArg₂ (fun a b => glueL W W.reverse '' a ∪ glueR W W.reverse '' b) himg himg

end BordismPresentation.Generation
