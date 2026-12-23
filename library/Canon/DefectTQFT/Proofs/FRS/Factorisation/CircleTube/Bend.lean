/-
The bend of a line across the axis of a solid torus.
-/
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The bend of a line across the axis of a solid torus

In `Circle × ℂ` a line runs across the axis over the real numbers at the angle `π`, framed by the
imaginary direction.  A map which is the identity outside a tube of radius `ρ`, composed of a
shear of the angle and a shear of the imaginary part, lifts it over the axis: the new line is
`(-1, x + i bendHeight R x)`.  For `|x| ≤ 3 R / 5` it is on the circle of radius `R` about the
axis, and there its framing is turned to the direction of the angle.  Everywhere it is at least
`3 R / 5` away from the axis.

## Main definitions

* `DefectTQFT.FRS.bend R ρ`: the map.

## Main results

* `DefectTQFT.FRS.bendCover_line`: the image of the line.
* `DefectTQFT.FRS.bendCover_line_eventually`: the map near the line, which gives the image of its
  framing.
* `DefectTQFT.FRS.bend_eq_self`: the map moves nothing outside the tube.
* `DefectTQFT.FRS.bijective_bend`, `DefectTQFT.FRS.bijective_mfderiv_bend`: the map is a
  diffeomorphism when `R` is small.
-/

open Set Function Filter Real
open Canon.SolidTorus (cover)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

attribute [local instance] finrank_real_complex_fact'

/-- The cutoff, `1` for `|s| ≤ 3 / 5` and `0` for `|s| ≥ 4 / 5`. -/
def bendCutoff (s : ℝ) : ℝ :=
  smoothTransition ((16 / 25 - s ^ 2) * (25 / 7))

/-- The weight of the shears at the height `y`, `1` near `0` and `0` for `|y| ≥ 2 ρ / 5`. -/
def bendFade (ρ y : ℝ) : ℝ :=
  bendCutoff (2 * y / ρ)

/-- The height of the bent line, on the circle of radius `R` about the axis in the middle. -/
def bendHeight (R x : ℝ) : ℝ :=
  bendCutoff (x / R) * √(R ^ 2 - x ^ 2 * bendCutoff (x / R))

/-- The shear of the angle. -/
def bendShift (R ρ : ℝ) (w : ℂ) : ℝ :=
  bendCutoff (w.re / R) / R * w.im * bendFade ρ w.im

/-- The amount of the shear of the imaginary part at the angle `φ`. -/
def bendLift (R ρ : ℝ) (φ w : ℂ) : ℝ :=
  (bendHeight R w.re + R * bendCutoff (w.re / R) * φ.im) * bendFade ρ w.im

/-- The bend. -/
def bend (R ρ : ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  let φ := p.1 * Circle.exp (bendShift R ρ p.2)
  (φ, p.2 + bendLift R ρ φ p.2 • Complex.I)

/-- The bend on the cover. -/
def bendCover (R ρ : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  let θ := q.1 + bendShift R ρ q.2
  (θ, q.2 + bendLift R ρ (Circle.exp θ) q.2 • Complex.I)

variable {R ρ : ℝ}

theorem contDiff_bendCutoff : ContDiff ℝ ∞ bendCutoff :=
  smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

theorem contDiff_bendFade (ρ : ℝ) : ContDiff ℝ ∞ (bendFade ρ) :=
  contDiff_bendCutoff.comp ((contDiff_const.mul contDiff_id).div_const _)

theorem bendCutoff_mem (s : ℝ) : bendCutoff s ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem bendCutoff_of_abs_le {s : ℝ} (h : |s| ≤ 3 / 5) : bendCutoff s = 1 := by
  refine smoothTransition.one_of_one_le ?_
  rw [← sq_abs s]
  nlinarith [abs_nonneg s]

theorem bendCutoff_of_le_abs {s : ℝ} (h : 4 / 5 ≤ |s|) : bendCutoff s = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  rw [← sq_abs s]
  nlinarith

theorem bendFade_zero : bendFade ρ 0 = 1 :=
  bendCutoff_of_abs_le (by norm_num)

/-- Small radii exist. -/
theorem exists_bendRadius (hρ : 0 < ρ) :
    ∃ R₀ > 0, R₀ ≤ ρ ∧ ∀ R ∈ Ioc 0 R₀, ∀ s, 4 * R * |deriv bendCutoff s| < ρ := by
  have hsupp : HasCompactSupport bendCutoff :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun s hs =>
      bendCutoff_of_le_abs (by
        rw [mem_Icc, ← abs_le, not_le] at hs
        linarith)
  obtain ⟨C, hC⟩ := hsupp.deriv.exists_bound_of_continuous
    (contDiff_bendCutoff.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨ρ / (5 * (C + 1)), by positivity, div_le_self hρ.le (by linarith), fun R hR s => ?_⟩
  have h := (le_div_iff₀ (by positivity)).1 hR.2
  have := hC s
  rw [norm_eq_abs] at this
  nlinarith [hR.1, abs_nonneg (deriv bendCutoff s)]

theorem sub_sq_mul_bendCutoff_pos (hR : 0 < R) (x : ℝ) :
    0 < R ^ 2 - x ^ 2 * bendCutoff (x / R) := by
  by_cases h : |x / R| < 4 / 5
  · rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR] at h
    nlinarith [bendCutoff_mem (x / R) |>.1, bendCutoff_mem (x / R) |>.2, sq_abs x, abs_nonneg x]
  · rw [bendCutoff_of_le_abs (not_lt.1 h), mul_zero, sub_zero]
    positivity

theorem contDiff_bendHeight (hR : 0 < R) : ContDiff ℝ ∞ (bendHeight R) := by
  have hc : ContDiff ℝ ∞ fun x : ℝ => bendCutoff (x / R) :=
    contDiff_bendCutoff.comp (contDiff_id.div_const _)
  exact hc.mul ((contDiff_const.sub ((contDiff_id.pow 2).mul hc)).sqrt fun x =>
    (sub_sq_mul_bendCutoff_pos hR x).ne')

theorem bendHeight_mem (hR : 0 < R) (x : ℝ) : bendHeight R x ∈ Icc 0 R := by
  refine ⟨mul_nonneg (bendCutoff_mem _).1 (sqrt_nonneg _), ?_⟩
  refine (mul_le_of_le_one_left (sqrt_nonneg _) (bendCutoff_mem _).2).trans ?_
  rw [sqrt_le_left hR.le]
  nlinarith [sq_nonneg x, (bendCutoff_mem (x / R)).1]

/-- In the middle the bent line is on the circle of radius `R`. -/
theorem bendHeight_middle (hR : 0 < R) {x : ℝ} (h : |x| ≤ 3 / 5 * R) :
    bendHeight R x = √(R ^ 2 - x ^ 2) := by
  rw [bendHeight, bendCutoff_of_abs_le, one_mul, mul_one]
  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
  linarith

/-- The bent line keeps away from the axis. -/
theorem le_norm_bendLine (hR : 0 < R) (x : ℝ) : 3 / 5 * R ≤ ‖(⟨x, bendHeight R x⟩ : ℂ)‖ := by
  rcases le_total |x| (3 / 5 * R) with h | h
  · have hx : x ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [bendHeight_middle hR h, Complex.norm_eq_sqrt_sq_add_sq, sq_sqrt (sub_nonneg.2 hx),
      add_sub_cancel, sqrt_sq hR.le]
    linarith
  · exact h.trans (Complex.abs_re_le_norm (⟨x, bendHeight R x⟩ : ℂ))

/-- The lifted bend and the bend. -/
theorem cover_bendCover (q : ℝ × ℂ) : cover (bendCover R ρ q) = bend R ρ (cover q) := by
  simp only [cover, bendCover, bend, Circle.exp_add]

theorem contDiff_bendShift : ContDiff ℝ ∞ (bendShift R ρ) :=
  (((contDiff_bendCutoff.comp (Complex.reCLM.contDiff.div_const _)).div_const _).mul
    Complex.imCLM.contDiff).mul ((contDiff_bendFade ρ).comp Complex.imCLM.contDiff)

theorem contDiff_bendLift (hR : 0 < R) :
    ContDiff ℝ ∞ fun p : ℂ × ℂ => bendLift R ρ p.1 p.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  exact (((contDiff_bendHeight hR).comp hx).add ((contDiff_const.mul
    (contDiff_bendCutoff.comp (hx.div_const _))).mul
    (Complex.imCLM.contDiff.comp contDiff_fst))).mul
    ((contDiff_bendFade ρ).comp (Complex.imCLM.contDiff.comp contDiff_snd))

theorem contMDiff_bend (hR : 0 < R) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (bend R ρ) := by
  have hφ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      fun p : Circle × ℂ => p.1 * Circle.exp (bendShift R ρ p.2) :=
    contMDiff_fst.mul (contMDiff_circleExp.comp
      (contDiff_bendShift.contMDiff.comp contMDiff_snd))
  exact hφ.prodMk (((contDiff_snd.add (((contDiff_bendLift hR).comp
    (contDiff_fst.prodMk contDiff_snd)).smul contDiff_const)).contMDiff).comp
      (((contMDiff_coe_sphere (n := 1) (E := ℂ)).comp hφ).prodMk_space contMDiff_snd))

theorem contDiff_bendCover (hR : 0 < R) : ContDiff ℝ ∞ (bendCover R ρ) := by
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 + bendShift R ρ q.2 :=
    contDiff_fst.add (contDiff_bendShift.comp contDiff_snd)
  have he : ContDiff ℝ ∞ fun θ : ℝ => (Circle.exp θ : ℂ) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact hθ.prodMk (contDiff_snd.add
    (((contDiff_bendLift hR).comp ((he.comp hθ).prodMk contDiff_snd)).smul contDiff_const))

/-- The shear of the imaginary part along a vertical line. -/
theorem exists_bendLift_eq (hR : 0 < R) (φ : Circle) (w : ℂ) :
    ∃ c, |c| ≤ 2 * R ∧
      ∀ t : ℝ, bendLift R ρ φ (w + t • Complex.I) = c * bendFade ρ (w.im + t) := by
  refine ⟨bendHeight R w.re + R * bendCutoff (w.re / R) * (φ : ℂ).im, ?_,
    fun t => by simp [bendLift]⟩
  have hd : |(φ : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe φ)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (bendHeight_mem hR _).1,
    abs_of_nonneg (mul_nonneg hR.le (bendCutoff_mem _).1)]
  nlinarith [(bendHeight_mem hR w.re).2, abs_nonneg (φ : ℂ).im,
    mul_le_of_le_one_right hR.le (bendCutoff_mem (w.re / R)).2,
    mul_nonneg hR.le (bendCutoff_mem (w.re / R)).1]

/-- The shear of the imaginary part is weak. -/
theorem abs_mul_deriv_bendFade_lt (hρ : 0 < ρ) (hR' : ∀ s, 4 * R * |deriv bendCutoff s| < ρ)
    {c : ℝ} (hc : |c| ≤ 2 * R) (y : ℝ) : |c * deriv (bendFade ρ) y| < 1 := by
  have h : HasDerivAt (bendFade ρ) (deriv bendCutoff (2 * y / ρ) * (2 / ρ)) y :=
    (contDiff_bendCutoff.differentiable (by simp) _).hasDerivAt.comp y
      (((hasDerivAt_id' y).const_mul 2).div_const ρ |>.congr_deriv (by ring))
  rw [h.deriv, abs_mul, abs_mul, abs_of_pos (div_pos two_pos hρ),
    show |c| * (|deriv bendCutoff (2 * y / ρ)| * (2 / ρ)) =
      2 * |c| * |deriv bendCutoff (2 * y / ρ)| / ρ by ring, div_lt_one hρ]
  exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_lt (hR' _)

/-- At a fixed place the imaginary part is sheared bijectively. -/
theorem bijective_add_bendLift (hR : 0 < R) (hρ : 0 < ρ)
    (hR' : ∀ s, 4 * R * |deriv bendCutoff s| < ρ) (φ : Circle) :
    Bijective fun w : ℂ => w + bendLift R ρ φ w • Complex.I := by
  have key : ∀ x : ℝ, ∃ c, |c| ≤ 2 * R ∧
      (∀ y : ℝ, bendLift R ρ φ ⟨x, y⟩ = c * bendFade ρ y) ∧
      StrictMono fun y => y + c * bendFade ρ y := fun x => by
    obtain ⟨c, hc, he⟩ := exists_bendLift_eq hR φ ⟨x, 0⟩
    refine ⟨c, hc, fun y => ?_, strictMono_of_deriv_pos fun y => ?_⟩
    · rw [← zero_add y, ← he y]
      congr 1
      apply Complex.ext <;> simp
    · rw [show deriv (fun y => y + c * bendFade ρ y) y = 1 + c * deriv (bendFade ρ) y from
        HasDerivAt.deriv ((hasDerivAt_id' y).add (((contDiff_bendFade ρ).differentiable (by simp)
          y).hasDerivAt.const_mul c))]
      linarith [(abs_lt.1 (abs_mul_deriv_bendFade_lt hρ hR' hc y)).1]
  refine ⟨fun w w' h => ?_, fun w => ?_⟩
  · simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.I_re, Complex.I_im, smul_eq_mul, mul_one] at h
    obtain ⟨c, -, he, hm⟩ := key w.re
    have e1 := he w.im
    have e2 := he w'.im
    rw [show (⟨w.re, w.im⟩ : ℂ) = w from rfl] at e1
    have hre : w.re = w'.re := by simpa using h.1
    simp only [hre] at e2
    exact Complex.ext hre (hm.injective (show w.im + c * bendFade ρ w.im =
      w'.im + c * bendFade ρ w'.im by rw [← e1, ← e2]; exact h.2))
  · obtain ⟨c, hc, he, -⟩ := key w.re
    have hb : ∀ y, |c * bendFade ρ y| ≤ 2 * R := fun y => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ bendFade ρ y from (bendCutoff_mem _).1)]
      exact (mul_le_of_le_one_right (abs_nonneg c) (bendCutoff_mem _).2).trans hc
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (a := w.im - 2 * R) (b := w.im + 2 * R)
      (by linarith) (f := fun y => y + c * bendFade ρ y)
      (continuous_id.add ((contDiff_bendFade ρ).continuous.const_mul c)).continuousOn
      (show w.im ∈ Icc _ _ from ⟨by linarith only [abs_le.1 (hb (w.im - 2 * R))],
        by linarith only [abs_le.1 (hb (w.im + 2 * R))]⟩)
    exact ⟨⟨w.re, y⟩, Complex.ext (by simp) (by simpa [he] using hy)⟩

/-- The bend is bijective. -/
theorem bijective_bend (hR : 0 < R) (hρ : 0 < ρ)
    (hR' : ∀ s, 4 * R * |deriv bendCutoff s| < ρ) :
    Bijective (bend R ρ) := by
  refine ⟨fun p p' h => ?_, fun q => ?_⟩
  · simp only [bend, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1] at h2
    have e := (bijective_add_bendLift hR hρ hR' _).injective h2
    rw [e] at h1
    exact Prod.ext (mul_right_cancel h1) e
  · obtain ⟨w, hw⟩ := (bijective_add_bendLift hR hρ hR' q.1).surjective q.2
    refine ⟨(q.1 / Circle.exp (bendShift R ρ w), w), ?_⟩
    simp only [bend, div_mul_cancel]
    exact Prod.ext rfl hw

/-- The shear of the imaginary part on the cover is smooth. -/
theorem contDiff_bendLift_cover (hR : 0 < R) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => bendLift R ρ (Circle.exp p.1) p.2 := by
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2) := by
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).prodMk contDiff_snd
  have h := ContDiff.comp (g := fun p : ℂ × ℂ => bendLift R ρ p.1 p.2)
    (f := fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2)) (contDiff_bendLift hR) he
  exact h

/-- The differential of the lifted bend, in the two steps. -/
theorem fderiv_bendCover_apply (hR : 0 < R) (q v : ℝ × ℂ) :
    fderiv ℝ (bendCover R ρ) q v =
      (v.1 + fderiv ℝ (bendShift R ρ) q.2 v.2, v.2 +
        fderiv ℝ (fun p : ℝ × ℂ => bendLift R ρ (Circle.exp p.1) p.2) (q.1 + bendShift R ρ q.2, q.2)
          (v.1 + fderiv ℝ (bendShift R ρ) q.2 v.2, v.2) • Complex.I) := by
  have hθ : HasFDerivAt (fun q : ℝ × ℂ => q.1 + bendShift R ρ q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℂ + (fderiv ℝ (bendShift R ρ) q.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    hasFDerivAt_fst.add
      ((contDiff_bendShift.differentiable (by simp) _).hasFDerivAt.comp q hasFDerivAt_snd)
  have hK := ((contDiff_bendLift_cover (ρ := ρ) hR).differentiable (by simp)
    (q.1 + bendShift R ρ q.2, q.2)).hasFDerivAt
  have hl := HasFDerivAt.comp (g := fun p : ℝ × ℂ => bendLift R ρ (Circle.exp p.1) p.2)
    (f := fun q : ℝ × ℂ => (q.1 + bendShift R ρ q.2, q.2)) q hK (hθ.prodMk hasFDerivAt_snd)
  have h : HasFDerivAt (bendCover R ρ) _ q :=
    hθ.prodMk (hasFDerivAt_snd.add (hl.smul_const Complex.I))
  rw [h.fderiv]
  simp

/-- The lifted bend is immersive. -/
theorem injective_fderiv_bendCover (hR : 0 < R) (hρ : 0 < ρ)
    (hR' : ∀ s, 4 * R * |deriv bendCutoff s| < ρ)
    (q : ℝ × ℂ) : Injective (fderiv ℝ (bendCover R ρ) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_bendCover_apply hR, Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  rw [h1] at h2
  set θ := q.1 + bendShift R ρ q.2
  set K := fun p : ℝ × ℂ => bendLift R ρ (Circle.exp p.1) p.2
  set a := fderiv ℝ K (θ, q.2) (0, v.2)
  have hv2 : v.2 = (-a) • Complex.I := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h2
  obtain ⟨c, hcb, hc⟩ := exists_bendLift_eq (ρ := ρ) hR (Circle.exp θ) q.2
  have hlt := abs_mul_deriv_bendFade_lt hρ hR' hcb q.2.im
  have hd : HasDerivAt (fun t : ℝ => K ((θ, q.2) + t • ((0 : ℝ), Complex.I)))
      (fderiv ℝ K (θ, q.2) (0, Complex.I)) 0 := by
    refine ((contDiff_bendLift_cover hR).differentiable (by simp)
      (θ, q.2)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), Complex.I)).const_add (θ, q.2)
  have hd' : HasDerivAt (fun t : ℝ => c * bendFade ρ (q.2.im + t))
      (c * deriv (bendFade ρ) q.2.im) 0 := by
    have h := ((contDiff_bendFade ρ).differentiable (by simp)
        (q.2.im + 0)).hasDerivAt.comp_const_add
      q.2.im 0
    rw [add_zero] at h
    exact h.const_mul c
  have he : fderiv ℝ K (θ, q.2) (0, Complex.I) = c * deriv (bendFade ρ) q.2.im :=
    hd.unique (hd'.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [K, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hc]))
  have ha : a = -a * (c * deriv (bendFade ρ) q.2.im) := by
    conv_lhs => rw [show a = fderiv ℝ K (θ, q.2) (0, v.2) from rfl, hv2,
      show ((0 : ℝ), (-a) • Complex.I) = (-a) • ((0 : ℝ), Complex.I) from by simp]
    rw [map_smul, he, smul_eq_mul]
  have ha0 : a = 0 := by
    by_contra h0
    have : c * deriv (bendFade ρ) q.2.im = -1 := mul_left_cancel₀ h0 (by linarith)
    rw [this] at hlt
    simp at hlt
  rw [ha0, neg_zero, zero_smul] at hv2
  exact Prod.ext (by simpa [hv2] using h1) hv2

/-- The differential of the bend is bijective. -/
theorem bijective_mfderiv_bend (hR : 0 < R) (hρ : 0 < ρ)
    (hR' : ∀ s, 4 * R * |deriv bendCutoff s| < ρ)
    (p : Circle × ℂ) :
    Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (bend R ρ) p) := by
  obtain ⟨q, rfl⟩ := Canon.SolidTorus.surjective_cover p
  have hc := Canon.SolidTorus.contMDiff_cover.mdifferentiable (by simp)
  have e := mfderiv_comp q ((contMDiff_bend (ρ := ρ) hR).mdifferentiableAt (by simp)) (hc q)
  rw [show bend R ρ ∘ cover = cover ∘ bendCover R ρ from
      funext fun q => (cover_bendCover q).symm,
    mfderiv_comp q (hc _) ((contDiff_bendCover hR).contMDiff.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at e
  have hb : Bijective (fderiv ℝ (bendCover R ρ) q) :=
    ⟨injective_fderiv_bendCover hR hρ hR' q, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (bendCover R ρ) q).toLinearMap)).1 (injective_fderiv_bendCover hR hρ hR' q)⟩
  refine (Bijective.of_comp_iff (f := mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (bend R ρ) (cover q)) (Canon.SolidTorus.bijective_differential_cover q)).1 ?_
  have h2 := (Canon.SolidTorus.bijective_differential_cover (bendCover R ρ q)).comp hb
  refine (congrArg Bijective (funext fun v => ?_)).mpr h2
  exact (congrArg (fun L => L v) e).symm

/-- Outside the tube the bend moves nothing. -/
theorem bend_eq_self (hR : 0 < R) (hρ : R ≤ ρ) {p : Circle × ℂ} (h : ρ ≤ ‖p.2‖) :
    bend R ρ p = p := by
  have key : bendShift R ρ p.2 = 0 ∧ ∀ φ, bendLift R ρ φ p.2 = 0 := by
    have h0 : 0 < ρ := hR.trans_le hρ
    by_cases hi : 2 / 5 * ρ ≤ |p.2.im|
    · have : bendFade ρ p.2.im = 0 := bendCutoff_of_le_abs (by
        rw [abs_div, abs_mul, abs_two, abs_of_pos h0, le_div_iff₀ h0]
        linarith)
      simp [bendShift, bendLift, this]
    have hcut : bendCutoff (p.2.re / R) = 0 := bendCutoff_of_le_abs (by
      rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      have e := Complex.sq_norm p.2
      rw [Complex.normSq_apply] at e
      nlinarith [mul_le_mul h h h0.le (norm_nonneg _), mul_le_mul hρ hρ hR.le h0.le,
        mul_le_mul (not_le.1 hi).le (not_le.1 hi).le (abs_nonneg _) (by positivity),
        sq_abs p.2.re, sq_abs p.2.im])
    simp [bendShift, bendLift, bendHeight, hcut]
  simp [bend, key.1, key.2]

/-- The image of the line. -/
theorem bendCover_line (x : ℝ) :
    bendCover R ρ (π, ⟨x, 0⟩) = (π, ⟨x, bendHeight R x⟩) := by
  refine Prod.ext (by simp [bendCover, bendShift]) (Complex.ext (by simp [bendCover]) ?_)
  simp [bendCover, bendShift, bendLift, bendFade_zero]

/-- Near the line the bend is given by a turn of the angle and a shear. -/
theorem bendCover_line_eventually (hρ : 0 < ρ) (x : ℝ) :
    (fun t : ℝ => bendCover R ρ (π, ⟨x, t⟩)) =ᶠ[𝓝 0] fun t =>
      (π + bendCutoff (x / R) / R * t,
        ⟨x, t + (bendHeight R x - R * bendCutoff (x / R) * sin (bendCutoff (x / R) / R * t))⟩) := by
  filter_upwards [eventually_abs_sub_lt 0 (show (0 : ℝ) < 3 / 10 * ρ by positivity)] with t ht
  have hfade : bendFade ρ t = 1 := bendCutoff_of_abs_le (by
    rw [sub_zero] at ht
    rw [abs_div, abs_mul, abs_two, abs_of_pos hρ, div_le_iff₀ hρ]
    linarith)
  refine Prod.ext (by simp [bendCover, bendShift, hfade]) (Complex.ext (by simp [bendCover]) ?_)
  simp [bendCover, bendShift, bendLift, hfade, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    -Complex.ofReal_add, -Complex.ofReal_mul, -Complex.ofReal_div]
  ring

end DefectTQFT.FRS

end
