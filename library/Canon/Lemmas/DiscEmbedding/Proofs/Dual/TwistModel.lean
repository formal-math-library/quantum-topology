/-
The boundary twist of a thickened Whitney disc.
-/
import Canon.Lemmas.DiscEmbedding.TiltedTurn
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The boundary twist

In the coordinates `z = (s + i t, v)` of a thickened Whitney disc the first sheet is
`t = 0, Im v = 0`.  For an integer `j` there is a map of `ℂ × ℂ` which is the identity off the
band `|s| < 1 / 4`, which keeps the first sheet fixed near its edge, and which above the height
`δ` only turns the fibre `j` times as `s` runs through the band.  It is a local diffeomorphism
along the plane `v = 0`.  It keeps the distance from the axis: at height `t` it is a turn of
`(t, v)` about an axis which tilts from the sheet to the first coordinate as `t` grows.  So a
boundary twist along the first sheet changes the framing of a Whitney disc by any integer.

## Main definitions and results

* `DiscEmbedding.angleTwist α δ`: the tilted turns through the angles `α`;
  `DiscEmbedding.twistMap j δ`: the twist.
* `DiscEmbedding.injective_fderiv_angleTwist`, `DiscEmbedding.injective_fderiv_twistMap`: they
  are local diffeomorphisms along the plane.
-/

open Set Filter Function HandleCalculus.Wall
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The tilt of the axis at the height `t`. -/
def twistTilt (δ t : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (3 * t / δ - 1)

/-- The angle of the twist over the point `s` of the edge. -/
def twistAngle (j : ℤ) (s : ℝ) : ℝ := 2 * Real.pi * j * Real.smoothTransition (2 * s + 1 / 2)

/-- The factor by which the fibre is turned above the height `δ`. -/
def twistPhase (j : ℤ) (s : ℝ) : Circle := Circle.exp (-twistAngle j s)

/-- The tilted turn of a band through the angle `α s` over the position `s`. -/
def angleTwist (α : ℝ → ℝ) (δ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (⟨z.1.re, (tiltedTurn (twistTilt δ z.1.im) (α z.1.re) (z.1.im, z.2)).1⟩,
    (tiltedTurn (twistTilt δ z.1.im) (α z.1.re) (z.1.im, z.2)).2)

variable {α : ℝ → ℝ}

/-- It keeps the position along the edge. -/
@[simp] theorem angleTwist_fst_re (α : ℝ → ℝ) (δ : ℝ) (z : ℂ × ℂ) :
    (angleTwist α δ z).1.re = z.1.re :=
  rfl

/-- It keeps the distance from the axis. -/
theorem sq_add_normSq_angleTwist (α : ℝ → ℝ) (δ : ℝ) (z : ℂ × ℂ) :
    (angleTwist α δ z).1.im ^ 2 + Complex.normSq (angleTwist α δ z).2 =
      z.1.im ^ 2 + Complex.normSq z.2 :=
  sq_add_normSq_tiltedTurn _ _ (z.1.im, z.2)

/-- The axis lies in the sheet below the height `δ / 3`. -/
theorem twistTilt_eq_zero {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ / 3) : twistTilt δ t = 0 := by
  rw [twistTilt, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_one hδ]
  linarith

/-- It is smooth. -/
theorem contDiff_angleTwist (hα : ContDiff ℝ ∞ α) (δ : ℝ) :
    ContDiff ℝ ∞ (angleTwist α δ) := by
  have hmk : ∀ {f g : ℂ × ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun z => (⟨f z, g z⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hs : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hr : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hm : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hφ : ContDiff ℝ ∞ fun z : ℂ × ℂ => twistTilt δ z.1.im :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul ht).div_const δ).sub contDiff_const))
  have hα : ContDiff ℝ ∞ fun z : ℂ × ℂ => α z.1.re := hα.comp hs
  have hA := (hα.cos.mul ((hφ.cos.mul ht).sub (hφ.sin.mul hr))).sub (hα.sin.mul hm)
  have hB := (hφ.sin.mul ht).add (hφ.cos.mul hr)
  exact (hmk hs ((hφ.cos.mul hA).add (hφ.sin.mul hB))).prodMk
    (hmk ((hφ.sin.neg.mul hA).add (hφ.cos.mul hB))
      ((hα.sin.mul ((hφ.cos.mul ht).sub (hφ.sin.mul hr))).add (hα.cos.mul hm)))

/-- **It is a local diffeomorphism along the plane**: its differential there is injective,
as it keeps the distance from the axis and is linear at fixed heights and near the edge. -/
theorem injective_fderiv_angleTwist {δ : ℝ} (hδ : 0 < δ) (hα : ContDiff ℝ ∞ α) (w : ℂ) :
    Injective (fderiv ℝ (angleTwist α δ) (w, 0)) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  set Q := angleTwist α δ
  set c : ℝ → ℂ × ℂ := fun τ => (w, 0) + τ • d with hc
  have hQ : HasDerivAt (fun τ => Q (c τ)) (0 : ℂ × ℂ) 0 := by
    have h := ((contDiff_angleTwist hα δ).differentiable (by simp) (w, 0)).hasFDerivAt
    have hc' : HasDerivAt c d 0 := by
      simpa [hc] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add ((w, 0) : ℂ × ℂ)
    have := h.comp_hasDerivAt_of_eq (0 : ℝ) hc' (by simp [hc])
    rwa [hd] at this
  have hdre : d.1.re = 0 := by
    have h1 : HasDerivAt (fun τ => (Q (c τ)).1.re) (Complex.reCLM (0 : ℂ × ℂ).1) 0 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ))
    have h2 : (fun τ => (Q (c τ)).1.re) = fun τ => w.re + τ * d.1.re := funext fun τ => by
      simp [Q, hc]
    rw [h2] at h1
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d.1.re).const_add w.re).unique h1
  -- the distance from the axis
  have hdt : w.im = 0 ∨ d.1.im = 0 := by
    have hp : HasDerivAt (fun τ => (Q (c τ)).1.im ^ 2 + Complex.normSq (Q (c τ)).2) 0 0 := by
      have him : HasDerivAt (fun τ => (Q (c τ)).1.im) 0 0 := by
        simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ)
      have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ
      have hre : HasDerivAt (fun τ => (Q (c τ)).2.re) 0 0 := by
        simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      have him2 : HasDerivAt (fun τ => (Q (c τ)).2.im) 0 0 := by
        simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      simpa [Complex.normSq_apply] using
        (him.fun_pow 2).fun_add ((hre.fun_mul hre).fun_add (him2.fun_mul him2))
    have hf : (fun τ => (Q (c τ)).1.im ^ 2 + Complex.normSq (Q (c τ)).2) =
        fun τ => (w.im + τ * d.1.im) ^ 2 + τ ^ 2 * Complex.normSq d.2 := funext fun τ => by
      rw [sq_add_normSq_angleTwist]
      simp [hc, Complex.normSq_apply]
      ring
    rw [hf] at hp
    have hq : HasDerivAt (fun τ : ℝ => (w.im + τ * d.1.im) ^ 2 + τ ^ 2 * Complex.normSq d.2)
        (2 * w.im * d.1.im) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const d.1.im).const_add w.im).fun_pow 2).fun_add
        (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (Complex.normSq d.2))
    simpa [or_assoc] using hq.unique hp
  -- near the start the line is carried linearly
  have hlin : ∀ᶠ τ in 𝓝 (0 : ℝ), twistTilt δ (w.im + τ * d.1.im) = twistTilt δ w.im := by
    rcases hdt with h | h
    · have : Tendsto (fun τ : ℝ => w.im + τ * d.1.im) (𝓝 0) (𝓝 0) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 0 (by simp [h])
      filter_upwards [this.eventually (eventually_le_nhds (show (0 : ℝ) < δ / 3 by linarith))]
        with τ hτ
      rw [twistTilt_eq_zero hδ hτ, h, twistTilt_eq_zero hδ (by linarith)]
    · exact Eventually.of_forall fun τ => by simp [h]
  have heq : (fun τ => ((Q (c τ)).1.im, (Q (c τ)).2)) =ᶠ[𝓝 0] fun τ =>
      tiltedTurn (twistTilt δ w.im) (α w.re) (w.im, 0) +
        τ • tiltedTurn (twistTilt δ w.im) (α w.re) (d.1.im, d.2) := by
    filter_upwards [hlin] with τ hτ
    rw [← tiltedTurn_add_smul]
    simp only [Q, angleTwist, hc, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, hdre, mul_zero, add_zero, hτ, zero_add]
    rw [show ((w.im, (0 : ℂ)) + τ • (d.1.im, d.2)) = (w.im + τ * d.1.im, τ • d.2) by simp]
    simp
  have h0 : HasDerivAt (fun τ => ((Q (c τ)).1.im, (Q (c τ)).2)) (0 : ℝ × ℂ) 0 := by
    exact (((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ).congr_deriv
        (by simp)
  have h1 := ((((hasDerivAt_id (0 : ℝ)).smul_const
    (tiltedTurn (twistTilt δ w.im) (α w.re) (d.1.im, d.2))).const_add
    (tiltedTurn (twistTilt δ w.im) (α w.re) (w.im, 0))).congr_of_eventuallyEq
      (heq.trans (Eventually.of_forall fun τ => rfl))).unique h0
  have h2 := eq_zero_of_tiltedTurn_eq_zero (by simpa using h1)
  simp only [Prod.mk_eq_zero] at h2
  exact Prod.ext (Complex.ext hdre h2.1) h2.2

/-- **The boundary twist.** -/
def twistMap (j : ℤ) : ℝ → ℂ × ℂ → ℂ × ℂ := angleTwist (twistAngle j)

variable {j : ℤ} {δ : ℝ}

/-- The twist keeps the position along the edge. -/
@[simp] theorem twistMap_fst_re (j : ℤ) (δ : ℝ) (z : ℂ × ℂ) : (twistMap j δ z).1.re = z.1.re :=
  rfl

/-- The twist keeps the distance from the axis. -/
theorem sq_add_normSq_twistMap (j : ℤ) (δ : ℝ) (z : ℂ × ℂ) :
    (twistMap j δ z).1.im ^ 2 + Complex.normSq (twistMap j δ z).2 =
      z.1.im ^ 2 + Complex.normSq z.2 :=
  sq_add_normSq_angleTwist _ _ z

/-- The angle is a whole number of turns outside the band. -/
theorem exists_twistAngle_eq {s : ℝ} (hs : 1 / 4 ≤ |s|) :
    ∃ k : ℤ, twistAngle j s = k * (2 * Real.pi) := by
  rcases le_abs'.1 hs with h | h
  · exact ⟨0, by rw [twistAngle, Real.smoothTransition.zero_of_nonpos
      (show 2 * s + 1 / 2 ≤ 0 by linarith)]; simp⟩
  · exact ⟨j, by rw [twistAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s + 1 / 2 by
      linarith)]; ring⟩

/-- The twist is the identity outside the band. -/
theorem twistMap_eq_self {z : ℂ × ℂ} (hz : 1 / 4 ≤ |z.1.re|) : twistMap j δ z = z := by
  obtain ⟨k, hk⟩ := exists_twistAngle_eq (j := j) hz
  have hc : Real.cos (twistAngle j z.1.re) = 1 := by rw [hk]; exact Real.cos_int_mul_two_pi k
  have hs : Real.sin (twistAngle j z.1.re) = 0 := by
    rw [hk, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  have h1 := Real.sin_sq_add_cos_sq (twistTilt δ z.1.im)
  refine Prod.ext (Complex.ext rfl ?_) (Complex.ext ?_ ?_)
  · simp only [twistMap, angleTwist, tiltedTurn, hc, hs]
    linear_combination z.1.im * h1
  · simp only [twistMap, angleTwist, tiltedTurn, hc, hs]
    linear_combination z.2.re * h1
  · simp only [twistMap, angleTwist, tiltedTurn, hc, hs]
    ring

/-- Near the edge the twist keeps the first sheet. -/
theorem twistMap_mem_sheet_iff (hδ : 0 < δ) {z : ℂ × ℂ} (ht : z.1.im ≤ δ / 3) :
    twistMap j δ z ∈ sheet ↔ z ∈ sheet := by
  have h := Real.sin_sq_add_cos_sq (twistAngle j z.1.re)
  simp only [sheet, Set.mem_ofPred_eq, twistMap, angleTwist, tiltedTurn, twistTilt_eq_zero hδ ht,
    Real.cos_zero, Real.sin_zero]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination Real.cos (twistAngle j z.1.re) * h1 +
        Real.sin (twistAngle j z.1.re) * h2 - z.1.im * h
    · linear_combination -Real.sin (twistAngle j z.1.re) * h1 +
        Real.cos (twistAngle j z.1.re) * h2 - z.2.im * h
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- The first sheet is fixed. -/
theorem twistMap_of_mem_sheet (hδ : 0 < δ) {z : ℂ × ℂ} (hz : z ∈ sheet) :
    twistMap j δ z = z := by
  obtain ⟨h1, h2⟩ := hz
  simp only [twistMap, angleTwist, tiltedTurn, twistTilt_eq_zero hδ (show z.1.im ≤ δ / 3 by linarith),
    Real.cos_zero, Real.sin_zero]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [h1, h2]

/-- Above the height `δ` the twist only turns the fibre. -/
theorem twistMap_eq_rotate (hδ : 0 < δ) {z : ℂ × ℂ} (ht : δ ≤ z.1.im) :
    twistMap j δ z = (z.1, (twistPhase j z.1.re : ℂ) * z.2) := by
  have hφ : twistTilt δ z.1.im = Real.pi / 2 := by
    rw [twistTilt, Real.smoothTransition.one_of_one_le, mul_one]
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith
  simp only [twistMap, angleTwist, tiltedTurn, hφ, Real.cos_pi_div_two, Real.sin_pi_div_two, twistPhase,
    Circle.coe_exp]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [Complex.exp_re, Complex.exp_im] <;> ring

/-- The twist is smooth. -/
theorem contDiff_twistMap (j : ℤ) (δ : ℝ) : ContDiff ℝ ∞ (twistMap j δ) :=
  contDiff_angleTwist (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))) δ

/-- **The twist is a local diffeomorphism along the plane.** -/
theorem injective_fderiv_twistMap (hδ : 0 < δ) (j : ℤ) (w : ℂ) :
    Injective (fderiv ℝ (twistMap j δ) (w, 0)) :=
  injective_fderiv_angleTwist hδ (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))) w

end DiscEmbedding
