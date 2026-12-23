/-
A motion of the ball that carries the diameter and a strip on it to the pushed diameter.
-/
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerPoint
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SlabLift
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The motion of a ball of the two-point sphere

Four shears along coordinate axes, each the identity near the unit sphere and outside: a slide
along the diameter that squeezes its middle to the radii near `1 / 2`, two shears that bend the
middle of a narrow strip on it onto a sector of radii, and the push off the centre.

## Main results

* `DefectTQFT.FRS.SphereSketch.exists_innerMotion`: the motion.
-/

open Set Real
open DefectTQFT.RoundSphere
open RibbonGraphB (det3 det3_map unitSquare)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The derivative of a cut-off. -/
theorem hasDerivAt_heightCutoff (a b t : ℝ) :
    HasDerivAt (heightCutoff a b)
      (deriv smoothTransition ((b ^ 2 - t ^ 2) / (b ^ 2 - a ^ 2)) * (-(2 * t) / (b ^ 2 - a ^ 2)))
      t := by
  refine HasDerivAt.comp t
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt ?_
  exact ((((hasDerivAt_id t).pow 2).const_sub (b ^ 2)).div_const _).congr_deriv (by simp)

/-- A cut-off is flat at zero. -/
theorem deriv_heightCutoff_zero (a b : ℝ) : deriv (heightCutoff a b) 0 = 0 := by
  rw [(hasDerivAt_heightCutoff a b 0).deriv]
  simp

/-- A cut-off is flat where it vanishes. -/
theorem deriv_heightCutoff_of_le_abs {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ |t|) :
    deriv (heightCutoff a b) t = 0 := by
  rw [(hasDerivAt_heightCutoff a b t).deriv, deriv_smoothTransition_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs t]) (by nlinarith)

/-- The steepness of a cut-off. -/
theorem abs_deriv_heightCutoff_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (t : ℝ) :
    |deriv (heightCutoff a b) t| ≤ 4 * b / (b ^ 2 - a ^ 2) ∧
      |t * deriv (heightCutoff a b) t| ≤ 4 * b ^ 2 / (b ^ 2 - a ^ 2) := by
  have hd : (0 : ℝ) < b ^ 2 - a ^ 2 := by nlinarith
  rcases le_or_gt b |t| with ht | ht
  · rw [deriv_heightCutoff_of_le_abs ha hab ht, mul_zero, abs_zero]
    exact ⟨div_nonneg (by linarith) hd.le, div_nonneg (by positivity) hd.le⟩
  · have hb : |deriv (heightCutoff a b) t| ≤ 2 * (2 * |t| / (b ^ 2 - a ^ 2)) := by
      rw [(hasDerivAt_heightCutoff a b t).deriv, abs_mul, abs_div, abs_neg, abs_mul, abs_two,
        abs_of_pos hd, abs_of_nonneg smoothTransition.monotone.deriv_nonneg]
      gcongr
      exact deriv_smoothTransition_le_two _
    constructor
    · refine hb.trans ?_
      rw [← mul_div_assoc]
      gcongr ?_ / _
      linarith
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans ?_
      rw [← mul_div_assoc, ← mul_div_assoc]
      gcongr ?_ / _
      nlinarith [abs_nonneg t]

/-- A composite of maps of space with positive determinants has positive determinants. -/
theorem det3_fderiv_comp_pos {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (pf : ∀ p, 0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0))
      (fderiv ℝ f p (0, 0, 1)))
    (pg : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1))) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (f ∘ g) p (1, 0, 0)) (fderiv ℝ (f ∘ g) p (0, 1, 0))
      (fderiv ℝ (f ∘ g) p (0, 0, 1)) := by
  rw [fderiv_comp p (hf _) (hg _)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos (pf _) (pg _)

/-- A shear of space along `v` with `1 + ∂ᵥσ > 0` is a diffeomorphism with positive
determinants. -/
theorem exists_shear {σ : ℝ × ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (v : ℝ × ℝ × ℝ)
    (hpos : ∀ p, 0 < 1 + fderiv ℝ σ p v) {M : ℝ} (hM : ∀ p, |σ p| ≤ M) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, φ p = p + σ p • v) ∧ (∀ p u, fderiv ℝ φ p u = u + fderiv ℝ σ p u • v) ∧
      ∀ p, 0 < det3 (fderiv ℝ φ p (1, 0, 0)) (fderiv ℝ φ p (0, 1, 0))
        (fderiv ℝ φ p (0, 0, 1)) := by
  obtain ⟨φ, hφ⟩ := DirectionalShear.exists_diffeomorph hσ v hpos hM
  have hd : ∀ p u, fderiv ℝ φ p u = u + fderiv ℝ σ p u • v := fun p u => by
    rw [show (⇑φ) = fun p => p + σ p • v from funext hφ,
      (DirectionalShear.hasFDerivAt (hσ.differentiable (by simp)) v p).fderiv]
    simp
  refine ⟨φ, hφ, hd, fun p => ?_⟩
  have key : fderiv ℝ σ p v = v.1 * fderiv ℝ σ p (1, 0, 0) + v.2.1 * fderiv ℝ σ p (0, 1, 0) +
      v.2.2 * fderiv ℝ σ p (0, 0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul,
      ← map_add, ← map_add]
    congr 1
    ext <;> simp
  have h := hpos p
  rw [key] at h
  simp only [hd, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

/-- The derivative of a function of space along the first axis. -/
theorem fderiv_axis_first {σ : ℝ × ℝ × ℝ → ℝ} (hσ : Differentiable ℝ σ) {p : ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun x => σ (x, p.2.1, p.2.2)) d p.1) : fderiv ℝ σ p (1, 0, 0) = d :=
  ((hσ p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk
    ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))).unique h

/-- The derivative of a function of space along the second axis. -/
theorem fderiv_axis_second {σ : ℝ × ℝ × ℝ → ℝ} (hσ : Differentiable ℝ σ) {p : ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun y => σ (p.1, y, p.2.2)) d p.2.1) : fderiv ℝ σ p (0, 1, 0) = d :=
  ((hσ p).hasFDerivAt.comp_hasDerivAt p.2.1 ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))).unique h

/-- The derivative of a function of space along the third axis. -/
theorem fderiv_axis_third {σ : ℝ × ℝ × ℝ → ℝ} (hσ : Differentiable ℝ σ) {p : ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun z => σ (p.1, p.2.1, z)) d p.2.2) : fderiv ℝ σ p (0, 0, 1) = d :=
  ((hσ p).hasFDerivAt.comp_hasDerivAt p.2.2 ((hasDerivAt_const p.2.2 p.1).prodMk
    ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))).unique h

/-- The window of the slide along the diameter. -/
def axisWindow (z : ℝ) : ℝ :=
  smoothStep (-(9 / 10)) (-(1 / 4)) z * (1 - smoothStep (11 / 20) (9 / 10) z)

/-- The heights to which the diameter slides. -/
def innerAxis (z : ℝ) : ℝ :=
  z + axisWindow z * (1 / 2 - 24 / 25 * z)

theorem contDiff_innerAxis : ContDiff ℝ ∞ innerAxis :=
  contDiff_id.add (((contDiff_smoothStep _ _).mul
    (contDiff_const.sub (contDiff_smoothStep _ _))).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem innerAxis_of_ge {z : ℝ} (h : 9 / 10 ≤ |z|) : innerAxis z = z := by
  rcases le_abs.1 h with h | h
  · simp [innerAxis, axisWindow, smoothStep_of_ge (show (11 / 20 : ℝ) < 9 / 10 by norm_num) h]
  · rw [innerAxis, axisWindow, smoothStep_of_le (show (-(9 / 10) : ℝ) < -(1 / 4) by norm_num)
      (show z ≤ -(9 / 10) by linarith)]
    ring

theorem innerAxis_of_le {z : ℝ} (h : |z| ≤ 1 / 4) : innerAxis z = 1 / 2 + z / 25 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [innerAxis, axisWindow, smoothStep_of_ge (by norm_num) h1,
    smoothStep_of_le (by norm_num) (by linarith : z ≤ 11 / 20)]
  ring

theorem deriv_innerAxis_pos (z : ℝ) : 0 < deriv innerAxis z := by
  have ha := ((contDiff_smoothStep (-(9 / 10)) (-(1 / 4))).differentiable (by simp) z).hasDerivAt
  have hb := ((contDiff_smoothStep (11 / 20) (9 / 10)).differentiable (by simp) z).hasDerivAt
  have a0 : 0 ≤ smoothStep (-(9 / 10)) (-(1 / 4)) z := smoothTransition.nonneg _
  have a1 : smoothStep (-(9 / 10)) (-(1 / 4)) z ≤ 1 := smoothTransition.le_one _
  have b0 : 0 ≤ smoothStep (11 / 20) (9 / 10) z := smoothTransition.nonneg _
  have b1 : smoothStep (11 / 20) (9 / 10) z ≤ 1 := smoothTransition.le_one _
  have da := (monotone_smoothStep (show (-(9 / 10) : ℝ) < -(1 / 4) by norm_num)).deriv_nonneg
    (x := z)
  have db := (monotone_smoothStep (show (11 / 20 : ℝ) < 9 / 10 by norm_num)).deriv_nonneg (x := z)
  have h : HasDerivAt innerAxis (1 +
      ((deriv (smoothStep (-(9 / 10)) (-(1 / 4))) z * (1 - smoothStep (11 / 20) (9 / 10) z) +
        smoothStep (-(9 / 10)) (-(1 / 4)) z * -deriv (smoothStep (11 / 20) (9 / 10)) z) *
          (1 / 2 - 24 / 25 * z) +
        axisWindow z * -(24 / 25))) z :=
    (hasDerivAt_id z).add ((ha.mul (hb.const_sub 1)).mul
      ((((hasDerivAt_id z).const_mul (24 / 25)).const_sub (1 / 2)).congr_deriv (by ring)))
  rw [h.deriv]
  have hw : axisWindow z * (24 / 25) ≤ 24 / 25 := by
    have : axisWindow z ≤ 1 := mul_le_one₀ a1 (by linarith) (by linarith)
    linarith
  rcases le_or_gt z 0 with hz | hz
  · have hd : deriv (smoothStep (11 / 20) (9 / 10)) z = 0 := by
      have he : smoothStep (11 / 20) (9 / 10) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (show z < 11 / 20 by linarith)).mono fun x hx =>
          smoothStep_of_le (by norm_num) hx.le
      rw [he.deriv_eq, deriv_const]
    rw [hd]
    nlinarith [mul_nonneg (mul_nonneg da (sub_nonneg.2 b1)) (show 0 ≤ 1 / 2 - 24 / 25 * z by
      linarith)]
  · have hd : deriv (smoothStep (-(9 / 10)) (-(1 / 4))) z = 0 := by
      have he : smoothStep (-(9 / 10)) (-(1 / 4)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds (show -(1 / 4) < z by linarith)).mono fun x hx =>
          smoothStep_of_ge (by norm_num) hx.le
      rw [he.deriv_eq, deriv_const]
    rw [hd]
    rcases lt_or_ge z (11 / 20) with hz' | hz'
    · have hd' : deriv (smoothStep (11 / 20) (9 / 10)) z = 0 := by
        have he : smoothStep (11 / 20) (9 / 10) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          (eventually_lt_nhds hz').mono fun x hx => smoothStep_of_le (by norm_num) hx.le
        rw [he.deriv_eq, deriv_const]
      rw [hd']
      nlinarith
    · nlinarith [mul_nonneg (mul_nonneg a0 db) (show 0 ≤ -(1 / 2 - 24 / 25 * z) by linarith)]

/-- The amount of the slide along the diameter. -/
def slideAmount (p : ℝ × ℝ × ℝ) : ℝ :=
  heightCutoff (1 / 10) (1 / 4) p.1 * heightCutoff (1 / 10) (1 / 4) p.2.1 *
    (innerAxis p.2.2 - p.2.2)

/-- The factor by which the strip tilts. -/
def tiltFactor (x : ℝ) : ℝ :=
  2 * (1 - 2 * x) / (1 + (1 - 2 * x) ^ 2)

/-- The amount of the first bend of the strip. -/
def tiltAmount (p : ℝ × ℝ × ℝ) : ℝ :=
  heightCutoff (1 / 500) (1 / 250) p.1 * heightCutoff (1 / 500) (1 / 250) p.2.1 *
    (heightCutoff (1 / 50) (1 / 10) (p.2.2 - 1 / 2) *
      ((p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2))

/-- The factor of the second bend, guarded away from the strip. -/
def bendFactor (x : ℝ) : ℝ :=
  (1 - x) / (1 - 2 * (x * heightCutoff (1 / 100) (1 / 10) x))

/-- The amount of the second bend of the strip. -/
def bendAmount (p : ℝ × ℝ × ℝ) : ℝ :=
  heightCutoff (1 / 500) (1 / 250) p.2.1 * heightCutoff (3 / 250) (1 / 50) (p.2.2 - 1 / 2) *
    (heightCutoff (1 / 500) (1 / 250) p.1 * (p.1 * (2 * p.2.2 * bendFactor p.1 - 1)))

/-- The amount of the push off the centre. -/
def pushAmount (p : ℝ × ℝ × ℝ) : ℝ :=
  heightCutoff 0 (1 / 2) p.2.1 * innerPush p.2.2 * heightCutoff 0 (1 / 2) p.1

theorem bendFactor_den_pos (x : ℝ) :
    0 < 1 - 2 * (x * heightCutoff (1 / 100) (1 / 10) x) := by
  rcases le_or_gt (1 / 10) |x| with h | h
  · rw [heightCutoff_of_le_abs (by norm_num) (by norm_num) h]
    norm_num
  · have h0 : 0 ≤ heightCutoff (1 / 100) (1 / 10) x := smoothTransition.nonneg _
    have h1 : heightCutoff (1 / 100) (1 / 10) x ≤ 1 := smoothTransition.le_one _
    have := abs_lt.1 h
    nlinarith

theorem contDiff_bendFactor : ContDiff ℝ ∞ bendFactor :=
  (contDiff_const.sub contDiff_id).div
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.mul (contDiff_heightCutoff _ _))))
    fun x => (bendFactor_den_pos x).ne'

theorem bendFactor_of_le {x : ℝ} (h : |x| ≤ 1 / 100) : bendFactor x = (1 - x) / (1 - 2 * x) := by
  rw [bendFactor, heightCutoff_of_abs_le (by norm_num) (by norm_num) h, mul_one]

theorem tiltFactor_sub_one (x : ℝ) : |tiltFactor x - 1| ≤ 4 * x ^ 2 := by
  have hd : (1 : ℝ) ≤ 1 + (1 - 2 * x) ^ 2 := by nlinarith
  rw [show tiltFactor x - 1 = -(4 * x ^ 2) / (1 + (1 - 2 * x) ^ 2) by
    rw [tiltFactor, eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]; ring,
    abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * x ^ 2),
    abs_of_pos (by linarith : (0 : ℝ) < 1 + (1 - 2 * x) ^ 2)]
  exact div_le_self (by positivity) hd

theorem contDiff_slideAmount : ContDiff ℝ ∞ slideAmount :=
  (((contDiff_heightCutoff _ _).comp contDiff_fst).mul
    ((contDiff_heightCutoff _ _).comp (contDiff_fst.comp contDiff_snd))).mul
      ((contDiff_innerAxis.comp (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_snd.comp contDiff_snd))

theorem contDiff_tiltFactor : ContDiff ℝ ∞ tiltFactor :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).div
    (contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).pow 2))
    fun x => by positivity

theorem contDiff_tiltAmount : ContDiff ℝ ∞ tiltAmount :=
  (((contDiff_heightCutoff _ _).comp contDiff_fst).mul
    ((contDiff_heightCutoff _ _).comp (contDiff_fst.comp contDiff_snd))).mul
      (((contDiff_heightCutoff _ _).comp
        ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).mul
          ((((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.div_const _)).mul
            (contDiff_tiltFactor.comp contDiff_fst)).sub (contDiff_snd.comp contDiff_snd)))

theorem contDiff_bendAmount : ContDiff ℝ ∞ bendAmount :=
  (((contDiff_heightCutoff _ _).comp (contDiff_fst.comp contDiff_snd)).mul
    ((contDiff_heightCutoff _ _).comp
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const))).mul
        (((contDiff_heightCutoff _ _).comp contDiff_fst).mul (contDiff_fst.mul
          (((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul
            (contDiff_bendFactor.comp contDiff_fst)).sub contDiff_const)))

theorem contDiff_pushAmount : ContDiff ℝ ∞ pushAmount :=
  (((contDiff_heightCutoff _ _).comp (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_innerPush.comp (contDiff_snd.comp contDiff_snd))).mul
      ((contDiff_heightCutoff _ _).comp contDiff_fst)

/-- The product of two values of cut-offs lies in the unit interval. -/
theorem cut_mul_cut_mem (a b c d s t : ℝ) :
    heightCutoff a b s * heightCutoff c d t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem slideAmount_bounds (p : ℝ × ℝ × ℝ) :
    |slideAmount p| ≤ 2 ∧ 0 < 1 + fderiv ℝ slideAmount p (0, 0, 1) := by
  obtain ⟨h0, h1⟩ := cut_mul_cut_mem (1 / 10) (1 / 4) (1 / 10) (1 / 4) p.1 p.2.1
  constructor
  · rw [slideAmount, abs_mul, abs_of_nonneg h0]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
    rcases le_or_gt (9 / 10) |p.2.2| with h | h
    · rw [innerAxis_of_ge h, sub_self, abs_zero]
      norm_num
    · rw [innerAxis, add_sub_cancel_left, abs_mul]
      have hw : |axisWindow p.2.2| ≤ 1 := by
        have a0 : 0 ≤ smoothStep (-(9 / 10)) (-(1 / 4)) p.2.2 := smoothTransition.nonneg _
        have a1 : smoothStep (-(9 / 10)) (-(1 / 4)) p.2.2 ≤ 1 := smoothTransition.le_one _
        have b0 : 0 ≤ smoothStep (11 / 20) (9 / 10) p.2.2 := smoothTransition.nonneg _
        have b1 : smoothStep (11 / 20) (9 / 10) p.2.2 ≤ 1 := smoothTransition.le_one _
        rw [axisWindow, abs_mul, abs_of_nonneg a0, abs_of_nonneg (sub_nonneg.2 b1)]
        exact mul_le_one₀ a1 (sub_nonneg.2 b1) (by linarith)
      refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ?_
      obtain ⟨h2, h3⟩ := abs_lt.1 h
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h : HasDerivAt (fun z => slideAmount (p.1, p.2.1, z))
        (heightCutoff (1 / 10) (1 / 4) p.1 * heightCutoff (1 / 10) (1 / 4) p.2.1 *
          (deriv innerAxis p.2.2 - 1)) p.2.2 :=
      ((contDiff_innerAxis.differentiable (by simp) p.2.2).hasDerivAt.fun_sub
        (hasDerivAt_id' p.2.2)).const_mul
          (heightCutoff (1 / 10) (1 / 4) p.1 * heightCutoff (1 / 10) (1 / 4) p.2.1)
    rw [fderiv_axis_third (contDiff_slideAmount.differentiable (by simp)) h]
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg h0 (deriv_innerAxis_pos p.2.2).le]
    · rw [h1]
      linarith [deriv_innerAxis_pos p.2.2]

theorem tiltAmount_bounds (p : ℝ × ℝ × ℝ) :
    |tiltAmount p| ≤ 1 ∧ 0 < 1 + fderiv ℝ tiltAmount p (0, 0, 1) := by
  obtain ⟨h0, h1⟩ := cut_mul_cut_mem (1 / 500) (1 / 250) (1 / 500) (1 / 250) p.1 p.2.1
  have hd : fderiv ℝ tiltAmount p (0, 0, 1) =
      heightCutoff (1 / 500) (1 / 250) p.1 * heightCutoff (1 / 500) (1 / 250) p.2.1 *
        (deriv (heightCutoff (1 / 50) (1 / 10)) (p.2.2 - 1 / 2) *
            ((p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2) +
          heightCutoff (1 / 50) (1 / 10) (p.2.2 - 1 / 2) * (1 * tiltFactor p.1 - 1)) :=
    fderiv_axis_third (contDiff_tiltAmount.differentiable (by simp)) <|
      ((((((contDiff_heightCutoff (1 / 50) (1 / 10)).differentiable (by simp)
        (p.2.2 - 1 / 2)).hasDerivAt.comp p.2.2
          ((hasDerivAt_id' p.2.2).sub_const (1 / 2))).congr_deriv
          (mul_one _)).fun_mul ((((hasDerivAt_id' p.2.2).sub_const (p.1 / 10)).mul_const
            (tiltFactor p.1)).fun_sub (hasDerivAt_id' p.2.2))).const_mul
              (heightCutoff (1 / 500) (1 / 250) p.1 * heightCutoff (1 / 500) (1 / 250) p.2.1) :)
  rw [hd]
  rcases le_or_gt (1 / 250) |p.1| with hx | hx
  · rw [tiltAmount, heightCutoff_of_le_abs (by norm_num) (by norm_num) hx]
    norm_num
  rcases le_or_gt (1 / 10) |p.2.2 - 1 / 2| with hz | hz
  · rw [tiltAmount, heightCutoff_of_le_abs (a := 1 / 50) (by norm_num) (by norm_num) hz,
      deriv_heightCutoff_of_le_abs (a := 1 / 50) (by norm_num) (by norm_num) hz]
    norm_num
  have hk : |tiltFactor p.1 - 1| ≤ 1 / 10000 := by
    refine (tiltFactor_sub_one _).trans ?_
    nlinarith [abs_lt.1 hx]
  have hη : |(p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2| ≤ 1 / 1000 := by
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    rw [show (p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2 =
      (p.2.2 - p.1 / 10) * (tiltFactor p.1 - 1) - p.1 / 10 by ring]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hm : heightCutoff (1 / 50) (1 / 10) (p.2.2 - 1 / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hm' : |deriv (heightCutoff (1 / 50) (1 / 10)) (p.2.2 - 1 / 2)| ≤ 42 :=
    ((abs_deriv_heightCutoff_le (show (0 : ℝ) ≤ 1 / 50 by norm_num) (by norm_num) _).1).trans
      (by norm_num)
  constructor
  · rw [tiltAmount, abs_mul, abs_of_nonneg h0, abs_mul, abs_of_nonneg hm.1]
    exact mul_le_one₀ h1 (mul_nonneg hm.1 (abs_nonneg _))
      (mul_le_one₀ hm.2 (abs_nonneg _) (by linarith))
  · have hsum : |deriv (heightCutoff (1 / 50) (1 / 10)) (p.2.2 - 1 / 2) *
        ((p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2) +
          heightCutoff (1 / 50) (1 / 10) (p.2.2 - 1 / 2) * (1 * tiltFactor p.1 - 1)| ≤ 1 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, one_mul, abs_of_nonneg hm.1]
      nlinarith [mul_le_mul hm' hη (abs_nonneg _) (by norm_num),
        mul_le_mul hm.2 hk (abs_nonneg _) zero_le_one]
    obtain ⟨hs1, hs2⟩ := abs_le.1 hsum
    nlinarith

theorem bendAmount_bounds (p : ℝ × ℝ × ℝ) :
    |bendAmount p| ≤ 1 ∧ 0 < 1 + fderiv ℝ bendAmount p (1, 0, 0) := by
  obtain ⟨h0, h1⟩ := cut_mul_cut_mem (1 / 500) (1 / 250) (3 / 250) (1 / 50) p.2.1 (p.2.2 - 1 / 2)
  have hq := (contDiff_bendFactor.differentiable (by simp) p.1).hasDerivAt
  have hd : fderiv ℝ bendAmount p (1, 0, 0) =
      heightCutoff (1 / 500) (1 / 250) p.2.1 * heightCutoff (3 / 250) (1 / 50) (p.2.2 - 1 / 2) *
        (deriv (heightCutoff (1 / 500) (1 / 250)) p.1 *
            (p.1 * (2 * p.2.2 * bendFactor p.1 - 1)) +
          heightCutoff (1 / 500) (1 / 250) p.1 * (1 * (2 * p.2.2 * bendFactor p.1 - 1) +
            p.1 * (2 * p.2.2 * deriv bendFactor p.1))) :=
    fderiv_axis_first (contDiff_bendAmount.differentiable (by simp)) <|
      (((((contDiff_heightCutoff (1 / 500) (1 / 250)).differentiable (by simp)
        p.1).hasDerivAt).fun_mul ((hasDerivAt_id' p.1).fun_mul
          ((hq.const_mul (2 * p.2.2)).sub_const 1))).const_mul
            (heightCutoff (1 / 500) (1 / 250) p.2.1 *
              heightCutoff (3 / 250) (1 / 50) (p.2.2 - 1 / 2)) :)
  rw [hd]
  rcases le_or_gt (1 / 250) |p.1| with hx | hx
  · rw [bendAmount, heightCutoff_of_le_abs (a := 1 / 500) (t := p.1) (by norm_num) (by norm_num) hx,
      deriv_heightCutoff_of_le_abs (by norm_num) (by norm_num) hx]
    norm_num
  rcases le_or_gt (1 / 50) |p.2.2 - 1 / 2| with hz | hz
  · rw [bendAmount, heightCutoff_of_le_abs (a := 3 / 250) (by norm_num) (by norm_num) hz]
    norm_num
  obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hne : (1 : ℝ) - 2 * p.1 ≠ 0 := by linarith
  have hev : bendFactor =ᶠ[𝓝 p.1] fun x => (1 - x) / (1 - 2 * x) :=
    ((continuous_abs.tendsto p.1).eventually (gt_mem_nhds
      (show |p.1| < 1 / 100 by linarith))).mono fun x hx => bendFactor_of_le hx.le
  have hq' : deriv bendFactor p.1 = 1 / (1 - 2 * p.1) ^ 2 := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id' p.1).const_sub 1).div
      (((hasDerivAt_id' p.1).const_mul 2).const_sub 1) hne).deriv.trans (by field_simp; ring)
  have hb : |p.1 / (1 - 2 * p.1)| ≤ 1 / 200 :=
    abs_le.2 ⟨by rw [le_div_iff₀ (by linarith)]; linarith,
      by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have he : |2 * p.2.2 * bendFactor p.1 - 1| ≤ 1 / 20 := by
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    rw [bendFactor_of_le (by linarith [abs_le.2 ⟨hx1.le, hx2.le⟩]),
      show (1 - p.1) / (1 - 2 * p.1) = 1 + p.1 / (1 - 2 * p.1) by
        rw [eq_comm, eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hq2 : |2 * p.2.2 * deriv bendFactor p.1| ≤ 2 := by
    rw [hq', mul_one_div, abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * p.2.2),
      abs_of_pos (by positivity : (0 : ℝ) < (1 - 2 * p.1) ^ 2), div_le_iff₀ (by positivity)]
    nlinarith
  have hc : heightCutoff (1 / 500) (1 / 250) p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hc' : |p.1 * deriv (heightCutoff (1 / 500) (1 / 250)) p.1| ≤ 6 :=
    ((abs_deriv_heightCutoff_le (show (0 : ℝ) ≤ 1 / 500 by norm_num) (by norm_num) _).2).trans
      (by norm_num)
  constructor
  · rw [bendAmount, abs_mul, abs_of_nonneg h0, abs_mul, abs_of_nonneg hc.1, abs_mul]
    exact mul_le_one₀ h1 (mul_nonneg hc.1 (by positivity)) (mul_le_one₀ hc.2 (by positivity)
      (mul_le_one₀ (by linarith [abs_le.2 ⟨hx1.le, hx2.le⟩]) (abs_nonneg _) (by linarith)))
  · have hsum : |deriv (heightCutoff (1 / 500) (1 / 250)) p.1 *
        (p.1 * (2 * p.2.2 * bendFactor p.1 - 1)) +
          heightCutoff (1 / 500) (1 / 250) p.1 * (1 * (2 * p.2.2 * bendFactor p.1 - 1) +
            p.1 * (2 * p.2.2 * deriv bendFactor p.1))| ≤ 1 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [← mul_assoc, mul_comm (deriv (heightCutoff (1 / 500) (1 / 250)) p.1) p.1, abs_mul,
        abs_mul (heightCutoff (1 / 500) (1 / 250) p.1), abs_of_nonneg hc.1, one_mul]
      have h3 := (abs_add_le (2 * p.2.2 * bendFactor p.1 - 1)
        (p.1 * (2 * p.2.2 * deriv bendFactor p.1))).trans (add_le_add he
          ((abs_mul _ _).le.trans (mul_le_mul hx.le hq2 (abs_nonneg _) (by norm_num))))
      nlinarith [mul_le_mul hc' he (abs_nonneg _) (by norm_num),
        mul_le_mul hc.2 h3 (abs_nonneg _) zero_le_one]
    obtain ⟨hs1, hs2⟩ := abs_le.1 hsum
    nlinarith

theorem pushAmount_bounds (p : ℝ × ℝ × ℝ) :
    |pushAmount p| ≤ 1 ∧ 0 < 1 + fderiv ℝ pushAmount p (1, 0, 0) := by
  obtain ⟨hp0, hp1⟩ := innerPush_mem p.2.2
  have hy : heightCutoff 0 (1 / 2) p.2.1 * innerPush p.2.2 ∈ Icc (0 : ℝ) (3 / 50) :=
    ⟨mul_nonneg (smoothTransition.nonneg _) hp0,
      (mul_le_of_le_one_left hp0 (smoothTransition.le_one _)).trans hp1⟩
  constructor
  · rw [pushAmount, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_one₀ (hy.2.trans (by norm_num)) (abs_nonneg _)
      ((abs_of_nonneg (smoothTransition.nonneg _)).le.trans (smoothTransition.le_one _))
  · have h : HasDerivAt (fun x => pushAmount (x, p.2.1, p.2.2))
        (heightCutoff 0 (1 / 2) p.2.1 * innerPush p.2.2 * deriv (heightCutoff 0 (1 / 2)) p.1) p.1 :=
      ((contDiff_heightCutoff 0 (1 / 2)).differentiable (by simp) p.1).hasDerivAt.const_mul
        (heightCutoff 0 (1 / 2) p.2.1 * innerPush p.2.2)
    rw [fderiv_axis_first (contDiff_pushAmount.differentiable (by simp)) h]
    have hd : |deriv (heightCutoff 0 (1 / 2)) p.1| ≤ 8 :=
      ((abs_deriv_heightCutoff_le (le_refl (0 : ℝ)) (by norm_num) _).1).trans (by norm_num)
    obtain ⟨hd1, hd2⟩ := abs_le.1 hd
    nlinarith [hy.1, hy.2]

/-- A cut-off that does not vanish keeps its argument small. -/
theorem abs_lt_of_heightCutoff_ne {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : heightCutoff a b t ≠ 0) : t ^ 2 < b ^ 2 := by
  by_contra h'
  exact h (heightCutoff_of_le_abs ha hab (by nlinarith [sq_abs t, abs_nonneg t]))

/-- The four shears fix the points near the sphere and outside it. -/
theorem amounts_eq_zero {p : ℝ × ℝ × ℝ}
    (h : (49 / 50 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :
    slideAmount p = 0 ∧ tiltAmount p = 0 ∧ bendAmount p = 0 ∧ pushAmount p = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hne
  · obtain ⟨⟨hx, hy⟩, hz⟩ : (heightCutoff (1 / 10) (1 / 4) p.1 ≠ 0 ∧
        heightCutoff (1 / 10) (1 / 4) p.2.1 ≠ 0) ∧ innerAxis p.2.2 - p.2.2 ≠ 0 := by
      simpa [slideAmount, mul_ne_zero_iff] using hne
    have hz' : |p.2.2| < 9 / 10 := by
      by_contra h'
      exact hz (by rw [innerAxis_of_ge (not_lt.1 h'), sub_self])
    nlinarith [abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hx,
      abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hy, abs_lt.1 hz']
  · obtain ⟨⟨hx, hy⟩, hz, -⟩ : (heightCutoff (1 / 500) (1 / 250) p.1 ≠ 0 ∧
        heightCutoff (1 / 500) (1 / 250) p.2.1 ≠ 0) ∧
        heightCutoff (1 / 50) (1 / 10) (p.2.2 - 1 / 2) ≠ 0 ∧
        (p.2.2 - p.1 / 10) * tiltFactor p.1 - p.2.2 ≠ 0 := by
      simpa [tiltAmount, mul_ne_zero_iff] using hne
    nlinarith [abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hx,
      abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hy,
      abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hz]
  · obtain ⟨⟨hy, hz⟩, hx, -⟩ : (heightCutoff (1 / 500) (1 / 250) p.2.1 ≠ 0 ∧
        heightCutoff (3 / 250) (1 / 50) (p.2.2 - 1 / 2) ≠ 0) ∧
        heightCutoff (1 / 500) (1 / 250) p.1 ≠ 0 ∧
        p.1 * (2 * p.2.2 * bendFactor p.1 - 1) ≠ 0 := by
      rw [bendAmount] at hne
      exact ⟨⟨fun e => hne (by rw [e]; simp), fun e => hne (by rw [e]; simp)⟩,
        fun e => hne (by rw [e]; simp), fun e => hne (by rw [e]; simp)⟩
    nlinarith [abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hx,
      abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hy,
      abs_lt_of_heightCutoff_ne (by norm_num) (by norm_num) hz]
  · obtain ⟨⟨hy, hz⟩, hx⟩ : (heightCutoff 0 (1 / 2) p.2.1 ≠ 0 ∧ innerPush p.2.2 ≠ 0) ∧
        heightCutoff 0 (1 / 2) p.1 ≠ 0 := by
      simpa [pushAmount, mul_ne_zero_iff] using hne
    have hz' : p.2.2 ^ 2 < 9 / 40 := by
      by_contra h'
      exact hz (innerPush_of_ge (not_lt.1 h'))
    nlinarith [abs_lt_of_heightCutoff_ne le_rfl (by norm_num) hx,
      abs_lt_of_heightCutoff_ne le_rfl (by norm_num) hy]

/-- The shears leave the second axis alone along the diameter. -/
theorem fderiv_amounts_second (z : ℝ) :
    fderiv ℝ slideAmount (0, 0, z) (0, 1, 0) = 0 ∧ fderiv ℝ tiltAmount (0, 0, z) (0, 1, 0) = 0 ∧
      fderiv ℝ bendAmount (0, 0, z) (0, 1, 0) = 0 ∧
        fderiv ℝ pushAmount (0, 0, z) (0, 1, 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : HasDerivAt (fun y => slideAmount (0, y, z))
        (heightCutoff (1 / 10) (1 / 4) 0 * deriv (heightCutoff (1 / 10) (1 / 4)) 0 *
          (innerAxis z - z)) 0 :=
      ((((contDiff_heightCutoff (1 / 10) (1 / 4)).differentiable (by simp)
        (0 : ℝ)).hasDerivAt).const_mul (heightCutoff (1 / 10) (1 / 4) 0)).mul_const
          (innerAxis z - z)
    rw [deriv_heightCutoff_zero, mul_zero, zero_mul] at h
    exact fderiv_axis_second (contDiff_slideAmount.differentiable (by simp)) h
  · refine fderiv_axis_second (contDiff_tiltAmount.differentiable (by simp))
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun y => ?_))
    norm_num [tiltAmount, tiltFactor]
  · refine fderiv_axis_second (contDiff_bendAmount.differentiable (by simp))
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun y => ?_))
    simp [bendAmount]
  · have h : HasDerivAt (fun y => pushAmount (0, y, z))
        (deriv (heightCutoff 0 (1 / 2)) 0 * innerPush z * heightCutoff 0 (1 / 2) 0) 0 :=
      ((((contDiff_heightCutoff 0 (1 / 2)).differentiable (by simp)
        (0 : ℝ)).hasDerivAt).mul_const (innerPush z)).mul_const (heightCutoff 0 (1 / 2) 0)
    rw [deriv_heightCutoff_zero, zero_mul, zero_mul] at h
    exact fderiv_axis_second (contDiff_pushAmount.differentiable (by simp)) h

/-- **The motion of the ball**: the identity near the sphere and outside, it carries the diameter
to the pushed diameter, keeps the second axis along it and carries a narrow strip at the middle
of the diameter onto the coupon. -/
theorem exists_innerMotion :
    ∃ (G : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (g : ℝ → ℝ),
      ∃ δ ∈ Ioo (0 : ℝ) 1,
      (∀ p, 0 < det3 (fderiv ℝ G p (1, 0, 0)) (fderiv ℝ G p (0, 1, 0))
        (fderiv ℝ G p (0, 0, 1))) ∧
      (∀ p : ℝ × ℝ × ℝ, (49 / 50 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → G p = p) ∧
      (ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧ (∀ z, 49 / 50 ≤ |z| → g z = z) ∧
        g (-(1 / 4)) = 49 / 100 ∧ g (1 / 4) = 51 / 100) ∧
      (∀ z, G (0, 0, z) = (innerPush (g z), 0, g z)) ∧
      (∀ z, fderiv ℝ G (0, 0, z) (0, 1, 0) = ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ∧
      ∀ q ∈ RibbonGraphB.unitSquare, G (δ * (q.1 - 1 / 2), 0, 1 / 4 * (1 - 2 * q.2)) =
        innerRay (δ * (q.1 - 1 / 2)) ((1 - 2 * q.2) / 100) := by
  obtain ⟨φS, hS, hS', pS⟩ := exists_shear contDiff_slideAmount (0, 0, 1)
    (fun p => (slideAmount_bounds p).2) fun p => (slideAmount_bounds p).1
  obtain ⟨φT, hT, hT', pT⟩ := exists_shear contDiff_tiltAmount (0, 0, 1)
    (fun p => (tiltAmount_bounds p).2) fun p => (tiltAmount_bounds p).1
  obtain ⟨φB, hB, hB', pB⟩ := exists_shear contDiff_bendAmount (1, 0, 0)
    (fun p => (bendAmount_bounds p).2) fun p => (bendAmount_bounds p).1
  obtain ⟨φP, hP, hP', pP⟩ := exists_shear contDiff_pushAmount (1, 0, 0)
    (fun p => (pushAmount_bounds p).2) fun p => (pushAmount_bounds p).1
  have dS : Differentiable ℝ φS := φS.contMDiff.contDiff.differentiable (by simp)
  have dT : Differentiable ℝ φT := φT.contMDiff.contDiff.differentiable (by simp)
  have dB : Differentiable ℝ φB := φB.contMDiff.contDiff.differentiable (by simp)
  have dP : Differentiable ℝ φP := φP.contMDiff.contDiff.differentiable (by simp)
  set G := ((φS.trans φT).trans φB).trans φP with hG
  have hGc : (⇑G) = φP ∘ φB ∘ φT ∘ φS := rfl
  have aS : ∀ z, φS (0, 0, z) = (0, 0, innerAxis z) := fun z => by
    rw [hS, slideAmount, heightCutoff_of_abs_le (by norm_num) (by norm_num)
      (show |(0 : ℝ)| ≤ 1 / 10 by norm_num)]
    ext <;> simp
  have aT : ∀ z, φT (0, 0, z) = (0, 0, z) := fun z => by
    rw [hT, show tiltAmount (0, 0, z) = 0 by norm_num [tiltAmount, tiltFactor], zero_smul, add_zero]
  have aB : ∀ z, φB (0, 0, z) = (0, 0, z) := fun z => by
    rw [hB, show bendAmount (0, 0, z) = 0 by simp [bendAmount], zero_smul, add_zero]
  refine ⟨G, innerAxis, 1 / 1000, ⟨by norm_num, by norm_num⟩, fun p => ?_, fun p hp => ?_,
    ⟨contDiff_innerAxis, deriv_innerAxis_pos,
      fun z hz => innerAxis_of_ge (le_trans (by norm_num) hz),
      by rw [innerAxis_of_le (by norm_num)]; norm_num,
      by rw [innerAxis_of_le (by norm_num)]; norm_num⟩, fun z => ?_, fun z => ?_, fun q hq => ?_⟩
  · rw [hGc]
    exact det3_fderiv_comp_pos dP (dB.comp (dT.comp dS)) pP
      (det3_fderiv_comp_pos dB (dT.comp dS) pB (det3_fderiv_comp_pos dT dS pT pS)) p
  · obtain ⟨z1, z2, z3, z4⟩ := amounts_eq_zero hp
    show φP (φB (φT (φS p))) = p
    rw [hS, z1, zero_smul, add_zero, hT, z2, zero_smul, add_zero, hB, z3, zero_smul, add_zero,
      hP, z4, zero_smul, add_zero]
  · show φP (φB (φT (φS (0, 0, z)))) = _
    rw [aS, aT, aB, hP, pushAmount, heightCutoff_of_abs_le le_rfl (by norm_num)
      (show |(0 : ℝ)| ≤ 0 by norm_num)]
    ext <;> simp
  · rw [hGc, fderiv_comp _ (dP _) ((dB.comp (dT.comp dS)) _),
      fderiv_comp _ (dB _) ((dT.comp dS) _), fderiv_comp _ (dT _) (dS _)]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [hS', (fderiv_amounts_second z).1, zero_smul, add_zero, aS, hT',
      (fderiv_amounts_second _).2.1, zero_smul, add_zero, aT, hB',
      (fderiv_amounts_second _).2.2.1, zero_smul, add_zero, aB, hP',
      (fderiv_amounts_second _).2.2.2, zero_smul, add_zero]
  · obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
    set x := 1 / 1000 * (q.1 - 1 / 2) with hxdef
    set z := 1 / 4 * (1 - 2 * q.2) with hzdef
    have hx : |x| ≤ 1 / 2000 := abs_le.2 ⟨by rw [hxdef]; linarith, by rw [hxdef]; linarith⟩
    have hz : |z| ≤ 1 / 4 := abs_le.2 ⟨by rw [hzdef]; linarith, by rw [hzdef]; linarith⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    have hk : |tiltFactor x - 1| ≤ 1 / 1000000 :=
      (tiltFactor_sub_one x).trans (by nlinarith)
    obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    have h1 : φS (x, 0, z) = (x, 0, 1 / 2 + z / 25) := by
      rw [hS, slideAmount, heightCutoff_of_abs_le (by norm_num) (by norm_num)
        (hx.trans (by norm_num)), heightCutoff_of_abs_le (by norm_num) (by norm_num)
        (show |(0 : ℝ)| ≤ 1 / 10 by norm_num), innerAxis_of_le hz]
      ext <;> simp
    set Z := (1 / 2 + z / 25 - x / 10) * tiltFactor x with hZdef
    have h2 : φT (x, 0, 1 / 2 + z / 25) = (x, 0, Z) := by
      rw [hT, tiltAmount, heightCutoff_of_abs_le (by norm_num) (by norm_num)
        (hx.trans (by norm_num)), heightCutoff_of_abs_le (by norm_num) (by norm_num)
        (show |(0 : ℝ)| ≤ 1 / 500 by norm_num), heightCutoff_of_abs_le (by norm_num) (by norm_num)
        (show |1 / 2 + z / 25 - 1 / 2| ≤ 1 / 50 from abs_le.2 ⟨by linarith, by linarith⟩)]
      ext <;> simp [hZdef]
    have hZ : |Z - 1 / 2| ≤ 3 / 250 := abs_le.2 ⟨by rw [hZdef]; nlinarith, by rw [hZdef]; nlinarith⟩
    have h3 : φB (x, 0, Z) = (2 * x * Z * ((1 - x) / (1 - 2 * x)), 0, Z) := by
      rw [hB, bendAmount, heightCutoff_of_abs_le (by norm_num) (by norm_num) hZ,
        heightCutoff_of_abs_le (by norm_num) (by norm_num) (show |(0 : ℝ)| ≤ 1 / 500 by norm_num),
        heightCutoff_of_abs_le (by norm_num) (by norm_num) (hx.trans (by norm_num)),
        bendFactor_of_le (hx.trans (by norm_num))]
      ext <;> simp
      ring
    have h4 : innerPush Z = 0 := innerPush_of_ge (by nlinarith [abs_le.1 hZ])
    show φP (φB (φT (φS (x, 0, z)))) = _
    rw [h1, h2, h3, hP, pushAmount, h4, mul_zero, zero_mul, zero_smul, add_zero,
      show (1 - 2 * q.2) / 100 = z / 25 by rw [hzdef]; ring, hZdef]
    have hw : (0 : ℝ) < 1 - 2 * x := by linarith
    have hd : (0 : ℝ) < 1 + (1 - 2 * x) ^ 2 := by positivity
    ext <;> simp only [innerRay, planeSpace, tiltFactor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      <;> field_simp <;> ring

end DefectTQFT.FRS.SphereSketch

end
