/-
A function on the coordinate disc of the neck with eight negative zeros.
-/
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Eight negative zeros in the neck

A function without zeros on the disc of radius four is changed inside the disc of radius three
so that it is `z ^ 8` on the unit disc: on the way it gets, on the circle of radius `√(3/2)`,
eight simple zeros, all negative.  This is how a section of the fourth power of the tangent
bundle of a surface passes through the neck of a connected sum to a torus with a constant one.

## Main definitions

* `FloerAnalysis.Stab.neckBlend`: the changed function.
* `FloerAnalysis.Stab.neckZeros`: its zeros off the origin.

## Main results

* `FloerAnalysis.Stab.exists_hasFDerivAt_neckBlend`: the zeros are simple and negative.
-/

noncomputable section

open Set Filter Metric Complex HeegaardFloer.ModelDisk
open scoped Topology ComplexConjugate

namespace FloerAnalysis.Stab

/-- A real number cut down to the unit interval. -/
def cutUnit (t : ℝ) : ℝ :=
  max 0 (min 1 t)

/-- The function `z ^ 8` on the unit disc, one outside the disc of radius `√2`, affine in
`‖z‖ ^ 2` between. -/
def neckFactor (z : ℂ) : ℂ :=
  cutUnit (2 - normSq z) * (z ^ 8 / (max (normSq z) 1 : ℝ) ^ 4) +
    (1 - cutUnit (2 - normSq z) : ℝ) * (min (normSq z) 1 : ℝ) ^ 4

/-- The function `g` outside the disc of radius three, carried to `z ^ 8` on the unit disc. -/
def neckBlend (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g (cutUnit (normSq z - 8) * z) * Complex.exp ((1 - cutUnit (normSq z - 6) : ℝ) * -log (g 0)) *
    neckFactor z

/-- The zeros in the neck: the eighth roots of `-(3 / 2) ^ 4`. -/
def neckZeros : Finset ℂ :=
  (Polynomial.nthRoots 8 (-(81 / 16) : ℂ)).toFinset

/-- A number at most zero is cut to zero. -/
theorem cutUnit_of_nonpos {t : ℝ} (h : t ≤ 0) : cutUnit t = 0 := by
  rw [cutUnit, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- A number at least one is cut to one. -/
theorem cutUnit_of_one_le {t : ℝ} (h : 1 ≤ t) : cutUnit t = 1 := by
  rw [cutUnit, min_eq_left h, max_eq_right zero_le_one]

/-- A number in the unit interval is kept. -/
theorem cutUnit_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : cutUnit t = t := by
  rw [cutUnit, min_eq_right h1, max_eq_right h0]

/-- The values lie in the unit interval. -/
theorem cutUnit_mem (t : ℝ) : cutUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Cutting down is continuous. -/
theorem continuous_cutUnit : Continuous cutUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Between the two radii the factor is the affine combination. -/
theorem neckFactor_of_mem {z : ℂ} (h1 : 1 ≤ normSq z) (h2 : normSq z ≤ 2) :
    neckFactor z = (2 - normSq z : ℝ) * (z ^ 8 / (normSq z : ℂ) ^ 4) + (normSq z - 1 : ℝ) := by
  rw [neckFactor, cutUnit_of_mem (by linarith) (by linarith), max_eq_left h1, min_eq_right h1]
  push_cast
  ring

/-- On the unit disc the factor is `z ^ 8`. -/
theorem neckFactor_of_le {z : ℂ} (h : normSq z ≤ 1) : neckFactor z = z ^ 8 := by
  rw [neckFactor, cutUnit_of_one_le (by linarith), max_eq_right h]
  simp

/-- Outside the disc of radius `√2` the factor is one. -/
theorem neckFactor_of_two_le {z : ℂ} (h : 2 ≤ normSq z) : neckFactor z = 1 := by
  rw [neckFactor, cutUnit_of_nonpos (by linarith), min_eq_right (by linarith)]
  simp

/-- A zero in the neck lies on the circle of radius `√(3/2)`. -/
theorem normSq_of_mem_neckZeros {z : ℂ} (h : z ∈ neckZeros) :
    normSq z = 3 / 2 ∧ z ^ 8 = -(81 / 16) := by
  rw [neckZeros, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)] at h
  refine ⟨?_, h⟩
  have h4 : normSq z ^ 4 * normSq z ^ 4 = (3 / 2 : ℝ) ^ 4 * (3 / 2) ^ 4 := by
    rw [← pow_add, ← map_pow, h, normSq_neg]
    norm_num [normSq_div]
  have h5 := mul_self_inj (pow_nonneg (normSq_nonneg z) 4) (by positivity) |>.1 h4
  exact (pow_left_inj₀ (normSq_nonneg z) (by norm_num) (by norm_num)).1 h5

/-- There are eight zeros in the neck. -/
theorem card_neckZeros : neckZeros.card = 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  rw [neckZeros, Multiset.toFinset_card_of_nodup (h.nthRoots_nodup (by norm_num)),
    h.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq _ (by norm_num))]

/-- Away from the origin the factor vanishes only at the zeros in the neck. -/
theorem neckFactor_eq_zero_iff {z : ℂ} (hz : z ≠ 0) : neckFactor z = 0 ↔ z ∈ neckZeros := by
  constructor
  · intro h
    rcases le_or_gt (normSq z) 1 with h1 | h1
    · rw [neckFactor_of_le h1] at h
      exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hz
    rcases le_or_gt 2 (normSq z) with h2 | h2
    · rw [neckFactor_of_two_le h2] at h
      exact absurd h one_ne_zero
    rw [neckFactor_of_mem h1.le h2.le] at h
    have hρ : (normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have e : ((2 - normSq z : ℝ) : ℂ) * (z ^ 8 / (normSq z : ℂ) ^ 4) =
        ((1 - normSq z : ℝ) : ℂ) := by
      push_cast at h ⊢
      linear_combination h
    have hn := congrArg (fun v : ℂ => ‖v‖) e
    have hu : ‖z ^ 8 / (normSq z : ℂ) ^ 4‖ = 1 := by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg z),
        normSq_eq_norm_sq, ← pow_mul, div_self (pow_ne_zero _ (norm_ne_zero_iff.2 hz))]
    simp only [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2 - normSq z by linarith),
      abs_of_neg (show 1 - normSq z < 0 by linarith)] at hn
    have hval : normSq z = 3 / 2 := by linarith
    rw [hval] at e
    norm_num at e
    rw [neckZeros, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    linear_combination (81 / 8 : ℂ) * e
  · intro h
    obtain ⟨h1, h2⟩ := normSq_of_mem_neckZeros h
    rw [neckFactor_of_mem (by linarith) (by linarith), h1, h2]
    norm_num

/-- The changed function is `g` outside the disc of radius three. -/
theorem neckBlend_of_nine_le (g : ℂ → ℂ) {z : ℂ} (h : 9 ≤ normSq z) : neckBlend g z = g z := by
  rw [neckBlend, cutUnit_of_one_le (by linarith), cutUnit_of_one_le (by linarith),
    neckFactor_of_two_le (by linarith)]
  simp

/-- On the disc of radius `√6` the changed function is the factor. -/
theorem neckBlend_of_le_six {g : ℂ → ℂ} (hg : g 0 ≠ 0) {z : ℂ} (h : normSq z ≤ 6) :
    neckBlend g z = neckFactor z := by
  rw [neckBlend, cutUnit_of_nonpos (by linarith), cutUnit_of_nonpos (by linarith)]
  simp [Complex.exp_neg, exp_log hg, hg]

/-- The factor is continuous. -/
theorem continuous_neckFactor : Continuous neckFactor := by
  have hρ : Continuous fun z : ℂ => normSq z := continuous_normSq
  have h1 : Continuous fun z : ℂ => cutUnit (2 - normSq z) :=
    continuous_cutUnit.comp (continuous_const.sub hρ)
  refine ((continuous_ofReal.comp h1).mul ((continuous_id.pow 8).div
    ((continuous_ofReal.comp (hρ.max continuous_const)).pow 4) fun z => ?_)).add
    ((continuous_ofReal.comp (continuous_const.sub h1)).mul
      ((continuous_ofReal.comp (hρ.min continuous_const)).pow 4))
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.2
    (lt_of_lt_of_le one_pos (le_max_right _ _)).ne')

/-- Shrinking keeps a point in the disc. -/
theorem cutUnit_mul_mem_ball {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (t : ℝ) :
    (cutUnit t : ℂ) * z ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutUnit_mem t).1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) (cutUnit_mem t).2) hz

variable {g : ℂ → ℂ} {R : ℝ}

/-- The changed function is continuous. -/
theorem continuousOn_neckBlend (hg : ContinuousOn g (ball 0 R)) :
    ContinuousOn (neckBlend g) (ball 0 R) := by
  refine ((hg.comp (Continuous.continuousOn ?_) fun z hz => cutUnit_mul_mem_ball hz _).mul
    (Continuous.continuousOn ?_)).mul continuous_neckFactor.continuousOn
  · exact (continuous_ofReal.comp (continuous_cutUnit.comp
      (continuous_normSq.sub continuous_const))).mul continuous_id
  · exact Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_const.sub
      (continuous_cutUnit.comp (continuous_normSq.sub continuous_const)))).mul continuous_const)

/-- The changed function vanishes only at the origin and at the zeros in the neck. -/
theorem neckBlend_eq_zero_iff (hg : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) (hz0 : z ≠ 0) : neckBlend g z = 0 ↔ z ∈ neckZeros := by
  rw [neckBlend, mul_eq_zero, mul_eq_zero, neckFactor_eq_zero_iff hz0]
  simp [hg _ (cutUnit_mul_mem_ball hz _), Complex.exp_ne_zero]

/-- **The zeros in the neck are simple and negative.** -/
theorem exists_hasFDerivAt_neckBlend (hg : g 0 ≠ 0) {w : ℂ} (hw : w ∈ neckZeros) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (neckBlend g) L w ∧ L.det < 0 := by
  obtain ⟨hρ, h8⟩ := normSq_of_mem_neckZeros hw
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hρ; norm_num at hρ
  have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw0
  set L : ℂ →L[ℝ] ℂ := w⁻¹ • ContinuousLinearMap.id ℝ ℂ +
    (5 / conj w) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hLdef
  refine ⟨L, ?_, ?_⟩
  · have hev : ∀ᶠ z in 𝓝 w, 1 ≤ normSq z ∧ normSq z ≤ 2 :=
      (continuous_normSq.continuousAt.eventually (Icc_mem_nhds (by rw [hρ]; norm_num)
        (by rw [hρ]; norm_num))).mono fun z h => h
    have hP : HasFDerivAt (fun z : ℂ => z * conj z)
        (w • (Complex.conjCLE : ℂ →L[ℝ] ℂ) + conj w • ContinuousLinearMap.id ℝ ℂ) w :=
      (hasFDerivAt_id w).mul (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have hPw : w * conj w = 3 / 2 := by
      rw [Complex.mul_conj, hρ]
      norm_num
    have h88 : HasFDerivAt (fun z : ℂ => z ^ 8) ((8 * w ^ 7) • ContinuousLinearMap.id ℝ ℂ) w := by
      refine (hasFDerivAt_id w).pow 8 |>.congr_fderiv ?_
      ext
      simp
    have hinv : HasFDerivAt (fun z : ℂ => ((z * conj z) ^ 4)⁻¹) _ w :=
      (hasDerivAt_inv (pow_ne_zero 4 (by rw [hPw]; norm_num))).comp_hasFDerivAt w (hP.pow 4)
    have hF := (((hasFDerivAt_const (2 : ℂ) w).sub hP).mul (h88.mul hinv)).add
      (hP.sub (hasFDerivAt_const (1 : ℂ) w))
    refine (hF.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hev] with z hz
      rw [neckBlend_of_le_six hg (by linarith), neckFactor_of_mem hz.1 hz.2]
      simp [← Complex.mul_conj, div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [hLdef, hPw, h8]
      field_simp
      linear_combination (12960 * (conj w * v + w * conj v)) * hPw + (3072 * conj w * v) * h8
  · have h1 : clmHol L = w⁻¹ := by
      simp [clmHol, hLdef]
      ring_nf
      simp [Complex.I_sq]
      ring
    have h2 : clmAnti L = 5 / conj w := by
      simp [clmAnti, hLdef]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [clm_det, h1, h2, map_div₀, map_inv₀, normSq_conj, hρ]
    norm_num

end FloerAnalysis.Stab
