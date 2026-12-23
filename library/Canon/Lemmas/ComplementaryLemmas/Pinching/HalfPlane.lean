/-
Reflections in disjoint geodesics of the hyperbolic plane, and the area of their chamber.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Mirrors
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Geodesics of the upper half-plane and their reflections

An oriented geodesic of the upper half-plane is given by real numbers with `b² - a d = 1`. Its
height function is `(a |z|² + 2 b Re z + d) / (2 Im z)`, and the reflection in it is the element of
`PGL(2, ℝ)` of the matrix `(-b, -d; a, b)`.

## Main definitions and results

* `Pinching.Geodesic`, `Pinching.Geodesic.height`, `Pinching.Geodesic.refl`.
* `Pinching.Geodesic.mirrors`: pairwise disjoint geodesics with a common point on their
  positive sides.
* `Pinching.isFundamentalDomain_openChamber`.
-/

open Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- An oriented geodesic of the upper half-plane, by the coefficients of its height function. -/
structure Geodesic where
  /-- The coefficient of `|z|²`. -/
  a : ℝ
  /-- Half the coefficient of the real part. -/
  b : ℝ
  /-- The constant coefficient. -/
  d : ℝ
  /-- The coefficients are normalised. -/
  normal : b ^ 2 - a * d = 1

namespace Geodesic

variable (u v : Geodesic) (z w : ℍ)

/-- The hyperbolic sine of the signed distance from the geodesic. -/
def height : ℝ := (u.a * (z.re ^ 2 + z.im ^ 2) + 2 * u.b * z.re + u.d) / (2 * z.im)

/-- The reflection in the geodesic. -/
def refl : PGL(2, ℝ) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![-u.b, -u.d; u.a, u.b] (by
    rw [det_fin_two_of, show -u.b * u.b - -u.d * u.a = -1 by linear_combination -u.normal]
    norm_num))

/-- The hyperbolic cosine of the distance between two geodesics on the positive sides of each
other. -/
def slope : ℝ := (u.a * v.d + v.a * u.d) / 2 - u.b * v.b

/-- The denominator in the formulas for a reflection. -/
theorem one_add_eq : 1 + 2 * u.a * (z.im * u.height z) =
    (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 := by
  have hz := z.im_pos.ne'
  rw [height]
  field_simp
  linear_combination -u.normal

/-- The denominator in the formulas for a reflection is positive. -/
theorem one_add_pos : 0 < 1 + 2 * u.a * (z.im * u.height z) := by
  rw [one_add_eq]
  rcases eq_or_ne u.a 0 with ha | ha
  · have := u.normal
    rw [ha] at this ⊢
    nlinarith
  · have : 0 < (u.a * z.im) ^ 2 := pow_two_pos_of_ne_zero (mul_ne_zero ha z.im_pos.ne')
    positivity

/-- The reflected point, as a complex number. -/
theorem refl_smul_coe : ((u.refl • z : ℍ) : ℂ) =
    (starRingEnd ℂ) ((-u.b * z - u.d) / (u.a * z + u.b)) := by
  rw [refl, pglMk_smul, coe_smul]
  have : ¬ (0 : ℝ) < -(u.b * u.b) + u.d * u.a := by nlinarith [u.normal]
  simp [σ, num, denom, GeneralLinearGroup.mkOfDetNeZero, det_fin_two, this, sub_eq_add_neg]

/-- The denominator of the reflected point does not vanish. -/
theorem normSq_denom : (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 ≠ 0 := by
  rw [← one_add_eq]
  exact (u.one_add_pos z).ne'

/-- The imaginary part of the reflected point. -/
theorem refl_im : (u.refl • z).im = z.im / (1 + 2 * u.a * (z.im * u.height z)) := by
  have h := congrArg Complex.im (u.refl_smul_coe z)
  have h0 := u.normSq_denom z
  rw [coe_im] at h
  rw [h, one_add_eq]
  simp only [Complex.conj_im, Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, coe_re, coe_im]
  have e : (u.a * z.re - 0 * z.im + u.b) * (u.a * z.re - 0 * z.im + u.b) +
      (u.a * z.im + 0 * z.re + 0) * (u.a * z.im + 0 * z.re + 0) =
      (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 := by ring
  rw [e]
  generalize (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 = N at h0
  field_simp
  linear_combination z.im * u.normal

/-- The real part of the reflected point. -/
theorem refl_re : (u.refl • z).re =
    (z.re - 2 * u.b * (z.im * u.height z)) / (1 + 2 * u.a * (z.im * u.height z)) := by
  have h := congrArg Complex.re (u.refl_smul_coe z)
  have h0 := u.normSq_denom z
  have hz := z.im_pos.ne'
  rw [coe_re] at h
  rw [h, one_add_eq, height]
  simp only [Complex.conj_re, Complex.div_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, coe_re, coe_im]
  have e : (u.a * z.re - 0 * z.im + u.b) * (u.a * z.re - 0 * z.im + u.b) +
      (u.a * z.im + 0 * z.re + 0) * (u.a * z.im + 0 * z.re + 0) =
      (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 := by ring
  rw [e]
  generalize (u.a * z.re + u.b) ^ 2 + (u.a * z.im) ^ 2 = N at h0
  field_simp
  linear_combination z.re * u.normal

/-- The square of the absolute value of the reflected point. -/
theorem refl_sq : (u.refl • z).re ^ 2 + (u.refl • z).im ^ 2 =
    (z.re ^ 2 + z.im ^ 2 + 2 * u.d * (z.im * u.height z)) /
      (1 + 2 * u.a * (z.im * u.height z)) := by
  have h0 := (u.one_add_pos z).ne'
  have ht : 2 * (z.im * u.height z) = u.a * (z.re ^ 2 + z.im ^ 2) + 2 * u.b * z.re + u.d := by
    have hz := z.im_pos.ne'
    rw [height]
    field_simp
  rw [refl_re, refl_im]
  generalize z.im * u.height z = t at h0 ht
  generalize hN : 1 + 2 * u.a * t = N at h0
  field_simp
  linear_combination 4 * t ^ 2 * u.normal + 2 * t * ht + (z.re ^ 2 + z.im ^ 2 + 2 * u.d * t) * hN

/-- **The reflection formula** for the height over another geodesic. -/
theorem height_refl : v.height (u.refl • z) = v.height z + 2 * u.slope v * u.height z := by
  have h0 := (u.one_add_pos z).ne'
  have hz := z.im_pos.ne'
  obtain ⟨t, ht⟩ : ∃ t, t = z.im * u.height z := ⟨_, rfl⟩
  have ht' : u.height z = t / z.im := by rw [ht, mul_div_cancel_left₀ _ hz]
  rw [height, refl_sq, refl_re, refl_im, ← ht, ht', slope, height]
  rw [← ht] at h0
  generalize hN : 1 + 2 * u.a * t = N at h0 ⊢
  field_simp
  linear_combination -v.d * hN

/-- The hyperbolic cosine of the distance, by the coordinates of the points. -/
theorem cosh_dist_eq : Real.cosh (dist z w) =
    (z.re ^ 2 + z.im ^ 2 - 2 * z.re * w.re + (w.re ^ 2 + w.im ^ 2)) / (2 * z.im * w.im) := by
  rw [cosh_dist']
  ring

/-- The hyperbolic cosine of the distance from a reflected point. -/
theorem cosh_dist_refl : Real.cosh (dist (u.refl • z) w) =
    Real.cosh (dist z w) + 2 * u.height z * u.height w := by
  have h0 := (u.one_add_pos z).ne'
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  obtain ⟨t, ht⟩ : ∃ t, t = z.im * u.height z := ⟨_, rfl⟩
  have ht' : u.height z = t / z.im := by rw [ht, mul_div_cancel_left₀ _ hz]
  rw [cosh_dist_eq, cosh_dist_eq, refl_sq, refl_re, refl_im, ← ht, ht', height]
  rw [← ht] at h0
  generalize hN : 1 + 2 * u.a * t = N at h0 ⊢
  field_simp
  linear_combination -(w.re ^ 2 + w.im ^ 2) * hN

/-- A reflection is an involution. -/
theorem refl_mul_refl : u.refl * u.refl = 1 := by
  rw [refl, ← map_mul, ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
  intro g
  have h : (GeneralLinearGroup.mkOfDetNeZero !![-u.b, -u.d; u.a, u.b] (by
      rw [det_fin_two_of, show -u.b * u.b - -u.d * u.a = -1 by linear_combination -u.normal]
      norm_num) : GL (Fin 2) ℝ) * GeneralLinearGroup.mkOfDetNeZero !![-u.b, -u.d; u.a, u.b] (by
      rw [det_fin_two_of, show -u.b * u.b - -u.d * u.a = -1 by linear_combination -u.normal]
      norm_num) = 1 := by
    have hn := u.normal
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two] <;> linarith
  rw [h, one_mul, mul_one]

/-- The height function is continuous. -/
theorem continuous_height : Continuous u.height := by
  have h : ∀ z : ℍ, 2 * z.im ≠ 0 := fun z => mul_ne_zero two_ne_zero z.im_pos.ne'
  have := continuous_re
  have := continuous_im
  unfold height
  fun_prop (disch := exact h)

/-- The reflection changes the sign of the height over its geodesic. -/
theorem height_refl_self : u.height (u.refl • z) = -u.height z := by
  rw [height_refl, slope]
  linear_combination (-2 * u.height z) * u.normal

/-- The sum of the heights over two geodesics on the positive sides of each other is everywhere
positive as soon as it is positive at one point. -/
theorem height_add_pos {u v : Geodesic} (h : 1 ≤ u.slope v) {o : ℍ}
    (ho : 0 < u.height o + v.height o) : 0 < u.height z + v.height z := by
  have hsum : ∀ z : ℍ, 2 * z.im * (u.height z + v.height z) =
      (u.a + v.a) * (z.re ^ 2 + z.im ^ 2) + 2 * (u.b + v.b) * z.re + (u.d + v.d) := fun z => by
    have hz := z.im_pos.ne'
    rw [height, height]
    field_simp
    ring
  have hB : (u.b + v.b) ^ 2 ≤ (u.a + v.a) * (u.d + v.d) := by
    rw [slope] at h
    nlinarith [u.normal, v.normal]
  have iff : ∀ z : ℍ, 0 < u.height z + v.height z ↔
      0 < (u.a + v.a) * (z.re ^ 2 + z.im ^ 2) + 2 * (u.b + v.b) * z.re + (u.d + v.d) := fun z => by
    rw [← hsum, mul_pos_iff_of_pos_left (mul_pos two_pos z.im_pos)]
  rw [iff] at ho ⊢
  generalize u.a + v.a = A at *
  generalize u.b + v.b = B at *
  generalize u.d + v.d = C at *
  rcases eq_or_ne A 0 with rfl | hA
  · obtain rfl : B = 0 := by nlinarith
    simpa using ho
  · have key : ∀ z : ℍ, 0 < A * (A * (z.re ^ 2 + z.im ^ 2) + 2 * B * z.re + C) := fun z => by
      have h1 : 0 < (A * z.im) ^ 2 := pow_two_pos_of_ne_zero (mul_ne_zero hA z.im_pos.ne')
      nlinarith [sq_nonneg (A * z.re + B)]
    have hA' : 0 < A := pos_of_mul_pos_left (key o) ho.le
    exact pos_of_mul_pos_right (key z) hA'.le

/-- Geodesics on the positive sides of each other, with a common point on these sides. -/
def mirrors {ι : Type*} (w : ι → Geodesic) (hw : ∀ i j, i ≠ j → 1 ≤ (w i).slope (w j)) (o : ℍ)
    (ho : ∀ i, 0 < (w i).height o) : DisjointMirrors PGL(2, ℝ) ℍ ι where
  refl i := (w i).refl
  height i := (w i).height
  slope i j := (w i).slope (w j)
  refl_mul_refl i := (w i).refl_mul_refl
  continuous_height i := (w i).continuous_height
  height_refl_self i := (w i).height_refl_self
  height_refl i j _ := (w i).height_refl (w j)
  one_le_slope := hw
  cosh_dist_refl i := (w i).cosh_dist_refl
  base := o
  height_base_pos := ho
  height_add_pos i j hij z := height_add_pos z (hw i j hij) (add_pos (ho i) (ho j))

/-- A geodesic has no area. -/
theorem volume_height_eq_zero : volume {z : ℍ | u.height z = 0} = 0 := by
  have hpre : {z : ℍ | u.height z = 0} ⊆ (↑) ⁻¹' {w : ℂ | u.a * (w.re ^ 2 + w.im ^ 2) +
      2 * u.b * w.re + u.d = 0} := fun z hz => by
    simpa [height, z.im_pos.ne'] using hz
  have hnull : volume {w : ℂ | u.a * (w.re ^ 2 + w.im ^ 2) + 2 * u.b * w.re + u.d = 0} = 0 := by
    rcases eq_or_ne u.a 0 with ha | ha
    · have hb : u.b ≠ 0 := fun hb => by simpa [ha, hb] using u.normal
      have : {w : ℂ | u.a * (w.re ^ 2 + w.im ^ 2) + 2 * u.b * w.re + u.d = 0} ⊆
          Complex.measurableEquivRealProd ⁻¹' ({-u.d / (2 * u.b)} ×ˢ univ) := fun w hw => by
        simp only [ha, zero_mul, zero_add, mem_ofPred_eq] at hw
        simp only [Complex.measurableEquivRealProd, mem_preimage, mem_prod, mem_singleton_iff,
          mem_univ, and_true]
        refine (eq_div_iff (mul_ne_zero two_ne_zero hb)).2 ?_
        show w.re * (2 * u.b) = -u.d
        linarith
      refine measure_mono_null this ?_
      rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_singleton _ |>.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · refine measure_mono_null (t := Metric.sphere (-u.b / u.a : ℂ) |1 / u.a|) (fun w hw => ?_)
        (Measure.addHaar_sphere _ _ _)
      have hw' : u.a * (w.re ^ 2 + w.im ^ 2) + 2 * u.b * w.re + u.d = 0 := hw
      rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h1 : (w - (-u.b / u.a : ℂ)).re = w.re + u.b / u.a := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re]
        ring
      have h2 : (w - (-u.b / u.a : ℂ)).im = w.im := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [h1, h2]
      field_simp
      linear_combination u.a * hw' + u.normal
  rw [volume_eq_lintegral]
  exact setLIntegral_measure_zero _ _ (measure_mono_null (image_subset_iff.2 hpre) hnull)

end Geodesic

/-- The part of a vertical strip above a horizontal line has finite area. -/
theorem volume_strip_lt_top : volume {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im} < ⊤ := by
  have hI : ∫⁻ y in Ici (1 / 2 : ℝ), (((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal) < ⊤ := by
    have hI : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 / 4)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine lt_of_le_of_lt ((lintegral_mono_set (Ici_subset_Ioi.mpr
      (by norm_num : (1 / 4 : ℝ) < 1 / 2))).trans ?_) hI.setLIntegral_lt_top
    refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := lt_trans (by norm_num) (mem_Ioi.mp hy)
    rw [Real.rpow_neg hy0.le, ← ENNReal.ofReal_coe_nnreal]
    apply le_of_eq
    congr 1
    simp [Real.nnnorm_of_nonneg hy0.le]
  rw [volume_eq_lintegral]
  have hsub : ((↑) '' {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im} : Set ℂ) ⊆
      Complex.measurableEquivRealProd ⁻¹' (Icc (-1) 1 ×ˢ Ici (1 / 2)) := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨abs_le.1 h1, h2⟩
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have e := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => (((1 / ‖p.2‖₊) ^ 2 : NNReal) : ENNReal)) (Icc (-1) 1 ×ˢ Ici (1 / 2))
  refine lt_of_le_of_lt (le_of_eq e) ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  dsimp only
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top hI ENNReal.ofReal_lt_top

/-- The action of a matrix of positive determinant, in real coordinates. -/
theorem mkOfDetNeZero_smul {a b c d : ℝ} (h : 0 < a * d - b * c) (z : ℍ) :
    let w := (GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
      rw [det_fin_two_of]; exact h.ne') • z : ℍ)
    w.re = ((a * z.re + b) * (c * z.re + d) + a * c * z.im ^ 2) /
        ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) ∧
      w.im = (a * d - b * c) * z.im / ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) := by
  intro w
  have e : (w : ℂ) = (a * z + b) / (c * z + d) := by
    rw [coe_smul_of_det_pos (by simpa [GeneralLinearGroup.mkOfDetNeZero, det_fin_two] using h)]
    simp [num, denom, GeneralLinearGroup.mkOfDetNeZero]
  have hN : Complex.normSq (c * z + d) = (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  rw [coe_re, Complex.div_re, hN] at e1
  rw [coe_im, Complex.div_im, hN] at e2
  rw [e1, e2]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, coe_re, coe_im]
  constructor <;> ring

/-- An ideal triangle with a vertex at infinity has finite area. -/
theorem volume_triangle_lt_top (m : ℝ) {r : ℝ} (hr : 0 < r) :
    volume {z : ℍ | |z.re - m| ≤ r ∧ r ^ 2 ≤ (z.re - m) ^ 2 + z.im ^ 2} < ⊤ := by
  set S : Set ℍ := {z : ℍ | |z.re| ≤ 1 ∧ 1 / 2 ≤ z.im}
  have hg : ∀ g : GL (Fin 2) ℝ, volume ((g • ·) ⁻¹' S : Set ℍ) < ⊤ := fun g => by
    rw [measure_preimage_smul]
    exact volume_strip_lt_top
  have hdet : ∀ c, 0 < 0 * -c - -r * 1 := fun c => by linarith
  have hdet0 : 0 < 1 * r - -m * 0 := by linarith
  refine lt_of_le_of_lt (measure_mono ?_) (measure_union_lt_top
    (hg (GeneralLinearGroup.mkOfDetNeZero !![1, -m; 0, r]
      (by rw [det_fin_two_of]; exact hdet0.ne')))
    (measure_union_lt_top (hg (GeneralLinearGroup.mkOfDetNeZero !![0, -r; 1, -(m + r)]
      (by rw [det_fin_two_of]; exact (hdet _).ne')))
      (hg (GeneralLinearGroup.mkOfDetNeZero !![0, -r; 1, -(m - r)]
      (by rw [det_fin_two_of]; exact (hdet _).ne')))))
  rintro z ⟨h1, h2⟩
  have hy := z.im_pos
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  rcases le_or_gt (r / 2) z.im with h5 | h5
  · left
    obtain ⟨e1, e2⟩ := mkOfDetNeZero_smul hdet0 z
    refine ⟨?_, ?_⟩
    · rw [e1, show ((1 * z.re + -m) * (0 * z.re + r) + 1 * 0 * z.im ^ 2) /
        ((0 * z.re + r) ^ 2 + (0 * z.im) ^ 2) = (z.re - m) / r by field_simp; ring, abs_div,
        abs_of_pos hr, div_le_one hr]
      exact h1
    · rw [e2, show (1 * r - -m * 0) * z.im / ((0 * z.re + r) ^ 2 + (0 * z.im) ^ 2) = z.im / r by
        field_simp; ring, le_div_iff₀ hr]
      linarith
  · have cusp : ∀ c, |z.re - c| ≤ z.im ^ 2 / r →
        (GeneralLinearGroup.mkOfDetNeZero !![0, -r; 1, -c]
          (by rw [det_fin_two_of]; exact (hdet _).ne') • z : ℍ) ∈ S := fun c h7 => by
      obtain ⟨e1, e2⟩ := mkOfDetNeZero_smul (hdet c) z
      have hN : 0 < (z.re - c) ^ 2 + z.im ^ 2 := by positivity
      rw [le_div_iff₀ hr] at h7
      refine ⟨?_, ?_⟩
      · rw [e1, show ((0 * z.re + -r) * (1 * z.re + -c) + 0 * 1 * z.im ^ 2) /
          ((1 * z.re + -c) ^ 2 + (1 * z.im) ^ 2) =
            -((z.re - c) * r) / ((z.re - c) ^ 2 + z.im ^ 2) by ring_nf, abs_div, abs_of_pos hN,
          div_le_one hN, abs_neg, abs_mul, abs_of_pos hr]
        linarith [sq_nonneg (z.re - c)]
      · rw [e2, show (0 * -c - -r * 1) * z.im / ((1 * z.re + -c) ^ 2 + (1 * z.im) ^ 2) =
          r * z.im / ((z.re - c) ^ 2 + z.im ^ 2) by ring_nf, le_div_iff₀ hN]
        have h8 : |z.re - c| ≤ z.im / 2 := by nlinarith
        rw [← sq_abs]
        nlinarith [abs_nonneg (z.re - c)]
    right
    rcases le_total m z.re with h6 | h6
    · refine Or.inl (cusp _ ?_)
      rw [le_div_iff₀ hr, abs_of_nonpos (by linarith)]
      nlinarith
    · refine Or.inr (cusp _ ?_)
      rw [le_div_iff₀ hr, abs_of_nonneg (by linarith)]
      nlinarith

/-- **The open chamber is a fundamental domain** for the area, when the mirrors have no area. -/
theorem isFundamentalDomain_openChamber {ι : Type*} [Finite ι]
    (D : DisjointMirrors PGL(2, ℝ) ℍ ι) (h : ∀ i, volume {z | D.height i z = 0} = 0) :
    IsFundamentalDomain D.group D.openChamber where
  nullMeasurableSet := D.isOpen_openChamber.measurableSet.nullMeasurableSet
  ae_covers := by
    have := D.countable_group
    have hnull : volume (⋃ g : D.group, ⋃ i,
        (fun z : ℍ => g • z) ⁻¹' {z | D.height i z = 0}) = 0 := by
      refine measure_iUnion_null fun g => measure_iUnion_null fun i => ?_
      obtain ⟨k, hk⟩ := ProjGenLinGroup.mk_surjective g.1
      have : (fun z : ℍ => g • z) = fun z => k • z := funext fun z => by
        rw [Subgroup.smul_def, ← hk, pglMk_smul]
      rw [this, measure_preimage_smul]
      exact h i
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    obtain ⟨g, hg, hgz⟩ := D.exists_smul_mem_chamber z
    exact ⟨⟨g, hg⟩, fun i => lt_of_le_of_ne (hgz i) fun h0 =>
      hz (mem_iUnion.2 ⟨⟨g, hg⟩, mem_iUnion.2 ⟨i, h0.symm⟩⟩)⟩
  aedisjoint g k hne := Disjoint.aedisjoint <| disjoint_left.2 fun z hg hk => hne <| by
    obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨y, hy, hxy⟩ := hk
    have e : (k⁻¹ * g) • x = y := by
      rw [mul_smul]
      exact inv_smul_eq_iff.2 hxy.symm
    refine (inv_mul_eq_one.1 (Subtype.ext (D.eq_one_of_smul_mem (k⁻¹ * g).2 hx ?_))).symm
    rw [show ((k⁻¹ * g : D.group) : PGL(2, ℝ)) • x = y from e]
    exact D.openChamber_subset hy

end ComplementaryLemmas.Pinching
