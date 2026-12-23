/-
Flat bands in the plane of height zero of space, and a box round a slit plane.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.FramedLink
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Flat bands and a box in space

A map of the plane to itself with positive Jacobian gives a band in the plane of height `0` of
`ℝ³`.  The box is the coordinate space `(x, y, z) ↦ (exp (2 x + 2 i arctan y), z)` of the product
of the slit plane with the line; bands `exp β` in the plane are flat in it.

## Main definitions

* `Export.BoxClosure.plane w`: the point of height `0` over `w`.
* `Export.BoxClosure.box`: the box.

## Main results

* `Export.BoxClosure.isBandFamily_plane`: bands in the plane.
* `Export.BoxClosure.exists_flat`: bands in the plane are flat in the box.
* `Export.BoxClosure.plane_exp_mem_cube_iff`: the compact box is the right half of the plane.
-/

noncomputable section

open Complex Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Export.BoxClosure

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point of height `0` over the point `w` of the plane. -/
def plane (w : ℂ) : Space :=
  !₂[w.re, w.im, 0]

theorem plane_injective : Function.Injective plane := fun w w' h =>
  Complex.ext (by simpa [plane] using congrArg (fun v : Space => v 0) h)
    (by simpa [plane] using congrArg (fun v : Space => v 1) h)

/-- The inclusion of the plane, as a linear map. -/
def planeCLM : ℂ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := plane
      map_add' := fun w w' => by ext i; fin_cases i <;> simp [plane]
      map_smul' := fun c w => by ext i; fin_cases i <;> simp [plane] }

/-- A derivative with positive Jacobian is injective. -/
theorem injective_of_jacobian_pos {L : ℝ × ℝ →L[ℝ] ℂ}
    (h : 0 < (conj (L (1, 0)) * L (0, 1)).im) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have hL : (a : ℂ) * L (1, 0) + b * L (0, 1) = 0 := by
    rw [← hab, show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul,
      real_smul, real_smul]
  have h1 : b * (conj (L (1, 0)) * L (0, 1)).im = 0 := by
    have h2 := congrArg (fun z => (conj (L (1, 0)) * z).im) hL
    simp only [mul_im, conj_re, conj_im, add_im, add_re, mul_re, ofReal_re, ofReal_im, mul_zero,
      zero_im] at h2 ⊢
    linear_combination h2
  obtain rfl : b = 0 := (mul_eq_zero.1 h1).resolve_right h.ne'
  have h3 : L (1, 0) ≠ 0 := fun h0 => by simp [h0] at h
  rw [ofReal_zero, zero_mul, add_zero] at hL
  obtain rfl : a = 0 := by exact_mod_cast (mul_eq_zero.1 hL).resolve_right h3
  rfl

/-- Maps of strips into the plane with positive Jacobian, injective up to the period, are bands in
space. -/
theorem isBandFamily_plane {k : ℕ} {f : Fin k → ℝ × ℝ → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hper : ∀ i s t, f i (s + 1, t) = f i (s, t))
    (hJ : ∀ i s t, |t| ≤ 1 →
      0 < (conj (fderiv ℝ (f i) (s, t) (1, 0)) * fderiv ℝ (f i) (s, t) (0, 1)).im)
    (hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → f i (s, t) = f j (s', t') →
      i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) :
    Skein.IsBandFamily (𝓡 3) fun i p => plane (f i p) := by
  refine ⟨fun i => contMDiff_iff_contDiff.2 (planeCLM.contDiff.comp (hf i)),
    fun i s t => congrArg plane (hper i s t), fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => hinj i j s t s' t' ht ht' (plane_injective h),
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  have h1 : HasFDerivAt (fun p => plane (f i p)) (planeCLM ∘L fderiv ℝ (f i) (s, t)) (s, t) :=
    planeCLM.hasFDerivAt.comp (s, t) ((hf i).differentiable (by simp) (s, t)).hasFDerivAt
  rw [mfderiv_eq_fderiv, h1.fderiv]
  exact plane_injective.comp (injective_of_jacobian_pos (hJ i s t ht))

/-- The exponential function preserves the sign of the Jacobian. -/
theorem jacobian_exp_pos {β : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hβ : DifferentiableAt ℝ β p)
    (h : 0 < (conj (fderiv ℝ β p (1, 0)) * fderiv ℝ β p (0, 1)).im) :
    0 < (conj (fderiv ℝ (fun q => exp (β q)) p (1, 0)) *
      fderiv ℝ (fun q => exp (β q)) p (0, 1)).im := by
  have h1 : HasFDerivAt (fun q => exp (β q)) (exp (β p) • fderiv ℝ β p) p := hβ.hasFDerivAt.cexp
  have h2 : conj (exp (β p) * fderiv ℝ β p (1, 0)) * (exp (β p) * fderiv ℝ β p (0, 1)) =
      (normSq (exp (β p)) : ℂ) * (conj (fderiv ℝ β p (1, 0)) * fderiv ℝ β p (0, 1)) := by
    rw [map_mul, ← mul_conj]
    ring
  rw [h1.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h2, im_ofReal_mul]
  exact mul_pos (normSq_pos.2 (exp_ne_zero _)) h

/-- The logarithm of the point of the slit plane with coordinates `x`, `y`. -/
def boxLog (x y : ℝ) : ℂ :=
  ⟨2 * x, 2 * Real.arctan y⟩

/-- The box: coordinates of the product of the slit plane with the line. -/
def box (p : Space) : Space :=
  !₂[(exp (boxLog (p 0) (p 1))).re, (exp (boxLog (p 0) (p 1))).im, p 2]

theorem box_plane (x y : ℝ) : box !₂[x, y, 0] = plane (exp (boxLog x y)) := by
  simp [box, plane]

theorem abs_im_boxLog_lt (x y : ℝ) : |(boxLog x y).im| < Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  rw [boxLog, abs_lt]
  constructor <;> linarith

/-- The coordinates of a point of the strip. -/
theorem boxLog_eq {z : ℂ} (h : |z.im| < Real.pi) : boxLog (z.re / 2) (Real.tan (z.im / 2)) = z := by
  rw [abs_lt] at h
  refine Complex.ext (mul_div_cancel₀ _ two_ne_zero) ?_
  rw [boxLog, Real.arctan_tan (by linarith) (by linarith)]
  exact mul_div_cancel₀ _ two_ne_zero

private theorem boxLog_eq_add (x y : ℝ) :
    boxLog x y = ((2 * x : ℝ) : ℂ) + ((2 * Real.arctan y : ℝ) : ℂ) * I := by
  rw [boxLog, mk_eq_add_mul_I]

theorem contDiff_box : ContDiff ℝ ∞ box := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := contDiff_euclidean.1 contDiff_id
  have h : ContDiff ℝ ∞ fun p : Space => exp (boxLog (p 0) (p 1)) := by
    simp only [boxLog_eq_add]
    exact ((ofRealCLM.contDiff.comp (contDiff_const.mul (h0 0))).add
      ((ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_arctan.comp (h0 1)))).mul contDiff_const)).cexp
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact reCLM.contDiff.comp h
  · exact imCLM.contDiff.comp h
  · exact h0 2

theorem box_injective : Function.Injective box := fun p q h => by
  have h0 : exp (boxLog (p 0) (p 1)) = exp (boxLog (q 0) (q 1)) :=
    Complex.ext (by simpa [box] using congrArg (fun v : Space => v 0) h)
      (by simpa [box] using congrArg (fun v : Space => v 1) h)
  have h1 := abs_lt.1 (abs_im_boxLog_lt (p 0) (p 1))
  have h2 := abs_lt.1 (abs_im_boxLog_lt (q 0) (q 1))
  have h3 := exp_inj_of_neg_pi_lt_of_le_pi h1.1 h1.2.le h2.1 h2.2.le h0
  have h4 : p 0 = q 0 := mul_left_cancel₀ two_ne_zero (congrArg re h3)
  have h5 : p 1 = q 1 := Real.arctan_injective (mul_left_cancel₀ two_ne_zero (congrArg im h3))
  have h6 : p 2 = q 2 := by simpa [box] using congrArg (fun v : Space => v 2) h
  ext i
  fin_cases i <;> assumption

theorem box_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) box := by
  intro z
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  set w := exp (boxLog (z 0) (z 1)) with hw
  set c : ℝ := 2 * (1 / (1 + z 1 ^ 2)) with hc
  have hc0 : 0 < c := by positivity
  let P : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  have hP : ∀ i, HasFDerivAt (fun p : Space => p i) (P i) z := fun i => (P i).hasFDerivAt
  have he : HasFDerivAt (fun p : Space => exp (boxLog (p 0) (p 1)))
      (w • (ofRealCLM ∘L ((2 : ℝ) • P 0) + I • (ofRealCLM ∘L (c • P 1)))) z := by
    simp only [boxLog_eq_add, hw]
    refine HasFDerivAt.cexp (((ofRealCLM.hasFDerivAt (x := 2 * z 0)).comp z
      ((hP 0).const_mul 2)).add ?_)
    have h1 := (ofRealCLM.hasFDerivAt (x := 2 * Real.arctan (z 1))).comp z
      (((Real.hasDerivAt_arctan (z 1)).comp_hasFDerivAt z (hP 1)).const_mul 2)
    refine (h1.mul_const I).congr_fderiv ?_
    ext v
    simp [hc]
    ring
  let D : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin !![2 * w.re, -(c * w.im), 0; 2 * w.im, c * w.re, 0; 0, 0, 1])
  have hD : HasFDerivAt box D z := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (reCLM.hasFDerivAt.comp z he).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, P]
      ring
    · refine (imCLM.hasFDerivAt.comp z he).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, P]
      ring
    · refine (hP 2).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, P]
  rw [hD.fderiv]
  show 0 < LinearMap.det (Matrix.toEuclideanLin _)
  rw [LinearMap.det_toLpLin, Matrix.det_fin_three]
  simp
  have h1 : 0 < normSq w := normSq_pos.2 (exp_ne_zero _)
  rw [normSq_apply] at h1
  nlinarith [mul_pos hc0 h1]

/-- A point `exp z` of the plane is in the box when `z` is in the strip. -/
theorem plane_exp_mem_range {z : ℂ} (h : |z.im| < Real.pi) : plane (exp z) ∈ range box :=
  ⟨!₂[z.re / 2, Real.tan (z.im / 2), 0], by rw [box_plane, boxLog_eq h]⟩

/-- The points of the plane in the box are those of the slit plane. -/
theorem plane_mem_range_iff {w : ℂ} : plane w ∈ range box ↔ w ∈ slitPlane := by
  constructor
  · rintro ⟨p, hp⟩
    have h : exp (boxLog (p 0) (p 1)) = w :=
      Complex.ext (by simpa [box, plane] using congrArg (fun v : Space => v 0) hp)
        (by simpa [box, plane] using congrArg (fun v : Space => v 1) hp)
    have h1 := abs_lt.1 (abs_im_boxLog_lt (p 0) (p 1))
    rw [← h, mem_slitPlane_iff_arg]
    refine ⟨?_, exp_ne_zero _⟩
    rw [← log_im, log_exp h1.1 h1.2.le]
    exact h1.2.ne
  · intro h
    have h1 := mem_slitPlane_iff_arg.1 h
    rw [← exp_log h1.2]
    refine plane_exp_mem_range ?_
    rw [log_im, abs_lt]
    exact ⟨neg_pi_lt_arg w, lt_of_le_of_ne (arg_le_pi w) h1.1⟩

/-- The compact box, the image of the cube, contains the points `w` of the plane with
`exp (-2) ≤ |w| ≤ exp 2` in the right half-plane, and no points of the left half-plane. -/
theorem plane_exp_mem_cube_iff {z : ℂ} (hz : |z.re| ≤ 2) :
    plane (exp z) ∈ box '' {p | ∀ i, |p i| ≤ 1} ↔ 0 ≤ (exp z).re := by
  constructor
  · rintro ⟨p, hp, h⟩
    have h0 : (exp z).re = (exp (boxLog (p 0) (p 1))).re := by
      simpa [box, plane] using (congrArg (fun v : Space => v 0) h).symm
    have h1 := abs_le.1 (hp 1)
    have h2 : |2 * Real.arctan (p 1)| ≤ Real.pi / 2 := by
      have h3 := Real.arctan_le_arctan_iff.2 h1.1
      have h4 := Real.arctan_le_arctan_iff.2 h1.2
      rw [Real.arctan_neg, Real.arctan_one] at h3
      rw [Real.arctan_one] at h4
      rw [abs_le]
      constructor <;> linarith
    rw [h0, exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (abs_le.1 h2).1 (abs_le.1 h2).2)
  · intro h
    set w := exp z with hw
    have hlog : exp (log w) = w := exp_log (exp_ne_zero z)
    have harg : |(log w).im| ≤ Real.pi / 2 := by rwa [log_im, abs_arg_le_pi_div_two_iff]
    have hre : (log w).re = z.re := by rw [log_re, hw, norm_exp, Real.log_exp]
    have hlt : |(log w).im| < Real.pi := by linarith [Real.pi_pos]
    refine ⟨!₂[(log w).re / 2, Real.tan ((log w).im / 2), 0], fun i => ?_,
      by rw [box_plane, boxLog_eq hlt, hlog]⟩
    fin_cases i
    · show |(log w).re / 2| ≤ 1
      rw [hre, abs_div, abs_two]
      linarith
    · show |Real.tan ((log w).im / 2)| ≤ 1
      rw [abs_le] at harg ⊢
      have h1 := Real.pi_pos
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      constructor <;> refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ ?_ <;>
        first
          | constructor <;> linarith
          | linarith
    · show |(0 : ℝ)| ≤ 1
      simp

/-- A band `exp β` in the plane, with `β` of positive Jacobian, is flat in the box with the right
side up. -/
theorem exists_flat {β : ℝ × ℝ → ℂ} (hβ : ContDiff ℝ ∞ β) {p : ℝ × ℝ}
    (hJ : 0 < (conj (fderiv ℝ β p (1, 0)) * fderiv ℝ β p (0, 1)).im)
    (h : plane (exp (β p)) ∈ range box) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, (∀ᶠ q in 𝓝 p, plane (exp (β q)) = box !₂[(g q).1, (g q).2, 0]) ∧
      0 < (fderiv ℝ g p).det := by
  have hs := mem_slitPlane_iff_arg.1 (plane_mem_range_iff.1 h)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log hs.2).symm
  have him : (β p).im = arg (exp (β p)) + n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa [log_im] using this
  have hlt : |(β p).im - n * (2 * Real.pi)| < Real.pi := by
    rw [him, add_sub_cancel_right, abs_lt]
    exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) hs.1⟩
  have hd := (hβ.differentiable (by simp) p).hasFDerivAt
  refine ⟨fun q => ((β q).re / 2, Real.tan (((β q).im - n * (2 * Real.pi)) / 2)), ?_, ?_⟩
  · have hopen : ∀ᶠ q in 𝓝 p, |(β q).im - n * (2 * Real.pi)| < Real.pi :=
      (isOpen_lt ((continuous_im.comp hβ.continuous).sub continuous_const).abs
        continuous_const).mem_nhds hlt
    filter_upwards [hopen] with q hq
    have h1 := boxLog_eq (z := β q - n * (2 * Real.pi * I)) (by simpa using hq)
    have h2 : exp (β q) = exp (β q - n * (2 * Real.pi * I)) :=
      exp_eq_exp_iff_exists_int.2 ⟨n, by ring⟩
    rw [box_plane, h2, ← h1]
    simp
  · rw [abs_lt] at hlt
    have hcos : 0 < Real.cos (((β p).im - n * (2 * Real.pi)) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h1 := (reCLM.hasFDerivAt.comp p hd).mul_const (2 : ℝ)⁻¹
    have h2 := (Real.hasDerivAt_tan hcos.ne').comp_hasFDerivAt p
      (((imCLM.hasFDerivAt.comp p hd).sub_const (n * (2 * Real.pi))).mul_const (2 : ℝ)⁻¹)
    have h3 := h1.prodMk h2
    have h4 : fderiv ℝ (fun q => ((β q).re / 2,
        Real.tan (((β q).im - n * (2 * Real.pi)) / 2))) p = _ := h3.fderiv
    rw [h4, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, mul_im, conj_re, conj_im] at hJ ⊢
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply]
    simp
    linarith [mul_pos (inv_pos.2 (pow_pos hcos 2)) hJ]

end Export.BoxClosure
