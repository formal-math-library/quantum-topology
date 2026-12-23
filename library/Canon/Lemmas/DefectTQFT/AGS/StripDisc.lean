import Canon.Lemmas.Surface.PuncturedDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The strip as a disc with a given lower arc

For an angle `L` strictly between `0` and `π` the open strip with its lower edge is carried onto
the open unit disc with the arc of the angles between `-L` and `L`: the parameter `φ` of the edge
is the angle, and the vertical segments go to the images of parallel chords under the Möbius
transformation that carries the right half of the circle onto the arc.

## Main definitions

* `DefectTQFT.AGS.StripDisc.point L φ y`: the point of the disc of `(φ, y)`.

## Main results

* `DefectTQFT.AGS.StripDisc.norm_point_lt`, `DefectTQFT.AGS.StripDisc.point_zero`: the interior
  goes into the open disc and the edge onto the arc.
* `DefectTQFT.AGS.StripDisc.eq_of_point_eq`, `DefectTQFT.AGS.StripDisc.exists_point_eq`: it is
  one to one and onto.
-/

open Set
open scoped ComplexConjugate

noncomputable section

namespace DefectTQFT.AGS.StripDisc

/-- The centre of the Möbius transformation for the arc of half length `L`. -/
def centre (L : ℝ) : ℝ :=
  Real.cos L / (1 + Real.sin L)

/-- The end on the right half of the circle of the chord of the angle `φ`. -/
def chordEnd (L φ : ℝ) : ℂ :=
  PuncturedDisc.moebius (-(centre L : ℂ)) (Circle.exp φ)

/-- The point of the chord before the Möbius transformation. -/
def chordPoint (L φ y : ℝ) : ℂ :=
  ⟨(1 - 2 * y) * (chordEnd L φ).re, (chordEnd L φ).im⟩

/-- The point of the disc of the point `(φ, y)` of the strip. -/
def point (L φ y : ℝ) : ℂ :=
  PuncturedDisc.moebius (centre L) (chordPoint L φ y)

variable {L φ φ' y y' : ℝ}

theorem norm_centre_lt (h0 : 0 < L) (hπ : L < Real.pi) : ‖(centre L : ℂ)‖ < 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [Complex.norm_real, Real.norm_eq_abs, centre, abs_div,
    abs_of_pos (by linarith : 0 < 1 + Real.sin L), div_lt_one (by linarith)]
  linarith [Real.abs_cos_le_one L]

theorem cos_eq_centre (h0 : 0 < L) (hπ : L < Real.pi) :
    Real.cos L * (1 + centre L ^ 2) = 2 * centre L := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 : 1 + Real.sin L ≠ 0 := by linarith
  unfold centre
  field_simp
  linear_combination Real.cos L * Real.sin_sq_add_cos_sq L

theorem norm_chordEnd (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) : ‖chordEnd L φ‖ = 1 := by
  refine (PuncturedDisc.norm_moebius_eq_one_iff ?_ (Circle.norm_coe _).le).2 (Circle.norm_coe _)
  rw [norm_neg]
  exact norm_centre_lt h0 hπ

theorem moebius_chordEnd (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) :
    PuncturedDisc.moebius (centre L) (chordEnd L φ) = Circle.exp φ := by
  have hc : ‖-(centre L : ℂ)‖ < 1 := by
    rw [norm_neg]
    exact norm_centre_lt h0 hπ
  have := PuncturedDisc.moebius_neg_moebius hc (Circle.norm_coe (Circle.exp φ)).le
  rwa [neg_neg] at this

theorem re_chordEnd_pos_iff (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) :
    0 < (chordEnd L φ).re ↔ Real.cos L < Real.cos φ := by
  set a := centre L with ha
  have hc : ‖-(a : ℂ)‖ < 1 := by
    rw [norm_neg]
    exact norm_centre_lt h0 hπ
  have hne := PuncturedDisc.one_add_conj_mul_ne_zero hc (Circle.norm_coe (Circle.exp φ)).le
  have hD : 0 < Complex.normSq (1 + conj (-(a : ℂ)) * Circle.exp φ) := Complex.normSq_pos.2 hne
  have he : (chordEnd L φ).re * Complex.normSq (1 + conj (-(a : ℂ)) * Circle.exp φ) =
      (1 + a ^ 2) * Real.cos φ - 2 * a := by
    rw [chordEnd, PuncturedDisc.moebius, ← ha, Complex.div_re, add_mul,
      div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
    simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]
    linear_combination (-a) * Real.sin_sq_add_cos_sq φ
  have hq : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hL : Real.cos L * (1 + a ^ 2) = 2 * a := cos_eq_centre h0 hπ
  constructor
  · intro h
    have := mul_pos h hD
    rw [he] at this
    nlinarith
  · intro h
    refine pos_of_mul_pos_left (b := Complex.normSq (1 + conj (-(a : ℂ)) * Circle.exp φ)) ?_ hD.le
    rw [he]
    nlinarith

theorem re_chordEnd_pos (hπ : L < Real.pi) (hφ : |φ| < L) : 0 < (chordEnd L φ).re := by
  refine (re_chordEnd_pos_iff ((abs_nonneg φ).trans_lt hφ) hπ φ).2 ?_
  rw [← Real.cos_abs φ]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ.le hφ

theorem sq_re_add_sq_im (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) :
    (chordEnd L φ).re ^ 2 + (chordEnd L φ).im ^ 2 = 1 := by
  have h : Complex.normSq (chordEnd L φ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_chordEnd h0 hπ, one_pow]
  rw [Complex.normSq_apply] at h
  linarith [h]

theorem norm_chordPoint_le (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖chordPoint L φ y‖ ≤ 1 := by
  have h := sq_re_add_sq_im h0 hπ φ
  have h2 : Complex.normSq (chordPoint L φ y) ≤ 1 := by
    rw [Complex.normSq_apply, chordPoint]
    nlinarith [mul_nonneg hy.1 (sub_nonneg.2 hy.2), sq_nonneg (chordEnd L φ).re]
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (chordPoint L φ y)]

/-- The lower edge goes onto the arc. -/
theorem point_zero (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) : point L φ 0 = Circle.exp φ := by
  have h : chordPoint L φ 0 = chordEnd L φ := by
    simp [chordPoint]
  rw [point, h, moebius_chordEnd h0 hπ]

/-- The strip goes into the closed disc. -/
theorem norm_point_le (h0 : 0 < L) (hπ : L < Real.pi) (φ : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖point L φ y‖ ≤ 1 :=
  PuncturedDisc.norm_moebius_le_one (norm_centre_lt h0 hπ) (norm_chordPoint_le h0 hπ φ hy)

/-- The interior of the strip goes into the open disc. -/
theorem norm_point_lt (hπ : L < Real.pi) (hφ : |φ| < L) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖point L φ y‖ < 1 := by
  have h0 : 0 < L := (abs_nonneg φ).trans_lt hφ
  have hle := norm_chordPoint_le h0 hπ φ (Ioo_subset_Icc_self hy)
  refine lt_of_le_of_ne (norm_point_le h0 hπ φ (Ioo_subset_Icc_self hy)) fun h => ?_
  have h1 := (PuncturedDisc.norm_moebius_eq_one_iff (norm_centre_lt h0 hπ) hle).1 h
  have h2 : Complex.normSq (chordPoint L φ y) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  rw [Complex.normSq_apply, chordPoint] at h2
  have hr := re_chordEnd_pos hπ hφ
  nlinarith [sq_re_add_sq_im h0 hπ φ, mul_pos (mul_pos hy.1 (sub_pos.2 hy.2)) (mul_pos hr hr)]

/-- Two angles less than `π` apart from `0` with the same point of the circle are equal. -/
theorem eq_of_exp_eq (hπ : L < Real.pi) (hφ : |φ| < L) (hφ' : |φ'| < L)
    (h : Circle.exp φ = Circle.exp φ') : φ = φ' := by
  rw [abs_lt] at hφ hφ'
  have e := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
  rwa [Circle.arg_exp (by linarith) (by linarith), Circle.arg_exp (by linarith) (by linarith)] at e

/-- The map of the strip is one to one. -/
theorem eq_of_point_eq (hπ : L < Real.pi) (hφ : |φ| < L) (hφ' : |φ'| < L)
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (h : point L φ y = point L φ' y') :
    φ = φ' ∧ y = y' := by
  have h0 : 0 < L := (abs_nonneg φ).trans_lt hφ
  have hinv := congrArg (PuncturedDisc.moebius (-(centre L : ℂ))) h
  rw [point, point, PuncturedDisc.moebius_neg_moebius (norm_centre_lt h0 hπ)
      (norm_chordPoint_le h0 hπ φ hy),
    PuncturedDisc.moebius_neg_moebius (norm_centre_lt h0 hπ) (norm_chordPoint_le h0 hπ φ' hy')]
    at hinv
  obtain ⟨hre, him⟩ : (1 - 2 * y) * (chordEnd L φ).re = (1 - 2 * y') * (chordEnd L φ').re ∧
      (chordEnd L φ).im = (chordEnd L φ').im := Complex.ext_iff.1 hinv
  have hp := re_chordEnd_pos hπ hφ
  have hp' := re_chordEnd_pos hπ hφ'
  have hee : (chordEnd L φ).re = (chordEnd L φ').re := by
    have h1 := sq_re_add_sq_im h0 hπ φ
    have h2 := sq_re_add_sq_im h0 hπ φ'
    rw [him] at h1
    exact (sq_eq_sq₀ hp.le hp'.le).1 (by linarith)
  refine ⟨eq_of_exp_eq hπ hφ hφ' (Circle.ext ?_), ?_⟩
  · rw [← moebius_chordEnd h0 hπ φ, ← moebius_chordEnd h0 hπ φ']
    exact congrArg _ (Complex.ext hee him)
  · rw [hee] at hre
    have := mul_right_cancel₀ hp'.ne' hre
    linarith

/-- The map of the strip is onto the open disc. -/
theorem exists_point_eq (h0 : 0 < L) (hπ : L < Real.pi) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ φ y : ℝ, |φ| < L ∧ y ∈ Ioo (0 : ℝ) 1 ∧ point L φ y = w := by
  set a : ℂ := (centre L : ℂ) with ha
  have hc : ‖a‖ < 1 := norm_centre_lt h0 hπ
  have hc' : ‖-a‖ < 1 := by rwa [norm_neg]
  set z := PuncturedDisc.moebius (-a) w with hz
  have hz1 : ‖z‖ < 1 := lt_of_le_of_ne (PuncturedDisc.norm_moebius_le_one hc' hw.le) fun h =>
    hw.ne ((PuncturedDisc.norm_moebius_eq_one_iff hc' hw.le).1 h)
  have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  set r := Real.sqrt (1 - z.im ^ 2) with hr
  have hr2 : r ^ 2 = 1 - z.im ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  let P : ℂ := ⟨r, z.im⟩
  have hP : ‖P‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    show r * r + z.im * z.im = 1
    nlinarith
  set Q := PuncturedDisc.moebius a P with hQdef
  have hQ : ‖Q‖ = 1 := (PuncturedDisc.norm_moebius_eq_one_iff hc hP.le).2 hP
  have hexp : (Circle.exp Q.arg : ℂ) = Q := by
    rw [Circle.coe_exp]
    have := Complex.norm_mul_exp_arg_mul_I Q
    rwa [hQ, Complex.ofReal_one, one_mul] at this
  have hend : chordEnd L Q.arg = P := by
    rw [chordEnd, hexp, hQdef, ← ha, PuncturedDisc.moebius_neg_moebius hc hP.le]
  refine ⟨Q.arg, (1 - z.re / r) / 2, ?_, ?_, ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have h1 := (re_chordEnd_pos_iff h0 hπ Q.arg).1 (by rw [hend]; exact hr0)
    rw [← Real.cos_abs Q.arg] at h1
    exact h1.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi h0.le (Complex.abs_arg_le_pi _) hle)
  · have h1 : |z.re / r| < 1 := by
      rw [abs_div, abs_of_pos hr0, div_lt_one hr0]
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · have hcp : chordPoint L Q.arg ((1 - z.re / r) / 2) = z := by
      refine Complex.ext ?_ ?_
      · show (1 - 2 * ((1 - z.re / r) / 2)) * (chordEnd L Q.arg).re = z.re
        rw [hend]
        show _ * r = _
        field_simp
        ring
      · show (chordEnd L Q.arg).im = z.im
        rw [hend]
    rw [point, hcp, hz]
    have := PuncturedDisc.moebius_neg_moebius hc' hw.le
    rwa [neg_neg] at this

/-- The map is continuous on the closed strip. -/
theorem continuousOn_point (h0 : 0 < L) (hπ : L < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ => point L p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1} := by
  have hend : Continuous fun φ : ℝ => chordEnd L φ := by
    refine (PuncturedDisc.continuousOn_moebius (w := -(centre L : ℂ)) (by
      rw [norm_neg]; exact norm_centre_lt h0 hπ)).comp_continuous (by fun_prop) fun φ => ?_
    simp
  have hp : Continuous fun p : ℝ × ℝ => chordPoint L p.1 p.2 := by
    have : (fun p : ℝ × ℝ => chordPoint L p.1 p.2) = fun p =>
        (((1 - 2 * p.2) * (chordEnd L p.1).re : ℝ) : ℂ) +
          ((chordEnd L p.1).im : ℂ) * Complex.I := funext fun p => by
      simp [chordPoint, Complex.ext_iff]
    rw [this]
    fun_prop
  refine (PuncturedDisc.continuousOn_moebius (norm_centre_lt h0 hπ)).comp hp.continuousOn
    fun p hp => ?_
  simpa using norm_chordPoint_le h0 hπ p.1 hp

end DefectTQFT.AGS.StripDisc
