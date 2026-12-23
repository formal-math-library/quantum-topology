import Canon.Lemmas.Bordism.Higher.FoldedSurface
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equations that cut out no bordism

For each of smoothness, boundedness and transversality to the cuts, a function that violates only
this condition of `HigherBord.CutsOutSurface` over the intervals of a square.

## Main results

* `HigherBord.not_isCutSurface_sheets`: infinitely many horizontal sheets are unbounded.
* `HigherBord.not_isCutSurface_cylinder`: a thin cylinder standing in the interval `[0, 1/4]` of
  the first direction is not transversal to the cuts.
* `HigherBord.not_isCutSurface_kink`: a sheet kinked in its curvature is not smooth.
-/

open Filter Set Topology

open scoped Real ContDiff

noncomputable section

namespace HigherBord

/-- The height, as a linear form. -/
def heightForm : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))

/-- The first box coordinate, as a linear form. -/
def abscissaForm : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))

@[simp]
theorem heightForm_apply (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : heightForm u = u.1 0 :=
  rfl

@[simp]
theorem abscissaForm_apply (u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : abscissaForm u = u.2 0 :=
  rfl

/-! ### Boundedness -/

/-- The equation of the horizontal sheets at all integral heights. -/
def sheetsEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  Real.sin (π * p.1 0)

/-- The derivative of the equation of the sheets. -/
theorem fderiv_sheetsEquation (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ sheetsEquation p u = Real.cos (π * p.1 0) * (π * u.1 0) := by
  have h : HasFDerivAt sheetsEquation (Real.cos (π * p.1 0) • π • heightForm) p :=
    (Real.hasDerivAt_sin (π * p.1 0)).comp_hasFDerivAt p
      ((heightForm.hasFDerivAt (x := p)).const_mul π)
  rw [h.fderiv]
  simp

/-- The sheets are smooth, regular and transversal to every cut, but unbounded, so they are no
cut surface. -/
theorem not_isCutSurface_sheets :
    ContDiff ℝ ∞ sheetsEquation ∧
      (∀ x ∈ levelSurface squareIntervals sheetsEquation,
        ∃ u, fderiv ℝ sheetsEquation (x.1, x.2.1) u ≠ 0) ∧
      (∀ p (w : Fin 2 → ℝ), ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
        fderiv ℝ sheetsEquation p u = 0 ∧ u.2 = w) ∧
      ¬ CutsOutSurface squareIntervals sheetsEquation := by
  refine ⟨Real.contDiff_sin.comp (by fun_prop), fun x hx => ⟨((fun _ => 1), 0), ?_⟩,
    fun p w => ⟨(0, w), by rw [fderiv_sheetsEquation]; simp, rfl⟩, fun h => ?_⟩
  · rw [fderiv_sheetsEquation]
    have h0 : Real.sin (π * x.1 0) = 0 := hx.1
    intro hc
    have h1 := Real.sin_sq_add_cos_sq (π * x.1 0)
    rw [mul_eq_zero] at hc
    rcases hc with hc | hc
    · rw [h0, hc] at h1
      norm_num at h1
    · simp [Real.pi_ne_zero] at hc
  · obtain ⟨C, hC⟩ := h.isBounded_fst.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hb : (((![1 / 2, 1 / 2] : Fin 2 → ℝ), ExtSimplex.vertex (0 : Fin 1)) :
        (Fin 2 → ℝ) × ExtSimplex 0) ∈ boxFamily squareIntervals :=
      (mem_boxFamily_squareIntervals _).2 ⟨by norm_num, by norm_num⟩
    have hle := hC _ ⟨((fun _ => (n : ℝ)), ![1 / 2, 1 / 2], ExtSimplex.vertex 0),
      ⟨show Real.sin (π * n) = 0 by rw [mul_comm]; exact Real.sin_nat_mul_pi n, hb⟩, rfl⟩
    have := (norm_le_pi_norm (fun _ : Fin 1 => (n : ℝ)) 0).trans hle
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at this
    linarith

/-! ### Transversality to the cuts -/

/-- The equation of the cylinder of radius `1/16` about the line of height `0` over `X = 1/8`. -/
def cylinderEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  p.1 0 ^ 2 + (p.2 0 - 1 / 8) ^ 2 - 1 / 256

/-- The derivative of the equation of the cylinder. -/
theorem fderiv_cylinderEquation (p u : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ cylinderEquation p u = 2 * p.1 0 * u.1 0 + 2 * (p.2 0 - 1 / 8) * u.2 0 := by
  have h : HasFDerivAt cylinderEquation
      ((2 * p.1 0) • heightForm + (2 * (p.2 0 - 1 / 8)) • abscissaForm) p := by
    have h1 := (heightForm.hasFDerivAt (x := p)).pow 2
    have h2 := ((abscissaForm.hasFDerivAt (x := p)).sub_const (1 / 8 : ℝ)).pow 2
    exact ((h1.add h2).sub_const (1 / 256 : ℝ)).congr_fderiv (by ext u <;> simp)
  rw [h.fderiv]
  simp

/-- The cylinder is smooth, bounded and regular, but not transversal to the cuts. -/
theorem not_isCutSurface_cylinder :
    ContDiff ℝ ∞ cylinderEquation ∧
      (∀ x ∈ levelSurface squareIntervals cylinderEquation, |x.1 0| ≤ 1 / 16) ∧
      (∀ x ∈ levelSurface squareIntervals cylinderEquation,
        ∃ u, fderiv ℝ cylinderEquation (x.1, x.2.1) u ≠ 0) ∧
      ¬ CutsOutSurface squareIntervals cylinderEquation := by
  refine ⟨by unfold cylinderEquation; fun_prop, fun x hx => ?_,
    fun x hx => ⟨((fun _ => x.1 0), ![x.2.1 0 - 1 / 8, 0]), ?_⟩, fun h => ?_⟩
  · have h0 : cylinderEquation (x.1, x.2.1) = 0 := hx.1
    simp only [cylinderEquation] at h0
    exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  · have h0 : cylinderEquation (x.1, x.2.1) = 0 := hx.1
    simp only [cylinderEquation] at h0
    rw [fderiv_cylinderEquation]
    simp only [Matrix.cons_val_zero]
    intro hc
    nlinarith
  · have hb : (((![3 / 16, 1 / 2] : Fin 2 → ℝ), ExtSimplex.vertex (0 : Fin 1)) :
        (Fin 2 → ℝ) × ExtSimplex 0) ∈ boxFamily squareIntervals :=
      (mem_boxFamily_squareIntervals _).2 ⟨by norm_num, by norm_num⟩
    obtain ⟨u, hu, hw⟩ := h.cut 0 (0 : Fin 2)
      ((0 : Fin 1 → ℝ), ![3 / 16, 1 / 2], ExtSimplex.vertex 0)
      ⟨show cylinderEquation ((0 : Fin 1 → ℝ), ![3 / 16, 1 / 2]) = 0 by
        norm_num [cylinderEquation], hb⟩
      (show (0 : ℝ) ≤ 3 / 16 by norm_num) (show (3 / 16 : ℝ) ≤ 1 / 4 by norm_num) ![1, 0]
    rw [fderiv_cylinderEquation, hw 0 le_rfl] at hu
    norm_num at hu

/-! ### Smoothness -/

/-- The equation of the sheet `H + X |X| = 0` about the middle. -/
def kinkEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  p.1 0 + (p.2 0 - 1 / 2) * |p.2 0 - 1 / 2|

/-- The derivative of the equation of the kinked sheet. -/
theorem hasFDerivAt_kinkEquation (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt kinkEquation (heightForm + (2 * |p.2 0 - 1 / 2|) • abscissaForm) p :=
  (heightForm.hasFDerivAt (x := p)).add
    ((hasDerivAt_mul_abs _).comp_hasFDerivAt p
      ((abscissaForm.hasFDerivAt (x := p)).sub_const (1 / 2 : ℝ)))

/-- The kinked sheet is once continuously differentiable, bounded, regular and transversal to the cuts, but not
smooth. -/
theorem not_isCutSurface_kink :
    ContDiff ℝ 1 kinkEquation ∧
      (∀ x ∈ levelSurface squareIntervals kinkEquation, |x.1 0| ≤ 1) ∧
      (∀ p : (Fin 1 → ℝ) × (Fin 2 → ℝ), fderiv ℝ kinkEquation p ((fun _ => 1), 0) ≠ 0) ∧
      (∀ p (w : Fin 2 → ℝ), ∃ u : (Fin 1 → ℝ) × (Fin 2 → ℝ),
        fderiv ℝ kinkEquation p u = 0 ∧ u.2 = w) ∧
      ¬ CutsOutSurface squareIntervals kinkEquation := by
  refine ⟨heightForm.contDiff.add (contDiff_one_mul_abs.comp
      (abscissaForm.contDiff.sub contDiff_const)), fun x hx => ?_, fun p => ?_,
    fun p w => ⟨((fun _ => -(2 * |p.2 0 - 1 / 2| * w 0)), w), ?_, rfl⟩, fun h => ?_⟩
  · obtain ⟨⟨hx0, hx1⟩, -⟩ := (mem_boxFamily_squareIntervals x.2).1 hx.2
    have h0 : x.1 0 = -((x.2.1 0 - 1 / 2) * |x.2.1 0 - 1 / 2|) := eq_neg_of_add_eq_zero_left hx.1
    rw [h0, abs_neg, abs_mul, abs_abs]
    have h1 : |x.2.1 0 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_one₀ h1 (abs_nonneg _) h1
  · rw [(hasFDerivAt_kinkEquation p).fderiv]
    simp
  · rw [(hasFDerivAt_kinkEquation p).fderiv]
    simp
  · have hline : ContDiff ℝ ∞ fun s : ℝ => kinkEquation (0, fun _ => s + 1 / 2) :=
      h.contDiff.comp (contDiff_const.prodMk (contDiff_pi.2 fun _ => by fun_prop))
    have hmul : ContDiff ℝ ∞ fun s : ℝ => s * |s| := by
      simpa [kinkEquation] using hline
    have hd : DifferentiableAt ℝ (deriv fun s : ℝ => s * |s|) 0 :=
      ((contDiff_infty_iff_deriv.1 hmul).2.differentiable (by simp)) 0
    rw [show deriv (fun s : ℝ => s * |s|) = fun s => 2 * |s| from
      funext fun s => (hasDerivAt_mul_abs s).deriv] at hd
    exact not_differentiableAt_abs_zero (by simpa using hd.const_mul (1 / 2 : ℝ))

end HigherBord
