/-
The equation of rectangles of nearby heights on one strip with two punctures.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation

/-!
# The equation of rectangles of nearby heights

A translation `t ↦ t + δ χ t` of the strip, `χ` one near `h` and zero near `0` and outside a
band, carries the strip without the punctures of heights `0`, `h` to that without those of
heights `0`, `h + δ`.  In a chart family `Φ` along the first, a rectangle of height `h + δ` is a
section `ξ` with `λ ξ_s + a ξ_t + b = 0`, `λ = 1 + δ χ'`, where `a`, `b` are read from the family
moved back.  As `λ ξ_s = ξ_s + δ χ' ξ_s`, this is the equation of the punctured strip for a family
with one more parameter `δ` plus a bounded bilinear term: the parameter `δ` is the height, and
the spaces do not change.

## Main definitions

* `FloerAnalysis.rectangleBandWeight`, `FloerAnalysis.bandPoint`: the translation.
* `FloerAnalysis.rectangleLead`, `FloerAnalysis.rectangleZero`: the coefficients.
* `FloerAnalysis.bandTerm`, `FloerAnalysis.rectangleEquation`: the equation.

## Main results

* `FloerAnalysis.half_le_bandSpeed`: for `|δ| < bandRadius h` the speed is at least one half.
* `FloerAnalysis.rectangleLead_zero`, `FloerAnalysis.rectangleZero_zero`,
  `FloerAnalysis.rectangleEquation_zero`: at `δ = 0` the equation of the family at the height `h`.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

/-! ### The translation -/

/-- The weight of the band about the height `h`: zero up to `h / 4` and from `3 h` on, one between
`h / 2` and `2 h`. -/
def rectangleBandWeight (h t : ℝ) : ℝ :=
  profile (2 * h) (3 * h) t * (1 - profile (h / 4) (h / 2) t)

variable {h : ℝ}

/-- The weight is smooth. -/
theorem contDiff_bandWeight : ContDiff ℝ ∞ (rectangleBandWeight h) :=
  (contDiff_profile _ _).mul (contDiff_const.sub (contDiff_profile _ _))

/-- The weight is zero outside the band. -/
theorem bandWeight_eq_zero (hh : 0 < h) {t : ℝ} (ht : t ≤ h / 4 ∨ 3 * h ≤ t) :
    rectangleBandWeight h t = 0 := by
  rcases ht with ht | ht
  · simp [rectangleBandWeight, profile_of_le (show h / 4 < h / 2 by linarith) ht]
  · simp [rectangleBandWeight, profile_of_ge (show 2 * h < 3 * h by linarith) ht]

/-- The weight is one inside the band. -/
theorem bandWeight_eq_one (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (h / 2) (2 * h)) :
    rectangleBandWeight h t = 1 := by
  simp [rectangleBandWeight, profile_of_le (show 2 * h < 3 * h by linarith) ht.2,
    profile_of_ge (show h / 4 < h / 2 by linarith) ht.1]

/-- The weight has compact support. -/
theorem hasCompactSupport_bandWeight (hh : 0 < h) : HasCompactSupport (rectangleBandWeight h) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := h / 4) (b := 3 * h))
    fun t ht => ?_
  by_contra hc
  rw [mem_Icc, not_and_or, not_le, not_le] at hc
  exact ht (bandWeight_eq_zero hh (hc.imp le_of_lt le_of_lt))

/-- The derivative of the weight is continuous and bounded. -/
theorem exists_bound_deriv_bandWeight (hh : 0 < h) :
    ∃ C, 0 ≤ C ∧ ∀ t, |deriv (rectangleBandWeight h) t| ≤ C := by
  obtain ⟨C, hC⟩ := ((contDiff_bandWeight (h := h)).continuous_deriv
    (by simp)).bounded_above_of_compact_support (hasCompactSupport_bandWeight hh).deriv
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun t => (Real.norm_eq_abs _).symm.trans_le (hC t)⟩

/-- The translation. -/
def bandPoint (h δ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, x.2 + δ * rectangleBandWeight h x.2)

/-- No translation for `δ = 0`. -/
@[simp]
theorem bandPoint_zero (h : ℝ) (x : ℝ × ℝ) : bandPoint h 0 x = x := by
  simp [bandPoint]

/-- The translation is smooth in `δ` and the point. -/
theorem contDiff_bandPoint (h : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => bandPoint h q.1 q.2 :=
  (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
    (contDiff_fst.mul ((contDiff_bandWeight).comp (contDiff_snd.comp contDiff_snd))))

/-- The speed of the translation along the strip. -/
def bandSpeed (h δ t : ℝ) : ℝ :=
  1 + δ * deriv (rectangleBandWeight h) t

/-- The translations used about the height `h`. -/
def bandRadius (h : ℝ) : ℝ :=
  min (h / 4) (1 / (2 * ((⨆ t, |deriv (rectangleBandWeight h) t|) + 1)))

/-- They are at most a quarter of the height. -/
theorem bandRadius_le (h : ℝ) : bandRadius h ≤ h / 4 :=
  min_le_left _ _

/-- There are translations other than zero. -/
theorem bandRadius_pos (hh : 0 < h) : 0 < bandRadius h := by
  have : 0 ≤ ⨆ t, |deriv (rectangleBandWeight h) t| := Real.iSup_nonneg fun t => abs_nonneg _
  exact lt_min (by linarith) (by positivity)

/-- **For these `δ` the translation has speed at least one half.** -/
theorem half_le_bandSpeed (hh : 0 < h) {δ : ℝ} (hδ : |δ| < bandRadius h) (t : ℝ) :
    1 / 2 ≤ bandSpeed h δ t := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_bandWeight hh
  set M := ⨆ t, |deriv (rectangleBandWeight h) t|
  have hM : |deriv (rectangleBandWeight h) t| ≤ M := le_ciSup ⟨C, forall_mem_range.2 hC⟩ t
  have h0 : 0 ≤ M := (abs_nonneg _).trans hM
  have h1 : |δ * deriv (rectangleBandWeight h) t| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |δ| * |deriv (rectangleBandWeight h) t| ≤ 1 / (2 * (M + 1)) * (M + 1) :=
          mul_le_mul (hδ.le.trans (min_le_right _ _)) (hM.trans (by linarith))
            (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
  unfold bandSpeed
  linarith [(abs_le.1 h1).1]

/-! ### The coefficients -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {P : Type*}

/-- The height and the point of the disc at a point of the fixed strip. -/
def rectanglePoint (h δ : ℝ) (x : ℝ × ℝ) : ℝ × ℂ :=
  (h + δ, trianglePoint (bandPoint h δ x))

/-- The coefficient of `∂ξ/∂t`, for families over rectangles with parameters and the height
`h + δ`, read at the height `h`. -/
def rectangleLead (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : TR.LeadCoeff d (P × ℝ) :=
  fun x z => GLUB.chartA Φ (fun _ => J z.1.1 (rectanglePoint h z.1.2 x)) (x, z.2)

/-- The term of order zero: that of the moved family and `δ χ'` times `(DΦ)⁻¹ Φ_s`. -/
def rectangleZero (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : TR.ZeroCoeff d (P × ℝ) :=
  fun x z => GLUB.chartB Φ (fun _ => J z.1.1 (rectanglePoint h z.1.2 x)) (x, z.2) +
    (z.1.2 * deriv (rectangleBandWeight h) x.2) • GLUB.chartB Φ (fun _ _ => 0) (x, z.2)

/-- At the height `h` the coefficient is that of the family there. -/
theorem rectangleLead_zero (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (x : ℝ × ℝ) (c : P) (v : Fin d → ℂ) :
    rectangleLead h Φ J x ((c, 0), v) = triangleLead Φ (fun c z => J c (h, z)) x (c, v) := by
  simp [rectangleLead, triangleLead, rectanglePoint]

/-- At the height `h` so is the term of order zero. -/
theorem rectangleZero_zero (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (x : ℝ × ℝ) (c : P) (v : Fin d → ℂ) :
    rectangleZero h Φ J x ((c, 0), v) = triangleZero Φ (fun c z => J c (h, z)) x (c, v) := by
  simp [rectangleZero, triangleZero, rectanglePoint]

/-! ### The equation -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

open Classical in
/-- A bounded weight `w (t)` times the scaled `∂ξ/∂s`. -/
def bandTerm (w : ℝ → ℝ) :
    Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  if hw : MemLp (fun x : ℝ × ℝ => w x.2) ⊤ (puncturedMeasure C) then
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).holderL
        (puncturedMeasure C) ⊤ p p (hw.toLp _)).comp
      ((((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL p _).comp
          (Submodule.subtypeL _))
  else 0

/-- **The equation of the rectangles of the heights `h + δ`**, at the parameters `(c, δ)` and the
sections of the strip without the punctures. -/
def rectangleEquation (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (z : (P × ℝ) × Punctured.PuncturedSections d hC p) : Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  Punctured.puncturedMap (rectangleLead h Φ J) (rectangleZero h Φ J) z +
    z.1.2 • bandTerm (deriv (rectangleBandWeight h)) z.2

/-- At the height `h` it is the equation of the family there. -/
theorem rectangleEquation_zero (h : ℝ) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (c : P) (ξ : Punctured.PuncturedSections d hC p) :
    rectangleEquation h Φ J ((c, 0), ξ) = Punctured.puncturedMap
      (triangleLead Φ fun c z => J c (h, z)) (triangleZero Φ fun c z => J c (h, z)) (c, ξ) := by
  have hj : (fun x => TR.jetExpr (rectangleLead h Φ J)
      (Punctured.scaledZero C (rectangleZero h Φ J)) x
        ((c, 0), (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) =
      fun x => TR.jetExpr (triangleLead Φ fun c z => J c (h, z))
        (Punctured.scaledZero C (triangleZero Φ fun c z => J c (h, z))) x
          (c, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := funext fun x => by
    simp only [TR.jetExpr, Punctured.scaledZero, rectangleLead_zero, rectangleZero_zero]
  classical
  have key : ∀ {F G : ℝ × ℝ → Fin d → ℂ}, F = G →
      (if h : MemLp F p (puncturedMeasure C) then h.toLp F else 0) =
        if h : MemLp G p (puncturedMeasure C) then h.toLp G else 0 := by
    rintro _ _ rfl
    rfl
  simp only [rectangleEquation, zero_smul, add_zero, Punctured.puncturedMap]
  exact key hj

/-- The weighted term is pointwise. -/
theorem coeFn_bandTerm {w : ℝ → ℝ} (hw : Continuous w) {B : ℝ} (hB : ∀ t, |w t| ≤ B)
    (ξ : Punctured.PuncturedSections d hC p) :
    bandTerm w ξ =ᵐ[puncturedMeasure C] fun x =>
      w x.2 • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 := by
  have hm : MemLp (fun x : ℝ × ℝ => w x.2) ⊤ (puncturedMeasure C) :=
    memLp_top_of_bound (hw.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB _))
  rw [bandTerm, dif_pos hm, ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.coeFn_holder _ _ _).trans ?_
  filter_upwards [hm.coeFn_toLp,
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).coeFn_compLpL
        (ξ : Lp (TR.Jet d) p (puncturedMeasure C))] with x h₁ h₂
  rw [h₁]
  exact congrArg (w x.2 • ·) h₂

end FloerAnalysis
