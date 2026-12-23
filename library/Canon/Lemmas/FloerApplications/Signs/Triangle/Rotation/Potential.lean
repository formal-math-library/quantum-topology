/-
Potentials of normal forms on the triangle under the cyclic symmetry.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates

/-!
# Potentials under the cyclic symmetry

The potential `S` turned by the automorphism is the conjugate of the derivative times the
potential at the image.  Turned, a potential with ends `a`, `b`, `c` has the ends `-c`, `a`, `-b`.

## Main definitions

* `FarFloer.Signs.rotatePotential`: the turned potential.

## Main results

* `FarFloer.Signs.cornerDeriv_corner`, `FarFloer.Signs.cornerDeriv_right`: the derivative in the
  coordinates of the middle corner.
* `FarFloer.Signs.IsTrianglePotential.rotate`: the ends of a turned potential.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv cornerExp)
open FloerAnalysis.Transverse (endMap)
open FarFloer.ContactIndependence (triangleStrip halfPlanePoint cornerPoint cornerDerivative scaleBy
  norm_halfPlanePoint halfPlanePoint_cornerPoint add_one_ne_zero sub_one_ne_zero)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The derivative `w / (1 - w)` of the automorphism at a point of the plane. -/
theorem cornerDeriv_eq (p : ℝ × ℝ) :
    cornerDeriv 0 (equivRealProdCLM.symm p) = halfPlanePoint p / (1 - halfPlanePoint p) := by
  rw [cornerDeriv, cornerExp_zero]

/-- The derivative of the automorphism is smooth on the triangle. -/
theorem contDiffOn_cornerDeriv :
    ContDiffOn ℝ ∞ (fun p => cornerDeriv 0 (equivRealProdCLM.symm p)) triangleStrip := fun p hp =>
  ((contDiff_halfPlanePoint.contDiffAt.mul
    ((contDiffAt_const.sub contDiff_halfPlanePoint.contDiffAt).inv
      (sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => cornerDeriv_eq x)).contDiffWithinAt

/-- Composed with the coordinates of the middle corner the derivative is `1 / (1 + u)`, `u` the
inverse of the half plane point. -/
theorem cornerDeriv_corner {q : ℝ × ℝ} (hq : q.2 < 0) :
    cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q)) * cornerDerivative q =
      (1 + (halfPlanePoint q)⁻¹)⁻¹ := by
  rw [cornerDeriv_eq, halfPlanePoint_cornerPoint hq, cornerDerivative]
  have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have h1 := add_one_ne_zero hq
  have h2 := sub_one_ne_zero hq
  rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  rw [show 1 - (halfPlanePoint q - 1) / (halfPlanePoint q + 1) = 2 / (halfPlanePoint q + 1) by
    field_simp; ring]
  field_simp

/-- The three derivatives along an orbit multiply to one. -/
theorem cornerDeriv_mul_three {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    cornerDeriv 0 (equivRealProdCLM.symm p) *
      cornerDeriv 0 (equivRealProdCLM.symm (cornerCoord p)) *
        cornerDeriv 0 (equivRealProdCLM.symm (cornerCoord (cornerCoord p))) = 1 := by
  have h₁ := mapsTo_cornerCoord hp
  rw [cornerDeriv_eq, cornerDeriv_eq, cornerDeriv_eq, halfPlanePoint_cornerCoord h₁,
    halfPlanePoint_cornerCoord hp]
  have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 - halfPlanePoint p ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm
  rw [show 1 - (1 - halfPlanePoint p)⁻¹ = -halfPlanePoint p / (1 - halfPlanePoint p) by
    field_simp; ring, inv_div,
    show 1 - (1 - halfPlanePoint p) / -halfPlanePoint p = (halfPlanePoint p)⁻¹ by
    field_simp; ring]
  field_simp

/-- Where the automorphism lands at the middle corner its derivative is `2 / (w - 2)` times that
of the coordinates there, `w` the half plane point. -/
theorem cornerDeriv_right {p q : ℝ × ℝ} (hp : p ∈ triangleStrip) (hq : q.2 < 0)
    (h : cornerCoord p = cornerPoint q) :
    halfPlanePoint p ≠ 2 ∧ cornerDeriv 0 (equivRealProdCLM.symm p) =
      2 / (halfPlanePoint p - 2) * cornerDerivative q := by
  have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 - halfPlanePoint p ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm
  have h2 := add_one_ne_zero hq
  have hw : halfPlanePoint q = 1 - 2 / halfPlanePoint p := by
    have e := congrArg halfPlanePoint h
    rw [halfPlanePoint_cornerCoord hp, halfPlanePoint_cornerPoint hq, eq_div_iff h2] at e
    field_simp at e ⊢
    linear_combination e
  have hne : halfPlanePoint p ≠ 2 := fun e => by
    rw [e, div_self two_ne_zero, sub_self] at hw
    exact Complex.exp_ne_zero _ hw
  refine ⟨hne, ?_⟩
  rw [cornerDeriv_eq, cornerDerivative, hw]
  have h3 : halfPlanePoint p - 2 ≠ 0 := sub_ne_zero.2 hne
  rw [show (1 - 2 / halfPlanePoint p) ^ 2 - 1 =
    4 * (1 - halfPlanePoint p) / halfPlanePoint p ^ 2 by field_simp; ring]
  field_simp
  norm_num

/-- The field of multiplications by a varying number with a limit has the limit. -/
theorem endLimit_scaleBy {f : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {σ : ℤˣ} (h : EndLimit f l σ) :
    EndLimit (fun p => scaleBy (conj (f p)) (FloerAnalysis.Gauge.mulI d))
      (fun s => scaleBy (conj (l s)) (FloerAnalysis.Gauge.mulI d)) σ :=
  h.comp_contDiff (Φ := fun z : ℂ => scaleBy (conj z) (FloerAnalysis.Gauge.mulI d))
    (((reCLM.contDiff.comp conjCLE.contDiff).smul contDiff_const).add
      ((imCLM.contDiff.comp conjCLE.contDiff).smul contDiff_const))

/-- In the structure `i` multiplications compose by multiplying the numbers. -/
theorem scaleBy_mulI_comp (z w : ℂ) :
    (scaleBy z (FloerAnalysis.Gauge.mulI d)).comp (scaleBy w (FloerAnalysis.Gauge.mulI d)) =
      scaleBy (z * w) (FloerAnalysis.Gauge.mulI d) :=
  ContinuousLinearMap.ext fun v => by simp [scaleBy_mulI_apply, mul_smul]

/-- The automorphism's derivative tends to `-1` at the end `t → -∞`. -/
theorem endLimit_cornerDeriv_left :
    EndLimit (fun p => cornerDeriv 0 (equivRealProdCLM.symm p)) (fun _ => -1) (-1) := by
  have hV : IsOpen {a : ℝ × ℂ | a.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
  have hΦ : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => -(1 - a.2)⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ {a : ℝ × ℂ | a.2 ≠ 1}) := fun a ha =>
    (((contDiffAt_const.sub contDiffAt_snd).inv (sub_ne_zero.2
      (Ne.symm ha.2))).neg).contDiffWithinAt
  refine ((endLimit_inv_halfPlanePoint.comp hV hΦ fun _ _ => zero_ne_one).congr_limit
    fun _ _ => by simp).congr (T₀ := 1) fun p _ _ => ?_
  have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
  rw [cornerDeriv_eq]
  simp only
  rw [← inv_neg, show -(1 - (halfPlanePoint p)⁻¹) = (1 - halfPlanePoint p) / halfPlanePoint p by
    field_simp; ring, inv_div]

/-- The factor `1 / (1 + u)` tends to one at the middle corner. -/
theorem endLimit_corner_ratio :
    EndLimit (fun q => (1 + (halfPlanePoint q)⁻¹)⁻¹) (fun _ => 1) (-1) := by
  have hV : IsOpen {a : ℝ × ℂ | a.2 ≠ -1} := isOpen_ne_fun continuous_snd continuous_const
  have hΦ : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => (1 + a.2)⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ {a : ℝ × ℂ | a.2 ≠ -1}) := fun a ha =>
    ((contDiffAt_const.add contDiffAt_snd).inv
      fun h => ha.2 (eq_neg_of_add_eq_zero_right h)).contDiffWithinAt
  exact (endLimit_inv_halfPlanePoint.comp hV hΦ fun _ _ => by simp).congr_limit
    fun _ _ => by simp

/-- The factor `2 / (w - 2)` tends to `-1` late in the strip. -/
theorem endLimit_right_ratio :
    EndLimit (fun p => 2 / (halfPlanePoint p - 2)) (fun _ => -1) 1 := by
  have hV : IsOpen {a : ℝ × ℂ | a.2 ≠ 2} := isOpen_ne_fun continuous_snd continuous_const
  have hΦ : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => 2 / (a.2 - 2))
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ {a : ℝ × ℂ | a.2 ≠ 2}) := fun a ha =>
    (contDiffAt_const.mul ((contDiffAt_snd.sub contDiffAt_const).inv
      (sub_ne_zero.2 ha.2))).contDiffWithinAt
  exact (endLimit_halfPlanePoint.comp hV hΦ fun _ _ => by simp).congr_limit
    fun _ _ => by norm_num

/-- Minus the multiplication by `i` with speeds has the opposite speeds. -/
theorem scaleBy_neg_one_comp_diagI (a : Fin d → ℝ) :
    (scaleBy (conj (-1 : ℂ)) (FloerAnalysis.Gauge.mulI d)).comp (diagI a) = diagI (-a) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [scaleBy_mulI_apply, diagI, FloerAnalysis.CR.diagTerm]

/-- The potential turned by the automorphism. -/
def rotatePotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (scaleBy (conj (cornerDeriv 0 (equivRealProdCLM.symm p))) (FloerAnalysis.Gauge.mulI d)).comp
    (S (cornerCoord p))

/-- The turned potential is smooth. -/
theorem contDiffOn_rotatePotential (hS : ContDiffOn ℝ ∞ S triangleStrip) :
    ContDiffOn ℝ ∞ (rotatePotential S) triangleStrip := by
  have hc := conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn contDiffOn_cornerDeriv
  exact (((reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
    ((imCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const)).clm_comp
    (hS.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord)

/-- **The ends of a turned potential.** -/
theorem IsTrianglePotential.rotate (hS : IsTrianglePotential a b c S) :
    IsTrianglePotential (-c) a (-b) (rotatePotential S) := by
  have hE : ∀ σ : ℤˣ, endRegion σ 0 ⊆ triangleStrip := fun σ p hp =>
    ⟨hp.1, fun h => by simpa [mem_singleton_iff.1 h] using hp.2⟩
  have hl := endLimit_of_convergesAtEnd (hS.contDiffOn.mono (hE (-1))) contDiffOn_const hS.left
  have hr := endLimit_of_convergesAtEnd (hS.contDiffOn.mono (hE 1)) contDiffOn_const hS.right
  have hc := endLimit_of_convergesAtEnd (R := 0)
    ((contDiffOn_cornerPotential hS.contDiffOn).mono fun q hq => ⟨hq.1, by simpa using hq.2⟩)
    contDiffOn_const hS.corner
  refine ⟨contDiffOn_rotatePotential hS.contDiffOn, ?_, ?_, ?_⟩
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
    have hSR := hr.comp_near (η := -1) (σ := -1) he (v := (1, 0))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := cornerCoord) fun p hp ht => by
        obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
    exact (((endLimit_scaleBy (d := d) endLimit_cornerDeriv_left).mul hSR).congr_limit
      fun _ _ => (scaleBy_neg_one_comp_diagI c).symm).convergesAtEnd
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    have hSR := hl.comp_near (η := 1) (σ := -1) he (v := (0, Real.log 2 / π))
      (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
    refine ((((endLimit_scaleBy (d := d) endLimit_corner_ratio).mul hSR).congr (T₀ := 1)
      fun q _ ht => ?_).congr_limit fun s _ => ?_).convergesAtEnd
    · have hq : q.2 < 0 := by simp at ht; linarith
      simp only [cornerPotential, rotatePotential, ← ContinuousLinearMap.comp_assoc,
        scaleBy_mulI_comp]
      rw [← map_mul, mul_comm, cornerDeriv_corner hq]
      rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [scaleBy_mulI_apply]
  · obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
    have hSR := hc.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / π)))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) fun p hp ht => by
        obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simp, hs⟩
    refine ((((endLimit_scaleBy (d := d) endLimit_right_ratio).mul hSR).congr (T₀ := T)
      fun p hp ht => ?_).congr_limit fun s _ => (scaleBy_neg_one_comp_diagI b).symm).convergesAtEnd
    obtain ⟨hpt, -, hq, he'⟩ := hΦ p hp (by simpa using ht)
    simp only [rotatePotential, cornerPotential, Function.comp_apply, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp, ← map_mul]
    rw [he', (cornerDeriv_right hpt hq he').2]

end FarFloer.Signs
