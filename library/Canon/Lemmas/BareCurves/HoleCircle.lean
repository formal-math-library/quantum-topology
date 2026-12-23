/-
The new boundary of a curve with a hole.
-/
import Canon.Lemmas.BareCurves.EdgeCoordinate
import Canon.Lemmas.BareCurves.Neck.Commute

/-!
# The new boundary of a curve with a hole

The boundary of the hole is a round circle in flat coordinates, and it runs clockwise.

## Main results

* `BareCurves.Hole.path_circle`: the circle.
* `BareCurves.Hole.exists_mfderiv_circle`: its direction.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The points of a circle. -/
theorem norm_sq_circle {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖(⟨√r * Real.cos t, √r * Real.sin (-t)⟩ : ℂ)‖ ^ 2 = r := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Real.sin_neg]
  linear_combination √r ^ 2 * Real.sin_sq_add_cos_sq t + Real.sq_sqrt hr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {J₀ : ℝ → EndoField E X} {t₀ r : ℝ} {M : Type} {i : M → X}
  {u : BareMap (range i)} (B : Hole J₀ i t₀ u)

/-- The new boundary of a curve with a hole is a round circle in flat coordinates. -/
theorem Hole.chart_circle (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ} (ha : ‖a‖ ^ 2 = r) :
    ‖a‖ < B.radius ∧ B.path r (B.disc a) = (B.curve r).toFun (B.map r (B.disc a)) ∧
      (r, (B.curve r).toFun (B.map r (B.disc a))) ∈ B.region ∧
      B.chart r ((B.curve r).toFun (B.map r (B.disc a))) =
        ![((2 * a.re : ℝ) : ℂ), ((2 * a.im : ℝ) : ℂ), 0] := by
  have ha' : ‖a‖ < B.radius := lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (ha.trans_lt hr.2)
  obtain ⟨h1, h2, h3⟩ := B.chart_curve hr ha' ha.ge
  have h4 : r / a = (starRingEnd ℂ) a := by
    rw [← ha, Complex.ofReal_pow, ← Complex.conj_mul', mul_div_cancel_right₀]
    rintro rfl
    rw [norm_zero] at ha
    linarith [hr.1]
  refine ⟨ha', h1, h2, h3.trans ?_⟩
  rw [h4, Complex.add_conj, Complex.sub_conj]
  congr 2
  linear_combination -((2 * a.im : ℝ) : ℂ) * Complex.I_sq

/-- A parameter of the new boundary, which runs clockwise. -/
theorem Hole.path_circle (hr : r ∈ Ioo 0 (B.radius ^ 2)) (t : ℝ) :
    (r, B.path r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩)) ∈ B.region ∧
      B.chart r (B.path r (B.disc ⟨√r * Real.cos t, √r * Real.sin (-t)⟩)) =
        ![((2 * (√r * Real.cos t) : ℝ) : ℂ), ((2 * (√r * Real.sin (-t)) : ℝ) : ℂ), 0] := by
  obtain ⟨-, h1, h2, h3⟩ := B.chart_circle hr (norm_sq_circle hr.1.le t)
  rw [h1]
  exact ⟨h2, h3⟩

/-- **The direction of the new boundary** of a curve with a hole. -/
theorem Hole.exists_mfderiv_circle (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ} (ha : ‖a‖ ^ 2 = r) :
    ∃ s > (0 : ℝ), (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart r)
      ((B.curve r).toFun (B.map r (B.disc a)))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (B.curve r).toFun (B.map r (B.disc a))
        (EuclideanSpace.single 1 (1 : ℝ)))) = s • ![(a.im : ℂ), -a.re, 0] := by
  obtain ⟨hv, hv'⟩ := B.isEdgeHolomorphic r hr
  obtain ⟨-, -, hvi, -⟩ := B.isClean r hr
  obtain ⟨ha', -, hpU, hφp⟩ := B.chart_circle hr ha
  have hmem := B.disc_notMem hr ha' ha.ge
  have hnear : ∀ᶠ q in 𝓝 (B.map r (B.disc a)), B.chart r ((B.curve r).toFun q) 0 ^ 2 +
      B.chart r ((B.curve r).toFun q) 1 ^ 2 = 4 * r ∧ B.chart r ((B.curve r).toFun q) 2 = 0 ∧
      4 * r ≤ ‖B.chart r ((B.curve r).toFun q) 0 +
        Complex.I * B.chart r ((B.curve r).toFun q) 1‖ ^ 2 := by
    have h1 := B.eventually_exists_eq hr.1 hr.2 ⟨B.radius_pos, le_rfl⟩
      (p := B.map r (B.disc a)) fun ⟨x, hx, hxp⟩ => by
        refine hx ⟨a, mem_ball_zero_iff.2 ha', ((B.bijOn_map r hr).injOn ?_ hmem hxp).symm⟩
        exact fun ⟨b, hb, hbx⟩ => hx ⟨b, mem_ball_zero_iff.2
          (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (lt_trans hb hr.2)), hbx⟩
    filter_upwards [h1] with q ⟨b, hb, hb', hq⟩
    obtain ⟨-, -, h2⟩ := B.chart_curve hr hb' hb
    have h0 : b ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hb
      linarith [hr.1]
    rw [← hq, h2]
    have h3 : b * (r / b) = r := mul_div_cancel₀ _ h0
    refine ⟨?_, rfl, ?_⟩
    · show (b + r / b) ^ 2 + (-Complex.I * (b - r / b)) ^ 2 = 4 * r
      linear_combination (b - r / b) ^ 2 * Complex.I_sq + 4 * h3
    · have h4 : b + r / b + Complex.I * (-Complex.I * (b - r / b)) = 2 * b := by
        linear_combination -(b - r / b) * Complex.I_sq
      show 4 * r ≤ ‖b + r / b + Complex.I * (-Complex.I * (b - r / b))‖ ^ 2
      rw [h4, norm_mul, Complex.norm_ofNat]
      linarith
  have hpb : B.map r (B.disc a) ∈ (𝓡∂ 2).boundary (B.curve r).carrier :=
    (B.map_mem_boundary_iff r hr _ hmem).2 (.inr ⟨a, ha, rfl⟩)
  generalize hp : B.map r (B.disc a) = p at *
  have hφ := (B.isFlatChart.mdifferentiableAt hpU).hasMFDerivAt
  have hvp := (hv.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
  let D : E →L[ℝ] (Fin 3 → ℂ) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (B.chart r) ((B.curve r).toFun p)
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (B.curve r).toFun p
  have hD : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => B.chart r ((B.curve r).toFun q)) p
      (D.comp D') := hφ.comp p hvp
  have h0 : D (D' (EuclideanSpace.single 0 1)) = Complex.I • D (D' (EuclideanSpace.single 1 1)) :=
    (congrArg D (hv' p hpb)).trans (B.isFlatChart.mfderiv_structure _ hpU _)
  let P (k : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj k
  let h (q : (B.curve r).carrier) : Fin 3 → ℂ := B.chart r ((B.curve r).toFun q)
  have hp0 : h p 0 = (2 * a.re : ℝ) ∧ h p 1 = (2 * a.im : ℝ) :=
    ⟨congrFun hφp 0, congrFun hφp 1⟩
  let w : Fin 3 → ℂ := D (D' (EuclideanSpace.single 1 1))
  have h1 : h p 0 * w 0 + h p 1 * w 1 = 0 := by
    have h2 := (((P 0).hasFDerivAt.pow 2).add ((P 1).hasFDerivAt.pow 2)).hasMFDerivAt.comp p hD
    have h3 := hasMFDerivAt_unique (h2.congr_of_eventuallyEq (hnear.mono fun q hq => hq.1.symm))
      (hasMFDerivAt_const (4 * r : ℂ) p)
    have h4 : (2 • h p 0 ^ 1) • w 0 + (2 • h p 1 ^ 1) • w 1 = 0 :=
      DFunLike.congr_fun h3 (EuclideanSpace.single 1 (1 : ℝ))
    simp only [nsmul_eq_mul, pow_one, smul_eq_mul] at h4
    push_cast at h4
    linear_combination h4 / 2
  have h2 : w 2 = 0 := by
    have h2 := (P 2).hasMFDerivAt.comp p hD
    have h3 := hasMFDerivAt_unique (h2.congr_of_eventuallyEq (hnear.mono fun q hq => hq.2.1.symm))
      (hasMFDerivAt_const (0 : ℂ) p)
    exact DFunLike.congr_fun h3 (EuclideanSpace.single 1 (1 : ℝ))
  have h3 {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
      0 ≤ a.re * (D (D' x) 0 + Complex.I * D (D' x) 1).re +
        a.im * (D (D' x) 0 + Complex.I * D (D' x) 1).im := by
    let A : (Fin 3 → ℂ) →L[ℝ] ℂ := P 0 + Complex.I • P 1
    have hA : A (h p) = 2 * a := by
      show h p 0 + Complex.I * h p 1 = 2 * a
      rw [hp0.1, hp0.2]
      apply Complex.ext <;> simp
    have h3 := A.hasFDerivAt.norm_sq.hasMFDerivAt.comp p hD
    have h4 := mfderiv_nonneg_of_eventually_le h3.mdifferentiableAt (hnear.mono fun q hq => by
      show ‖A (h p)‖ ^ 2 ≤ ‖A (h q)‖ ^ 2
      rw [hA, norm_mul, Complex.norm_ofNat]
      refine le_trans (le_of_eq ?_) hq.2.2
      linear_combination 4 * ha) hx
    rw [h3.mfderiv] at h4
    have h5 : (0 : ℝ) ≤ 2 * inner ℝ (A (h p)) (A (D (D' x))) := by
      refine h4.trans_eq ?_
      show (2 • (innerSL ℝ (A (h p))).comp A) (D (D' x)) = _
      rw [two_smul, two_mul]
      rfl
    rw [hA, Complex.inner] at h5
    have h6 : (A (D (D' x)) * (starRingEnd ℂ) (2 * a)).re =
        2 * (a.re * (A (D (D' x))).re + a.im * (A (D (D' x))).im) := by
      simp
      ring
    rw [h6] at h5
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h5 two_pos) two_pos
  have h4 := h3 (x := EuclideanSpace.single 1 1) (by simp)
  have h5 := h3 (x := -EuclideanSpace.single 1 1) (by simp)
  have h6 := h3 (x := EuclideanSpace.single 0 1) (by simp)
  rw [h0] at h6
  rw [map_neg, map_neg] at h5
  change 0 ≤ a.re * (w 0 + Complex.I * w 1).re + a.im * (w 0 + Complex.I * w 1).im at h4
  change 0 ≤ a.re * (-w 0 + Complex.I * -w 1).re + a.im * (-w 0 + Complex.I * -w 1).im at h5
  change 0 ≤ a.re * (Complex.I * w 0 + Complex.I * (Complex.I * w 1)).re +
    a.im * (Complex.I * w 0 + Complex.I * (Complex.I * w 1)).im at h6
  have h7 := congrArg Complex.re h1
  have h8 := congrArg Complex.im h1
  rw [hp0.1, hp0.2] at h7 h8
  simp at h4 h5 h6 h7 h8
  have h9 : a.re ^ 2 + a.im ^ 2 = r := by
    rw [← ha, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h10 : a.im * (w 0).im - a.re * (w 1).im = 0 := by linarith
  have hr0 := hr.1
  have h11 : (w 0).im = 0 := by
    have h12 : r * (w 0).im = 0 := by
      linear_combination a.im * h10 + a.re / 2 * h8 - (w 0).im * h9
    exact (mul_eq_zero.1 h12).resolve_left hr0.ne'
  have h12 : (w 1).im = 0 := by
    have h12 : r * (w 1).im = 0 := by
      linear_combination -a.re * h10 + a.im / 2 * h8 - (w 1).im * h9
    exact (mul_eq_zero.1 h12).resolve_left hr0.ne'
  let s := (a.im * (w 0).re - a.re * (w 1).re) / r
  have hw : w = s • ![(a.im : ℂ), -a.re, 0] := by
    ext k
    fin_cases k
    · refine Complex.ext ?_ ?_
      · show (w 0).re = _
        simp [s]
        field_simp
        linear_combination a.re / 2 * h7 - (w 0).re * h9
      · show (w 0).im = _
        simp [h11]
    · refine Complex.ext ?_ ?_
      · show (w 1).re = _
        simp [s]
        field_simp
        linear_combination a.im / 2 * h7 - (w 1).re * h9
      · show (w 1).im = _
        simp [h12]
    · exact h2.trans (by simp)
  refine ⟨s, lt_of_le_of_ne' ?_ fun hs => ?_, hw⟩
  · refine div_nonneg ?_ hr0.le
    rw [h11, h12] at h6
    linarith
  · rw [hs, zero_smul] at hw
    have h13 := (injective_iff_map_eq_zero D').1 (hvi p) _
      ((injective_iff_map_eq_zero D).1 (B.isFlatChart.injective_mfderiv _ hpU) _ hw)
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h13

end BareCurves
