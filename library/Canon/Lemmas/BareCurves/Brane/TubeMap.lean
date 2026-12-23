/-
The standard tube in the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.Brane.Parameter
import Canon.Lemmas.BareCurves.Brane.Range
import Canon.Lemmas.BareCurves.Brane.TubeRadius
import Canon.Lemmas.BareCurves.Tube.Covers

/-!
# The standard tube near a knot

The map `tubeMap` is a scaling of the coordinates of the standard tube, followed by the coordinates
of a tube around the knot with scaled fibres.

## Main definition

* `BareCurves.tubeScale c δ`: the scaling.

## Main results

* `BareCurves.form_fderiv_tubeScale`: the symplectic form.
* `BareCurves.fderiv_tubeScale_productStructure`: the almost complex structure.
* `BareCurves.exists_tubeScale_mem`: thin tubes lie near the knot.
* `BareCurves.scaledTube_mem_range_iff`: the points of the threefold.
-/

open KnotContact Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The scaling of the coordinates of the standard tube. -/
def tubeScale (c δ : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![radialPower c (z 0), δ * z 1, δ * z 2]

theorem tubeMap_eq (K : SpaceKnot) (N N' : ℝ → Space) (s β δ : ℝ) (z : tube) :
    tubeMap K N N' s β δ z = scaledTube K N N' s (tubeScale (s * β / Real.log 2) δ z) := by
  simp only [tubeMap, scaledTube, tubeScale, radialPower, mul_comm (z.1 0)]

section Scale

variable {c δ : ℝ} {z : Fin 3 → ℂ} (hz : z 0 ≠ 0)
include hz

theorem contDiffAt_tubeScale : ContDiffAt ℝ ∞ (tubeScale c δ) z := by
  have h (k : Fin 3) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => z k) z :=
    (contDiff_apply ℝ ℂ k).contDiffAt
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  exacts [ContDiffAt.comp z (f := fun z => z 0) (contDiffAt_radialPower c hz) (h 0),
    contDiffAt_const.mul (h 1), contDiffAt_const.mul (h 2)]

theorem fderiv_tubeScale (v : Fin 3 → ℂ) : fderiv ℝ (tubeScale c δ) z v =
    ![fderiv ℝ (radialPower c) (z 0) (v 0), δ * v 1, δ * v 2] := by
  have h (k : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) k z
  refine funext fun k => ?_
  refine (DFunLike.congr_fun (hasFDerivAt_pi'.1 ((contDiffAt_tubeScale hz).differentiableAt
    (by simp)).hasFDerivAt k).fderiv v).symm.trans ?_
  fin_cases k
  · exact DFunLike.congr_fun (HasFDerivAt.comp (f := fun z : Fin 3 → ℂ => z 0) z
      ((contDiffAt_radialPower c hz).differentiableAt (by simp)).hasFDerivAt (h 0)).fderiv v
  · exact DFunLike.congr_fun ((h 1).const_mul (δ : ℂ)).fderiv v
  · exact DFunLike.congr_fun ((h 2).const_mul (δ : ℂ)).fderiv v

/-- The symplectic form in the scaled coordinates. -/
theorem form_fderiv_tubeScale (v w : Fin 3 → ℂ) :
    let v' := fderiv ℝ (tubeScale c δ) z v
    let w' := fderiv ℝ (tubeScale c δ) z w
    (conj (v' 0) * w' 0).im / ‖tubeScale c δ z 0‖ ^ 2 +
        ((conj (v' 1) * w' 1).im + (conj (v' 2) * w' 2).im) =
      c * ((conj (v 0) * w 0).im / ‖z 0‖ ^ 2) +
        δ ^ 2 * ((conj (v 1) * w 1).im + (conj (v 2) * w 2).im) := by
  have h0 : ‖z 0‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : ‖radialPower c (z 0)‖ ≠ 0 := norm_ne_zero_iff.2 (radialPower_ne_zero c hz)
  have h2 (a b r : ℂ) : (conj (r * a) * (r * b)).im = ‖r‖ ^ 2 * (conj a * b).im := by
    rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  obtain ⟨a, ha⟩ : ∃ a, v 0 = z 0 * a := ⟨_, (mul_div_cancel₀ (v 0) hz).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, w 0 = z 0 * b := ⟨_, (mul_div_cancel₀ (w 0) hz).symm⟩
  simp only [fderiv_tubeScale hz, tubeScale, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ha, hb, fderiv_radialPower c hz, h2, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 h1), mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  simp
  ring

end Scale

/-- The product structure in the scaled coordinates. -/
theorem fderiv_tubeScale_productStructure {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (z : tube) (v : Fin 3 → ℂ) :
    fderiv ℝ (tubeScale c δ) z.1 (show Fin 3 → ℂ from productStructure c 1 z v) =
      Complex.I • fderiv ℝ (tubeScale c δ) z.1 v := by
  have hz := tube_apply_zero_ne_zero z
  obtain ⟨a, ha⟩ : ∃ a, v 0 = z.1 0 * a := ⟨_, (mul_div_cancel₀ (v 0) hz).symm⟩
  have h0 : (show Fin 3 → ℂ from productStructure c 1 z v) 0 = z.1 0 * stretch c a :=
    congrArg (z.1 0 * stretch c ·) (by simp [ha, inv_mul_cancel_left₀ hz])
  have h1 (k : Fin 3) (hk : k ≠ 0) :
      (show Fin 3 → ℂ from productStructure c 1 z v) k = Complex.I * v k :=
    (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] ℂ => A v) (if_neg hk)).trans
      (Complex.ext (by simp [stretch]) (by simp [stretch]))
  generalize (show Fin 3 → ℂ from productStructure c 1 z v) = w at h0 h1 ⊢
  rw [fderiv_tubeScale hz, fderiv_tubeScale hz, h0, h1 1 (by decide), h1 2 (by decide), ha,
    fderiv_radialPower c hz, fderiv_radialPower c hz]
  have h2 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  ext k
  fin_cases k
  · simp [stretch]
    linear_combination -(radialPower c (z.1 0) * a.im) * (mul_inv_cancel₀ h2 + Complex.I_sq)
  · simp [mul_left_comm]
  · simp [mul_left_comm]

/-- Thin tubes lie near the knot. -/
theorem exists_tubeScale_mem {K : SpaceKnot} {N N' : ℝ → Space} {s β δ : ℝ} (hs : 0 < s)
    (hβ : 0 < β) (hδ : IsTubeRadius K N N' δ) {V : Set Phase} (hV : IsOpen V)
    (hV' : ∀ t, ∀ y : Space, ‖y‖ ≤ 4 * β / ‖deriv (K 0) t‖ → (K 0 t, y) ∈ V) :
    ∃ δ₀ > 0, ∀ δ' ∈ Ioo 0 δ₀, ∀ z ∈ tube, tubeScale (s * β / Real.log 2) δ' z ∈ tubeDomain δ ∧
      scaledTube K N N' s (tubeScale (s * β / Real.log 2) δ' z) ∈ V := by
  have hc : 0 < s * β / Real.log 2 := div_pos (mul_pos hs hβ) (Real.log_pos one_lt_two)
  obtain ⟨c, hc'⟩ : ∃ c, c = s * β / Real.log 2 := ⟨_, rfl⟩
  rw [← hc'] at hc ⊢
  let O : Set (Fin 3 → ℂ) := tubeDomain δ ∩ scaledTube K N N' s ⁻¹' V
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage (fun z hz =>
    (hδ.hasFDerivAt_scaledTube s hz).1.continuousAt.continuousWithinAt) (isOpen_tubeDomain δ) hV
  let A : Set ℂ := {w | ‖w‖ ∈ Icc (1 / 2) 4}
  have hA (w) (hw : w ∈ A) : w ≠ 0 := fun h => by
    have := hw.1
    norm_num [h] at this
  have hA' : IsCompact A := (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun w hw => mem_closedBall_zero_iff.2 hw.2
  let C : Set (Fin 3 → ℂ) := (fun w => ![radialPower c w, 0, 0]) '' A
  have hC : IsCompact C := hA'.image_of_continuousOn fun w hw => by
    refine (continuousAt_pi.2 fun k => ?_).continuousWithinAt
    fin_cases k
    exacts [(contDiffAt_radialPower c (hA w hw)).continuousAt, continuousAt_const,
      continuousAt_const]
  have hCO : C ⊆ O := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := radialPower_ne_zero c (hA w hw)
    refine ⟨⟨h1, by simpa using hδ.pos, by simpa using hδ.pos⟩, ?_⟩
    have h2 := norm_pos_iff.2 (K.deriv_ne_zero 0 (radialPower c w).arg)
    have h3 : scaledTube K N N' s ![radialPower c w, 0, 0] = (K 0 (radialPower c w).arg,
        s⁻¹ • (Real.log ‖radialPower c w‖ / ‖deriv (K 0) (radialPower c w).arg‖ ^ 2) •
          deriv (K 0) (radialPower c w).arg) := by
      simp [scaledTube, tubePoint]
    refine mem_preimage.2 (h3 ▸ hV' _ _ ?_)
    have h4 : |Real.log ‖w‖| ≤ 2 * Real.log 2 := by
      have h5 := Real.log_le_log (by norm_num) hw.1
      have h6 := Real.log_le_log (norm_pos_iff.2 (hA w hw)) hw.2
      rw [one_div, Real.log_inv] at h5
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h6
      exact abs_le.2 ⟨by linarith [Real.log_pos one_lt_two], h6⟩
    have h7 : s⁻¹ * c = β / Real.log 2 := by
      rw [hc']
      field_simp
    rw [norm_radialPower c (hA w hw), Real.log_rpow (norm_pos_iff.2 (hA w hw)), norm_smul,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hc, abs_of_pos (pow_pos h2 2), le_div_iff₀ h2]
    generalize ‖deriv (K 0) (radialPower c w).arg‖ = k at h2
    calc s⁻¹ * (c * |Real.log ‖w‖| / k ^ 2 * k) * k = s⁻¹ * c * |Real.log ‖w‖| := by
          field_simp
      _ ≤ s⁻¹ * c * (2 * Real.log 2) := by gcongr
      _ = 2 * β := by
        rw [h7]
        field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ 4 * β := by linarith
  obtain ⟨ε, hε, h⟩ := hC.exists_thickening_subset_open hO hCO
  refine ⟨ε, hε, fun δ' hδ' z hz => h (mem_thickening_iff.2
    ⟨_, ⟨z 0, ⟨hz.1.1.le, hz.1.2.le⟩, rfl⟩, (dist_pi_lt_iff hε).2 fun k => ?_⟩)⟩
  have h1 {w : ℂ} (hw : ‖w‖ < 1) : ‖δ' * w‖ < ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ'.1.le]
    exact (mul_lt_of_lt_one_right hδ'.1 hw).trans hδ'.2
  fin_cases k
  · simpa [tubeScale] using hε
  · simpa [tubeScale] using h1 hz.2.1
  · simpa [tubeScale] using h1 hz.2.2

section Range

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

/-- The shifted conormal with another parameter of the knot, and scaled. -/
theorem IsParameter.smul_mem_knotConormal_iff (hφ : IsParameter K b φ K₁ β) (hs : s ≠ 0)
    {q : Phase} : ((q.1, s • q.2) : Phase) ∈ knotConormal K₁ (fun _ => s * β) ↔
      q ∈ knotConormal K b := by
  rw [← hφ.knotConormal_eq]
  exact exists_congr fun t => and_congr_right fun _ => by
    rw [real_inner_smul_left, mul_right_inj' hs]

/-- The points of the threefold in the coordinates of a tube with scaled fibres. -/
theorem scaledTube_mem_range_iff (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : s ≠ 0) (hδ : IsTubeRadius K₁ (N ∘ φ) (N' ∘ φ) δ) {z : Fin 3 → ℂ} (hz : z ∈ tubeDomain δ) :
    scaledTube K₁ (N ∘ φ) (N' ∘ φ) s z ∈ range (phaseBrane K b g N N') ↔
      (‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0) ∨
        (Real.log ‖z 0‖ = s * β ∧ (z 1).re = 0 ∧ (z 2).re = 0) := by
  rw [mem_range_phaseBrane h, ← hδ.snd_eq_zero_iff z hz,
    ← hδ.mem_knotConormal_iff (fun _ => s * β) (fun _ => rfl) z hz,
    ← hφ.smul_mem_knotConormal_iff hs]
  simp [scaledTube, hs]

end Range

end BareCurves
