/-
Quadratic functions that are changed near the axis.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Canon.Lemmas.EmbeddedContact.Flat.Framed

/-!
# Quadratic functions that are changed near the axis

Let the functions `H` and `K` on `ℝ × ℂ` be quadratic in the second variable.  The function that is
`K` for `‖z‖ ≤ δ` and `H` for `‖z‖ ≥ 2 δ` has a gradient near that of `H` if the coefficients of `K`
are near those of `H`, uniformly in `δ`.

## Main results

* `EmbeddedContact.Flat.gradient_quadratic`: the gradient of quadratic functions.
* `EmbeddedContact.Flat.exists_narrowed_bounds`: the bounds.
-/

open Complex Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {H K : ℝ × ℂ → ℝ} {δ : ℝ}

theorem contDiff_narrowed (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (δ : ℝ) :
    ContDiff ℝ ∞ (narrowed δ H K) :=
  hK.add (((contDiff_cutoff δ).comp contDiff_snd).mul (hH.sub hK))

theorem narrowed_eq (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 2 * δ ≤ ‖p.2‖) : narrowed δ H K p = H p := by
  change K p + cutoff δ p.2 * _ = _
  rw [cutoff_eq_one hδ hp, one_mul, add_sub_cancel]

theorem narrowed_eq_of_norm_le (hδ : 0 < δ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ δ) :
    narrowed δ H K p = K p := by
  change K p + cutoff δ p.2 * _ = _
  rw [cutoff_eq_zero hδ hp, zero_mul, add_zero]

variable {B B' : ℝ → ℂ →L[ℝ] ℂ}

theorem contDiff_quadratic (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (quadratic B) :=
  (contDiff_snd.inner ℝ ((hB.comp contDiff_fst).clm_apply contDiff_snd)).div_const 2

theorem hasFDerivAt_quadratic (hB : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) (t : ℝ) (z : ℂ) :
    HasFDerivAt (fun w => quadratic B (t, w)) (innerSL ℝ (B t z)) z := by
  have h1 := ((hasFDerivAt_id z).inner ℝ (B t).hasFDerivAt).mul_const (2 : ℝ)⁻¹
  simp only [quadratic, div_eq_mul_inv]
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h2 : ⟪v, B t z⟫ = ⟪B t z, v⟫ := real_inner_comm _ _
  simp [h2, ← hB]
  ring

/-- The gradient of a quadratic function. -/
theorem gradient_quadratic (hB : ∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) (t : ℝ) (z : ℂ) :
    gradient (fun w => quadratic B (t, w)) z = B t z :=
  HasGradientAt.gradient (hasFDerivAt_quadratic hB t z)

/-- Quadratic functions vanish on the axis to the second order. -/
theorem fderiv_quadratic (hB : ContDiff ℝ ∞ B) (t : ℝ) : fderiv ℝ (quadratic B) (t, 0) = 0 := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => B p.1 p.2) _ (t, 0) :=
    ((((hB.comp contDiff_fst).clm_apply contDiff_snd).differentiable (by simp)) (t, 0)).hasFDerivAt
  have h2 := (hasFDerivAt_snd.inner ℝ h1).mul_const (2 : ℝ)⁻¹
  have h3 : quadratic B = fun p => ⟪p.2, B p.1 p.2⟫ * 2⁻¹ :=
    funext fun p => div_eq_mul_inv _ _
  rw [h3, h2.fderiv]
  ext v <;> simp

/-- **The bounds for the gradient** of the changed functions. -/
theorem exists_narrowed_bounds : ∃ c, 0 < c ∧ ∀ {B B' : ℝ → ℂ →L[ℝ] ℂ},
    (∀ t v w, ⟪B t v, w⟫ = ⟪v, B t w⟫) → (∀ t v w, ⟪B' t v, w⟫ = ⟪v, B' t w⟫) → ∀ {D δ : ℝ},
    0 < δ → ∀ t, ‖B t - B' t‖ ≤ D → ∀ z,
      ‖gradient (fun w => narrowed δ (quadratic B) (quadratic B') (t, w)) z - B t z‖ ≤
        c * D * ‖z‖ ∧
      |⟪z, gradient (fun w => narrowed δ (quadratic B) (quadratic B') (t, w)) z⟫ / 2 -
        narrowed δ (quadratic B) (quadratic B') (t, z)| ≤ c * D * δ ^ 2 := by
  obtain ⟨S, hS0, hS⟩ := exists_norm_fderiv_cutoff_le
  refine ⟨1 + S, by positivity, fun {B B'} hB hB' {D δ} hδ t hD z => ?_⟩
  have hχ := ((contDiff_cutoff δ).differentiable (by simp) z).hasFDerivAt
  have h1 : HasGradientAt (fun w => narrowed δ (quadratic B) (quadratic B') (t, w))
      (B' t z + (cutoff δ z • (B t z - B' t z) +
        (quadratic B (t, z) - quadratic B' (t, z)) • gradient (cutoff δ) z)) z := by
    refine ((hasFDerivAt_quadratic hB' t z).add (hχ.mul ((hasFDerivAt_quadratic hB t z).sub
      (hasFDerivAt_quadratic hB' t z)))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [map_add, map_add, map_smul, map_smul, map_sub, gradient,
      LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h2 : ‖gradient (cutoff δ) z‖ * ‖z‖ ≤ S := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact hS δ hδ z
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hσ0 : 0 ≤ cutoff δ z := Real.smoothTransition.nonneg _
  have hσ1 : cutoff δ z ≤ 1 := Real.smoothTransition.le_one _
  have h3 : ‖B t z - B' t z‖ ≤ D * ‖z‖ := (B t - B' t).le_of_opNorm_le hD z
  have h4 : quadratic B (t, z) - quadratic B' (t, z) = ⟪z, B t z - B' t z⟫ / 2 := by
    rw [inner_sub_right, sub_div]
    rfl
  have h5 : |⟪z, B t z - B' t z⟫| ≤ ‖z‖ * (D * ‖z‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  rw [h1.gradient, h4]
  constructor
  · have h6 : B' t z + (cutoff δ z • (B t z - B' t z) + (⟪z, B t z - B' t z⟫ / 2) •
        gradient (cutoff δ) z) - B t z = (⟪z, B t z - B' t z⟫ / 2) • gradient (cutoff δ) z -
          (1 - cutoff δ z) • (B t z - B' t z) := by
      module
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hσ1), abs_div,
      abs_two]
    calc _ ≤ ‖z‖ * (D * ‖z‖) / 2 * ‖gradient (cutoff δ) z‖ + 1 * (D * ‖z‖) := by
          gcongr
          linarith
      _ = D * ‖z‖ * (‖gradient (cutoff δ) z‖ * ‖z‖) / 2 + D * ‖z‖ := by ring
      _ ≤ D * ‖z‖ * S / 2 + D * ‖z‖ := by gcongr
      _ ≤ _ := by
        have : 0 ≤ D * ‖z‖ * S := by positivity
        linarith
  · have h6 : narrowed δ (quadratic B) (quadratic B') (t, z) =
        ⟪z, B' t z⟫ / 2 + cutoff δ z * (⟪z, B t z - B' t z⟫ / 2) := by
      rw [← h4]
      rfl
    have h7 : ⟪z, B' t z + (cutoff δ z • (B t z - B' t z) + (⟪z, B t z - B' t z⟫ / 2) •
        gradient (cutoff δ) z)⟫ / 2 - narrowed δ (quadratic B) (quadratic B') (t, z) =
          ⟪z, B t z - B' t z⟫ * ⟪z, gradient (cutoff δ) z⟫ / 4 := by
      rw [h6, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    rw [h7]
    rcases le_or_gt ‖z‖ (2 * δ) with hz | hz
    · rw [abs_div, abs_mul]
      have h8 := (abs_real_inner_le_norm z (gradient (cutoff δ) z)).trans
        (mul_comm _ _ |>.trans_le h2)
      calc _ ≤ ‖z‖ * (D * ‖z‖) * S / |4| := by gcongr
        _ = D * ‖z‖ ^ 2 * S / 4 := by
          rw [abs_of_pos four_pos]
          ring
        _ ≤ D * (2 * δ) ^ 2 * S / 4 := by gcongr
        _ ≤ _ := by
          have : 0 ≤ D * δ ^ 2 := by positivity
          linarith
    · have h8 : cutoff δ =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact cutoff_eq_one hδ (le_of_lt hw)
      rw [gradient, h8.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero, inner_zero_right,
        mul_zero, zero_div, abs_zero]
      positivity

end EmbeddedContact.Flat
