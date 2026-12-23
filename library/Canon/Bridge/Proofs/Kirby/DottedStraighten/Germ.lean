/-
Smooth germs of the radial slide at points of the sphere.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth germs of the radial slide

Near a point of the sphere whose second coordinate is not zero the slide agrees, on the radial
segment inside the ball, with a continuously differentiable map fixing the sphere, and it keeps
the defect `1 - ‖p‖²` above a multiple of itself.

## Main results

* `Kirby.Straightening.exists_factorGerm`, `Kirby.Straightening.contDiffAt_slideGerm`
* `Kirby.Straightening.le_one_sub_norm_slide_sq`
-/

noncomputable section

open Set Metric Filter Topology

namespace Kirby.Straightening

/-- The slide of a factor, by its formula in the open ball. -/
def slideGerm (κ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  join (firstCoord p) ((sliceRadius ‖firstCoord p‖ * κ ‖firstCoord p‖ /
    (sliceRadius ‖firstCoord p‖ + (κ ‖firstCoord p‖ - 1) * ‖secondCoord p‖)) • secondCoord p)

/-- In the open ball the slide is the formula of any factor with the same value. -/
theorem slide_eq_slideGerm {k κ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1)
    (h : k ‖firstCoord p‖ = κ ‖firstCoord p‖) : slide k p = slideGerm κ p := by
  rw [slide, slideGerm, if_pos hp, h]

/-- On the sphere the slice radius is the length of the second coordinate. -/
theorem sliceRadius_of_norm {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1) :
    sliceRadius ‖firstCoord p‖ = ‖secondCoord p‖ := by
  have h := norm_sq_eq p
  rw [hp] at h
  rw [sliceRadius, show 1 - ‖firstCoord p‖ ^ 2 = ‖secondCoord p‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- The formula fixes the sphere off the circle `w = 0`. -/
theorem slideGerm_of_norm {κ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hw : secondCoord p ≠ 0) (hκ : κ ‖firstCoord p‖ ≠ 0) : slideGerm κ p = p := by
  rw [slideGerm, sliceRadius_of_norm hp,
    show ‖secondCoord p‖ + (κ ‖firstCoord p‖ - 1) * ‖secondCoord p‖ =
      ‖secondCoord p‖ * κ ‖firstCoord p‖ by ring,
    div_self (mul_ne_zero (norm_ne_zero_iff.2 hw) hκ), one_smul, join_coords]

/-- The formula of a differentiable factor is continuously differentiable at such points. -/
theorem contDiffAt_slideGerm {κ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hw : secondCoord p ≠ 0) (hκ : κ ‖firstCoord p‖ ≠ 0)
    (hκd : ContDiffAt ℝ 1 (fun z : ℂ => κ ‖z‖) (firstCoord p)) :
    ContDiffAt ℝ 1 (slideGerm κ) p := by
  have h1 : ContDiffAt ℝ 1 firstCoord p := (contDiff_firstCoord.of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 1 secondCoord p := (contDiff_secondCoord.of_le (by simp)).contDiffAt
  have hR : ContDiffAt ℝ 1 (fun q => sliceRadius ‖firstCoord q‖) p := by
    refine (contDiffAt_const.sub (h1.norm_sq ℝ)).sqrt ?_
    have h := norm_sq_eq p
    rw [hp] at h
    nlinarith [norm_pos_iff.2 hw]
  have hk : ContDiffAt ℝ 1 (fun q => κ ‖firstCoord q‖) p := hκd.comp p h1
  refine (contDiff_join.of_le (by simp)).contDiffAt.comp p (h1.prodMk
    (((hR.mul hk).div (hR.add ((hk.sub contDiffAt_const).mul (h2.norm ℝ hw))) ?_).smul h2))
  rw [sliceRadius_of_norm hp, show ‖secondCoord p‖ + (κ ‖firstCoord p‖ - 1) * ‖secondCoord p‖ =
    ‖secondCoord p‖ * κ ‖firstCoord p‖ by ring]
  exact mul_ne_zero (norm_ne_zero_iff.2 hw) hκ

/-- On the outer side the straightening factor is constant. -/
theorem pushFactor_of_ge {r : ℝ} (hr : √3 / 2 ≤ r) : pushFactor r = annulusFactor (√3 / 2) := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h : √3 / 4 ≤ r := by linarith
  rw [pushFactor, abs_of_nonneg (by linarith), min_eq_right h, max_eq_left h, min_eq_right hr,
    capFactor_eq_annulusFactor, mul_div_cancel_left₀ _ (annulusFactor_pos (by positivity)).ne']

/-- Over the annulus the straightening factor is the annulus factor. -/
theorem pushFactor_of_mem {r : ℝ} (h1 : √3 / 4 ≤ r) (h2 : r ≤ √3 / 2) :
    pushFactor r = annulusFactor r := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [pushFactor, abs_of_nonneg (by linarith), min_eq_right h1, max_eq_left h1, min_eq_left h2,
    capFactor_eq_annulusFactor, mul_div_cancel_left₀ _ (annulusFactor_pos (by positivity)).ne']

/-- Over the cap the straightening factor is the cap factor. -/
theorem pushFactor_of_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ √3 / 4) : pushFactor r = capFactor r := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [pushFactor, abs_of_nonneg h0, min_eq_left h1, max_eq_right h1, min_eq_left (by linarith),
    mul_div_assoc, div_self (annulusFactor_pos (by positivity)).ne', mul_one]

/-- From the inner side the straightening factor agrees with a differentiable one. -/
theorem exists_factorGerm {z₀ : ℂ} (hz : ‖z₀‖ < 1) :
    ∃ κ : ℝ → ℝ, 0 < κ ‖z₀‖ ∧ ContDiffAt ℝ 1 (fun z : ℂ => κ ‖z‖) z₀ ∧
      ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ᶠ r in 𝓝 (s * ‖z₀‖), 0 ≤ r → pushFactor r = κ r := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hr0 := norm_nonneg z₀
  have hmul : Tendsto (fun s : ℝ => s * ‖z₀‖) (𝓝[<] 1) (𝓝 ‖z₀‖) := by
    simpa using ((tendsto_id (α := ℝ)).mul_const ‖z₀‖).mono_left (nhdsWithin_le_nhds (a := 1))
  have hlt : ‖z₀‖ ≠ 0 → ∀ᶠ s in 𝓝[<] (1 : ℝ), s * ‖z₀‖ < ‖z₀‖ := fun h => by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    exact mul_lt_of_lt_one_left (lt_of_le_of_ne hr0 h.symm) hs
  rcases le_or_gt ‖z₀‖ (√3 / 4) with h | h
  · refine ⟨capFactor, capFactor_pos hr0 h, ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := capFactor_aux hr0 h
      have hs : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖ ^ 2) z₀ := contDiffAt_id.norm_sq ℝ
      have hR : ContDiffAt ℝ 1 (fun z : ℂ => sliceRadius ‖z‖) z₀ :=
        (contDiffAt_const.sub hs).sqrt (by nlinarith)
      have hl : ContDiffAt ℝ 1 (fun z : ℂ => √(1 / 4 - ‖z‖ ^ 2)) z₀ :=
        (contDiffAt_const.sub hs).sqrt (Real.sqrt_pos.1 a).ne'
      exact (hR.sub hl).div ((contDiffAt_const.mul hl).mul (hR.sub contDiffAt_const))
        (mul_pos (mul_pos two_pos a) (by linarith)).ne'
    · have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s * ‖z₀‖ < √3 / 4 := by
        rcases eq_or_ne ‖z₀‖ 0 with h0 | h0
        · exact Eventually.of_forall fun s => by rw [h0, mul_zero]; positivity
        · exact (hlt h0).mono fun s hs => hs.trans_le h
      filter_upwards [hev] with s hs
      filter_upwards [eventually_lt_nhds hs] with r hr hr'
      exact pushFactor_of_le hr' hr.le
  · rcases le_or_gt ‖z₀‖ (√3 / 2) with h' | h'
    · refine ⟨annulusFactor, annulusFactor_pos (by linarith), ?_, ?_⟩
      · have hn : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖) z₀ :=
          contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith))
        have hR : ContDiffAt ℝ 1 (fun z : ℂ => sliceRadius ‖z‖) z₀ :=
          (contDiffAt_const.sub (hn.pow 2)).sqrt (by nlinarith)
        refine (hR.add contDiffAt_const).div ((contDiffAt_const.mul hn).mul
          (hR.add (hn.div_const _))) ?_
        have : 0 ≤ sliceRadius ‖z₀‖ := Real.sqrt_nonneg _
        exact (mul_pos (mul_pos (by positivity) (by linarith))
          (add_pos_of_nonneg_of_pos this (div_pos (by linarith) h3))).ne'
      · filter_upwards [hlt (by linarith), hmul.eventually (eventually_gt_nhds h)] with s hs hs'
        filter_upwards [eventually_lt_nhds (hs.trans_le h'), eventually_gt_nhds hs'] with r hr hr' _
        exact pushFactor_of_mem hr'.le hr.le
    · refine ⟨fun _ => annulusFactor (√3 / 2), annulusFactor_pos (by positivity),
        contDiffAt_const, ?_⟩
      filter_upwards [hmul.eventually (eventually_gt_nhds h')] with s hs
      filter_upwards [eventually_gt_nhds hs] with r hr _
      exact pushFactor_of_ge hr.le

/-- The slide keeps the defect of the squared length above a multiple of itself. -/
theorem le_one_sub_norm_slide_sq {k : ℝ → ℝ} (hk : ∀ r, 0 < k r) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ < 1) : (1 - ‖firstCoord p‖ ^ 2) / (2 * (1 + k ‖firstCoord p‖)) * (1 - ‖p‖ ^ 2) ≤
      1 - ‖slide k p‖ ^ 2 := by
  set R := sliceRadius ‖firstCoord p‖
  set q := ‖secondCoord p‖
  set κ := k ‖firstCoord p‖
  set f := R * κ * q / (R + (κ - 1) * q)
  have hκ : 0 < κ := hk _
  have hq : 0 ≤ q := norm_nonneg _
  have hqR : q < R := norm_secondCoord_lt_sliceRadius hp
  have hD : 0 < R + (κ - 1) * q := slide_den_pos hκ hq hqR
  have hz : ‖firstCoord p‖ ^ 2 ≤ 1 := by
    nlinarith [norm_sq_eq p, norm_nonneg p, sq_nonneg ‖secondCoord p‖]
  have hR2 : R ^ 2 = 1 - ‖firstCoord p‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hR1 : R ≤ 1 := by nlinarith [sq_nonneg ‖firstCoord p‖]
  have hf : ‖secondCoord (slide k p)‖ = f := norm_secondCoord_slide hk hp
  have hfR : f < R := hf ▸ norm_secondCoord_slide_lt hk hp
  have hf0 : 0 ≤ f := hf ▸ norm_nonneg _
  have hn := norm_sq_eq (slide k p)
  rw [firstCoord_slide, hf] at hn
  have hp2 : 1 - ‖p‖ ^ 2 = (R - q) * (R + q) := by rw [norm_sq_eq p]; linear_combination -hR2
  have hs2 : 1 - ‖slide k p‖ ^ 2 = (R - f) * (R + f) := by rw [hn]; linear_combination -hR2
  have hRf : R - f = R * (R - q) / (R + (κ - 1) * q) := by
    rw [show f = R * κ * q / (R + (κ - 1) * q) from rfl, eq_div_iff hD.ne', sub_mul,
      div_mul_cancel₀ _ hD.ne']
    ring
  rw [← hR2, hp2, hs2]
  calc R ^ 2 / (2 * (1 + κ)) * ((R - q) * (R + q))
      ≤ R ^ 2 / (2 * (1 + κ)) * ((R - q) * 2) := by
        have : 0 ≤ R ^ 2 / (2 * (1 + κ)) := by positivity
        gcongr
        linarith
    _ = R ^ 2 * (R - q) / (1 + κ) := by field_simp
    _ ≤ R ^ 2 * (R - q) / (R + (κ - 1) * q) := by
        have : 0 ≤ R ^ 2 * (R - q) := mul_nonneg (sq_nonneg _) (by linarith)
        gcongr
        nlinarith
    _ = (R - f) * R := by rw [hRf]; ring
    _ ≤ (R - f) * (R + f) := by nlinarith

end Kirby.Straightening

end
