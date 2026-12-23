/-
The model of a birth with a field that is linear at its two zeros, and its traces on level zero.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The model of a bend

The function `height 1 (-1) 0` of the model of a birth increases along the field
`((u ^ 2 - 1) / 2, v, -w)`, which is exactly linear near its zeros `(± 1, 0, 0)` in the
coordinate `(u ∓ 1) / (u ± 1)`.  On level zero the ascending disc of `(1, 0, 0)` cuts out an oval
in the plane `w = 0`; the symmetry `(u, v, w) ↦ (-u, w, v)` exchanges it with the oval of the
descending disc of `(-1, 0, 0)`.  Off the ovals every point of level zero near the origin is
joined in the level to the plane part, keeping `u`.

## Main definitions

* `Sutured.Moves.birthField`, `Sutured.Moves.birthSwap`: the field and the symmetry;
* `Sutured.Moves.lowerOval`: the oval;
* `Sutured.Moves.bendRoom`: the region, in the coordinates of the model, in which a bend happens.

## Main results

* `Sutured.Moves.fderiv_height_birthField_pos`;
* `Sutured.Moves.exists_orbit_of_mem_lowerOval`;
* `Sutured.Moves.exists_oval_parametrisation`;
* `Sutured.Moves.exists_levelPath`.
-/

open Set Filter Function Real Canon Canon.BirthModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

/-- The field of the model that is linear in coordinates at its two zeros. -/
def birthField (p : Space) : Space := !₂[(p 0 ^ 2 - 1) / 2, p 1, -p 2]

theorem birthField_zero (p : Space) : birthField p 0 = (p 0 ^ 2 - 1) / 2 := by simp [birthField]

theorem birthField_one (p : Space) : birthField p 1 = p 1 := by simp [birthField]

theorem birthField_two (p : Space) : birthField p 2 = -p 2 := by simp [birthField]

theorem contDiff_birthField : ContDiff ℝ ∞ birthField := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [birthField] <;> fun_prop

/-- The field vanishes at the two points only. -/
theorem birthField_eq_zero_iff (p : Space) :
    birthField p = 0 ↔ p = axisPoint 1 ∨ p = axisPoint (-1) := by
  constructor
  · intro h
    have h0 := birthField_zero p
    have h1 := birthField_one p
    have h2 := birthField_two p
    rw [h] at h0 h1 h2
    simp at h0 h1 h2
    rcases sq_eq_one_iff.1 (show p 0 ^ 2 = 1 by linarith) with h' | h'
    · exact .inl (by ext i; fin_cases i <;> simp [axisPoint, h', ← h1, h2])
    · exact .inr (by ext i; fin_cases i <;> simp [axisPoint, h', ← h1, h2])
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [birthField, axisPoint]

theorem norm_sq_eq_sum (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring

theorem hasFDerivAt_cutoff (p : Space) :
    HasFDerivAt cutoff (deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) •
      (-((2 : ℝ) / 1024) • innerSL ℝ p)) p := by
  have hN : HasFDerivAt (fun q : Space => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  exact ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN

/-- The field raises the bent height off its zeros. -/
theorem fderiv_height_birthField_pos {p : Space} (hp : p ≠ axisPoint 1)
    (hp' : p ≠ axisPoint (-1)) : 0 < fderiv ℝ (height 1 (-1) 0) p (birthField p) := by
  set q : Space := !₂[0, p 1, -p 2]
  have hsum : birthField p = (1 / 2 : ℝ) • (field 1 (-1) p + q) := by
    ext i; fin_cases i <;> simp [birthField, field, q] <;> ring
  have hfield := fderiv_height_field_pos (s := 1) (s' := -1) (m := 0) (one_pow 2) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ hp hp'
  suffices 0 ≤ fderiv ℝ (height 1 (-1) 0) p q by
    rw [hsum, map_smul, map_add, smul_eq_mul]
    linarith
  set Q := p 1 ^ 2 + p 2 ^ 2
  have he : fderiv ℝ (height 1 (-1) 0) p q = 2 * Q - 2 * (p 0 * fderiv ℝ cutoff p q) := by
    rw [(hasFDerivAt_height 1 (-1) 0 p).fderiv]
    simp [q, Q]
    ring
  rw [he]
  have hQ : 0 ≤ Q := by positivity
  by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
  · simp [fderiv_cutoff_eq_zero hflat, hQ]
  push Not at hflat
  have hu : |p 0| ≤ 46 := abs_le_of_sq_le_sq
    (by nlinarith [norm_sq_eq_sum p]) (by norm_num)
  rw [(hasFDerivAt_cutoff p).fderiv]
  have hinner : inner ℝ p q = p 1 ^ 2 - p 2 ^ 2 := by
    simp [q, PiLp.inner_apply, Fin.sum_univ_three]; ring
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hinner]
  set D := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hD : D ≤ 2 := deriv_smoothTransition_le_two _
  have hb : |p 0 * (p 1 ^ 2 - p 2 ^ 2)| ≤ 46 * Q := by
    rw [abs_mul]
    refine mul_le_mul hu (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by norm_num) <;>
      simp only [Q] <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  nlinarith [mul_le_mul_of_nonneg_left hb1 hD0, mul_le_mul_of_nonneg_left hb2 hD0,
    mul_le_mul_of_nonneg_right hD hQ]

/-- The symmetry of the model. -/
def birthSwap : Space ≃ₗᵢ[ℝ] Space where
  toFun p := !₂[-p 0, p 2, p 1]
  invFun p := !₂[-p 0, p 2, p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖(!₂[-p 0, p 2, p 1] : Space)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_eq_sum, norm_sq_eq_sum p]
    simp
    ring

theorem birthSwap_apply (p : Space) : birthSwap p = !₂[-p 0, p 2, p 1] := rfl

theorem birthSwap_birthSwap (p : Space) : birthSwap (birthSwap p) = p :=
  birthSwap.left_inv p

theorem height_birthSwap (p : Space) :
    height 1 (-1) 0 (birthSwap p) = -height 1 (-1) 0 p := by
  have hn : ‖birthSwap p‖ = ‖p‖ := birthSwap.norm_map p
  simp only [height, coeff, cutoff, hn]
  simp [birthSwap_apply]
  ring

theorem birthField_birthSwap (p : Space) :
    birthField (birthSwap p) = -birthSwap (birthField p) := by
  ext i; fin_cases i <;> simp [birthField, birthSwap_apply]

theorem birthSwap_axisPoint (u : ℝ) : birthSwap (axisPoint u) = axisPoint (-u) := by
  ext i; fin_cases i <;> simp [axisPoint, birthSwap_apply]

/-- The oval of the ascending disc of `(1, 0, 0)` on level zero. -/
def lowerOval : Set Space := {p | p 2 = 0 ∧ 0 ≤ p 0 ∧ p 1 ^ 2 = p 0 - p 0 ^ 3 / 3}

theorem norm_le_of_mem_lowerOval {p : Space} (hp : p ∈ lowerOval) : ‖p‖ ≤ 3 := by
  obtain ⟨h2, h0, h1⟩ := hp
  have hu : p 0 ≤ 2 := by
    by_contra! h
    nlinarith [sq_nonneg (p 1), mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  nlinarith [norm_sq_eq_sum p, norm_nonneg p, pow_nonneg h0 3]

theorem height_eq_of_norm_le {p : Space} (hp : ‖p‖ ≤ 32) :
    height 1 (-1) 0 p = p 0 ^ 3 / 3 - p 0 + (p 1 ^ 2 - p 2 ^ 2) := by
  have h : cutoff p = 1 := cutoff_eq_one (by nlinarith [norm_nonneg p])
  simp [height, coeff, h]
  ring

theorem height_of_mem_lowerOval {p : Space} (hp : p ∈ lowerOval) :
    height 1 (-1) 0 p = 0 := by
  rw [height_eq_of_norm_le ((norm_le_of_mem_lowerOval hp).trans (by norm_num)), hp.1, hp.2.2]
  ring

/-- The part of the plane `w = 0` in which the ascending disc of `(1, 0, 0)` stays below level
zero. -/
theorem norm_lt_of_planar {p : Space} (h2 : p 2 = 0) (h0 : -1 < p 0)
    (hh : p 0 ^ 3 / 3 - p 0 + p 1 ^ 2 ≤ 0) : 0 ≤ p 0 ∧ ‖p‖ < 3 := by
  have hu0 : 0 ≤ p 0 := by
    by_contra! h
    nlinarith [sq_nonneg (p 1), mul_pos (neg_pos.2 h) (by linarith : 0 < p 0 + 1)]
  have hu2 : p 0 ≤ 2 := by
    by_contra! h
    nlinarith [sq_nonneg (p 1), mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  exact ⟨hu0, by nlinarith [norm_sq_eq_sum p, norm_nonneg p, pow_nonneg hu0 3]⟩

/-- Along the field the third coordinate stays zero. -/
theorem apply_two_eq_zero_of_eqn {z : ℝ → Space} {I : Set ℝ} (hI : Convex ℝ I)
    (hz : ∀ t ∈ I, HasDerivAt z (birthField (z t)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : z t₀ 2 = 0)
    {t : ℝ} (ht : t ∈ I) : z t 2 = 0 := by
  have hd : ∀ s ∈ I, HasDerivWithinAt (fun s => exp s * z s 2) 0 I s := fun s hs => by
    have h := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hz s hs)
    simp only [PiLp.proj_apply, birthField_two] at h
    exact (((hasDerivAt_exp s).mul h).congr_deriv (by simp)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun _ _ => by simp)
    hI ht₀ ht
  simp [h0] at h
  exact abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h (exp_pos t)) (abs_nonneg _))

/-- A backward bounded orbit of the field lies in the plane `w = 0`. -/
theorem apply_two_eq_zero_of_backward {z : ℝ → Space} {T C : ℝ}
    (hz : ∀ t < T, HasDerivAt z (birthField (z t)) t) (hC : ∀ t < T, ‖z t‖ ≤ C) {t : ℝ}
    (ht : t < T) : z t 2 = 0 := by
  have hd : ∀ s ∈ Iio T, HasDerivWithinAt (fun s => exp s * z s 2) 0 (Iio T) s := fun s hs => by
    have h := (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hz s hs)
    simp only [PiLp.proj_apply, birthField_two] at h
    exact (((hasDerivAt_exp s).mul h).congr_deriv (by simp)).hasDerivWithinAt
  have hconst : ∀ s < T, exp s * z s 2 = exp t * z t 2 := fun s hs => by
    have h := (convex_Iio T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ => by simp) (show t ∈ Iio T from ht) hs
    simpa [sub_eq_zero] using h
  have hlim : Tendsto (fun s => exp s * z s 2) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_exp_atBot.mul_const C)
    filter_upwards [eventually_lt_atBot T] with s hs
    rw [norm_mul, Real.norm_eq_abs, abs_exp]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (z s) 2).trans (hC s hs)) (exp_pos s).le
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    ((eventually_lt_atBot T).mono fun s hs => (hconst s hs).symm))
  exact (mul_eq_zero.1 h.symm).resolve_left (exp_pos t).ne'

/-- From a point of the oval an orbit of the field runs backwards to `(1, 0, 0)`, near the
origin. -/
theorem exists_orbit_of_mem_lowerOval {p : Space} (hp : p ∈ lowerOval) :
    ∃ z : ℝ → Space, z 0 = p ∧ Continuous z ∧
      (∀ t ≤ 0, HasDerivAt z (birthField (z t)) t ∧ ‖z t‖ < 32) ∧
      Tendsto z atBot (𝓝 (axisPoint 1)) := by
  obtain ⟨h2, h0, h1⟩ := id hp
  have hn : ‖p‖ ≤ 3 := norm_le_of_mem_lowerOval hp
  have hu3 : |p 0| ≤ 3 := ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le p 0)).trans hn
  have hv3 : |p 1| ≤ 3 := ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le p 1)).trans hn
  set u := p 0
  -- the denominator of the first coordinate
  set den : ℝ → ℝ := fun t => max ((u + 1) - (u - 1) * exp t) (1 / 2) with hden
  set z : ℝ → Space :=
    fun t => !₂[((u + 1) + (u - 1) * exp t) / den t, p 1 * exp t, 0] with hzdef
  have hd : ∀ t ≤ 0, 1 ≤ (u + 1) - (u - 1) * exp t := fun t ht => by
    rcases le_or_gt u 1 with h | h
    · nlinarith [exp_pos t]
    · nlinarith [exp_le_one_iff.2 ht]
  have hdt : ∀ t ≤ 0, den t = (u + 1) - (u - 1) * exp t := fun t ht =>
    max_eq_left (by linarith [hd t ht])
  refine ⟨z, ?_, ?_, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [hzdef, hdt 0 le_rfl, h2]
    ring
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hdc : Continuous den := by fun_prop
    have hdp : ∀ t, den t ≠ 0 := fun t =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'
    fin_cases i <;> simp <;> fun_prop (disch := exact hdp _)
  · refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (f := fun t i => z t i) (hasDerivAt_pi.2 fun i => ?_)
    have hpos := hd t ht
    fin_cases i
    · have hev : (fun s => z s 0) =ᶠ[𝓝 t]
          fun s => ((u + 1) + (u - 1) * exp s) / ((u + 1) - (u - 1) * exp s) := by
        filter_upwards [(show Continuous fun s => (u + 1) - (u - 1) * exp s by
          fun_prop).continuousAt.eventually (eventually_gt_nhds
            (show 1 / 2 < (u + 1) - (u - 1) * exp t by linarith))] with s hs
        simp only [hzdef, den, max_eq_left hs.le, Matrix.cons_val_zero]
      refine (((((hasDerivAt_exp t).const_mul (u - 1)).const_add (u + 1)).div
        (((hasDerivAt_exp t).const_mul (u - 1)).const_sub (u + 1))
          (by linarith)).congr_of_eventuallyEq hev).congr_deriv ?_
      simp [hzdef, hdt t ht]
      field_simp
      ring
    · refine ((hasDerivAt_exp t).const_mul (p 1)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp [hzdef]
      · exact Eventually.of_forall fun s => by simp [hzdef]
    · simpa [birthField, hzdef] using hasDerivAt_const t (0 : ℝ)
  · have he := exp_le_one_iff.2 ht
    have he0 := exp_pos t
    have hu' : |(u + 1) + (u - 1) * exp t| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos he0]
      nlinarith [abs_add_le u 1, abs_sub u 1, abs_nonneg (u - 1), abs_one (α := ℝ)]
    have hz0 : |z t 0| ≤ 8 := by
      simp only [hzdef, Matrix.cons_val_zero, hdt t ht]
      rw [abs_div, abs_of_pos (by linarith [hd t ht] : 0 < (u + 1) - (u - 1) * exp t),
        div_le_iff₀ (by linarith [hd t ht])]
      nlinarith [hd t ht]
    have hz1 : |z t 1| ≤ 3 := by
      simp only [hzdef, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_mul, abs_of_pos he0]
      nlinarith [abs_nonneg (p 1)]
    have hz2 : z t 2 = 0 := by simp [hzdef]
    nlinarith [norm_sq_eq_sum (z t), norm_nonneg (z t), sq_abs (z t 0), sq_abs (z t 1),
      abs_nonneg (z t 0), abs_nonneg (z t 1)]
  · have hne : (u + 1) - (u - 1) * 0 ≠ 0 := by linarith
    refine Tendsto.congr' ?_ (((PiLp.continuous_toLp 2 _).tendsto ![1, 0, 0]).comp
      (tendsto_pi_nhds.2 fun i => ?_ :
        Tendsto (fun t => ![((u + 1) + (u - 1) * exp t) / ((u + 1) - (u - 1) * exp t),
          p 1 * exp t, (0 : ℝ)]) atBot (𝓝 ![1, 0, 0])))
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      simp [hzdef, hdt t ht]
    · fin_cases i
      · have h := ((tendsto_exp_atBot.const_mul (u - 1)).const_add (u + 1)).div
          ((tendsto_exp_atBot.const_mul (u - 1)).const_sub (u + 1)) hne
        simp at h ⊢
        rwa [div_self (by linarith : u + 1 ≠ 0)] at h
      · simpa using tendsto_exp_atBot.const_mul (p 1)
      · simp

/-- The oval as a smooth curve, with a smooth left inverse. -/
def ovalCurve (w : ℂ) : Space :=
  !₂[√3 * (1 + w.re) / 2, w.im * √(√3 + √3 * (1 + w.re) / 2) / 2, 0]

theorem ovalWidth_sq (u : ℝ) (hu : 0 ≤ u) : √(√3 + u) ^ 2 = √3 + u :=
  sq_sqrt (add_nonneg (sqrt_nonneg 3) hu)

theorem range_ovalCurve : range (fun w : Circle => ovalCurve w) = lowerOval := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := sqrt_pos.2 (by norm_num)
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
      have h := w.normSq_coe
      rw [Complex.normSq_apply] at h
      linarith
    have hre : -1 ≤ (w : ℂ).re := by nlinarith
    have hu : 0 ≤ √3 * (1 + (w : ℂ).re) / 2 := by
      have : 0 ≤ 1 + (w : ℂ).re := by linarith
      positivity
    refine ⟨by simp [ovalCurve], by simpa [ovalCurve] using hu, ?_⟩
    simp only [ovalCurve, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_pow, mul_pow, ovalWidth_sq _ hu]
    linear_combination (√3 + √3 * (1 + (w : ℂ).re) / 2) / 4 * hw +
      √3 * (1 + (w : ℂ).re) ^ 3 / 24 * h3
  · rintro ⟨h2, h0, h1⟩
    set a : ℝ := 2 * p 0 / √3 - 1
    set b : ℝ := 2 * p 1 / √(√3 + p 0)
    have hs : 0 < √(√3 + p 0) := sqrt_pos.2 (by linarith)
    have hab : a ^ 2 + b ^ 2 = 1 := by
      simp only [a, b, div_pow, ovalWidth_sq _ h0]
      have hne : √3 + p 0 ≠ 0 := by linarith
      have h30' := h30.ne'
      field_simp
      linear_combination 4 * √3 ^ 2 * h1 - 4 * p 0 ^ 3 / 3 * h3
    refine ⟨⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [Complex.norm_eq_sqrt_sq_add_sq, hab, sqrt_one]
    · have e0 : √3 * (1 + a) / 2 = p 0 := by
        simp only [a]; field_simp; ring
      ext i
      fin_cases i <;> simp [ovalCurve, e0, h2]
      simp only [b]
      field_simp

/-- A parametrisation of the oval by an injective immersion of the circle. -/
theorem exists_oval_parametrisation :
    ∃ L : Circle → Space, ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ L ∧ Injective L ∧
      (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) L z)) ∧ range L = lowerOval := by
  have h30 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have hre : ∀ w : Circle, -1 ≤ (w : ℂ).re := fun w => by
    have h := Complex.abs_re_le_norm (w : ℂ)
    rw [w.norm_coe] at h
    linarith [(abs_le.1 h).1]
  have hpos : ∀ w : Circle, 0 < √3 + √3 * (1 + (w : ℂ).re) / 2 := fun w => by
    have : 0 ≤ 1 + (w : ℂ).re := by linarith [hre w]
    positivity
  have hdiff : ∀ w : Circle, ContDiffAt ℝ ∞ ovalCurve (w : ℂ) := fun w => by
    have hre' : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him' : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    refine contDiffAt_piLp' 2 fun i => ?_
    fin_cases i
    · simp [ovalCurve]; fun_prop
    · simp [ovalCurve]
      exact (him'.contDiffAt.mul ((contDiffAt_const.add ((contDiff_const.mul
        (contDiff_const.add hre')).div_const 2).contDiffAt).sqrt (hpos w).ne')).div_const 2
    · simp [ovalCurve]; fun_prop
  set back : Space → ℂ := fun p =>
    (2 * p 0 / √3 - 1 : ℝ) + (2 * p 1 / √(√3 + p 0) : ℝ) * Complex.I
  have hback : ∀ w : Circle, back (ovalCurve w) = (w : ℂ) := fun w => by
    have hs := (sqrt_pos.2 (hpos w)).ne'
    apply Complex.ext
    · simp [back, ovalCurve]; field_simp; ring
    · have e : (back (ovalCurve w)).im = 2 * ((w : ℂ).im * √(√3 + √3 * (1 + (w : ℂ).re) / 2) / 2) /
          √(√3 + √3 * (1 + (w : ℂ).re) / 2) := by simp [back, ovalCurve]
      rw [e, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_div_assoc, div_self hs, mul_one]
  set L : Circle → Space := fun w => ovalCurve (w : ℂ)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) :=
    Manifold.contMDiff_circle_coe
  have hL : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ L := fun w =>
    ((hdiff w).contMDiffAt).comp w (hcoe w)
  refine ⟨L, hL, fun x y h => Circle.ext ?_, fun w => ?_, range_ovalCurve⟩
  · rw [← hback x, ← hback y]; exact congrArg back h
  · have hb : ContDiffAt ℝ ∞ back (ovalCurve (w : ℂ)) := by
      have h0 : 0 < √3 + ovalCurve (w : ℂ) 0 := by simpa [ovalCurve] using hpos w
      have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : Space => q i) (ovalCurve (w : ℂ)) :=
        fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
      have hre' : ContDiffAt ℝ ∞ (fun q : Space => 2 * q 0 / √3 - 1) (ovalCurve (w : ℂ)) :=
        ((contDiffAt_const.mul (hc 0)).div_const _).sub contDiffAt_const
      have him' : ContDiffAt ℝ ∞ (fun q : Space => 2 * q 1 / √(√3 + q 0)) (ovalCurve (w : ℂ)) :=
        (contDiffAt_const.mul (hc 1)).div ((contDiffAt_const.add (hc 0)).sqrt h0.ne')
          (sqrt_ne_zero'.2 h0)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hre').add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ him').mul contDiffAt_const)
    have h := mfderiv_comp w ((hb.contMDiffAt).mdifferentiableAt (by simp))
      ((hL w).mdifferentiableAt (by simp))
    rw [show back ∘ L = fun w : Circle => (w : ℂ) from funext hback] at h
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hi : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) w) :=
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) w
    rw [h] at hi
    exact Injective.of_comp (f := mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℂ) back (L w)) hi

/-- The region in which a bend happens. -/
def bendRoom : Set Space := {p | |flat 1 (-1) p| ≤ 50000 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 4900}

theorem isClosed_bendRoom : IsClosed bendRoom :=
  (isClosed_le (contDiff_flat 1 (-1)).continuous.abs continuous_const).inter
    (isClosed_le (f := fun p : Space => p 1 ^ 2 + p 2 ^ 2) (by fun_prop) continuous_const)

theorem norm_lt_of_mem_bendRoom {p : Space} (hp : p ∈ bendRoom) : ‖p‖ < 90 := by
  obtain ⟨hf, hs⟩ := hp
  rw [flat, abs_le] at hf
  have hu : |p 0| ≤ 55 := by
    rw [abs_le]
    constructor <;> by_contra! h
    · have := strictMono_cubic h
      norm_num at this
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · have := strictMono_cubic h
      norm_num at this
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  nlinarith [norm_sq_eq_sum p, norm_nonneg p, sq_abs (p 0), abs_nonneg (p 0)]

theorem isCompact_bendRoom : IsCompact bendRoom :=
  (isCompact_closedBall (0 : Space) 90).of_isClosed_subset isClosed_bendRoom fun _ hp =>
    mem_closedBall_zero_iff.2 (norm_lt_of_mem_bendRoom hp).le

theorem mem_interior_bendRoom {p : Space} (hp : ‖p‖ ≤ 50) : p ∈ interior bendRoom := by
  refine interior_maximal (s := bendRoom)
    (t := {p : Space | |flat 1 (-1) p| < 50000 ∧ p 1 ^ 2 + p 2 ^ 2 < 4900})
    (fun q hq => ⟨hq.1.le, hq.2.le⟩)
    ((isOpen_lt (contDiff_flat 1 (-1)).continuous.abs continuous_const).inter
      (isOpen_lt (f := fun q : Space => q 1 ^ 2 + q 2 ^ 2) (by fun_prop) continuous_const)) ?_
  have hn : p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) ≤ 2500 := by
    rw [← norm_sq_eq_sum]; nlinarith [norm_nonneg p]
  have hQ : p 1 ^ 2 + p 2 ^ 2 ≤ 2500 := by nlinarith [sq_nonneg (p 0)]
  obtain ⟨hl, hu⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (show p 0 ^ 2 ≤ (50 : ℝ) ^ 2 by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]) (by norm_num))
  have hlo := strictMono_cubic.monotone hl
  have hhi := strictMono_cubic.monotone hu
  norm_num at hlo hhi
  refine ⟨?_, show p 1 ^ 2 + p 2 ^ 2 < 4900 by linarith⟩
  rw [flat, abs_lt]
  constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

/-- On level zero over the room the first coordinate and the straight height are small. -/
theorem abs_flat_le_of_height_eq_zero {p : Space} (h0 : height 1 (-1) 0 p = 0)
    (hs : p 1 ^ 2 + p 2 ^ 2 ≤ 4900) : |p 0| ≤ 25 ∧ |flat 1 (-1) p| ≤ 50 := by
  obtain ⟨hc, hc'⟩ := cutoff_mem_Icc p
  simp only [height, coeff] at h0
  have hu : |p 0| ≤ 25 := by
    rw [abs_le]
    constructor <;> by_contra! h
    · nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), mul_nonneg hc (by linarith : (0:ℝ) ≤ -p 0),
        mul_le_mul_of_nonneg_right hc' (by linarith : (0:ℝ) ≤ -p 0),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ -p 0) (by linarith : (0:ℝ) ≤ -25 - p 0))
          (by linarith : (0:ℝ) ≤ -p 0 + 25)]
    · nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), mul_nonneg hc (by linarith : (0:ℝ) ≤ p 0),
        mul_le_mul_of_nonneg_right hc' (by linarith : (0:ℝ) ≤ p 0),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ p 0) (by linarith : (0:ℝ) ≤ p 0 - 25))
          (by linarith : (0:ℝ) ≤ p 0 + 25)]
  refine ⟨hu, ?_⟩
  have e : flat 1 (-1) p = 2 * cutoff p * p 0 := by
    simp only [flat]; linear_combination h0
  rw [e, abs_mul, abs_mul, abs_two, abs_of_nonneg hc]
  nlinarith [abs_nonneg (p 0)]

/-- A point of level zero over the disc of radius `50` is joined in the level, keeping the first
coordinate, to one over the circle of radius `55`, with both other coordinates non-zero after
the start. -/
theorem exists_levelPath {p : Space} (h0 : height 1 (-1) 0 p = 0)
    (hs : p 1 ^ 2 + p 2 ^ 2 ≤ 2500) :
    ∃ γ : ℝ → Space, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, height 1 (-1) 0 (γ τ) = 0 ∧ γ τ 1 ^ 2 + γ τ 2 ^ 2 ≤ 3025) ∧
      γ 1 1 ^ 2 + γ 1 2 ^ 2 = 3025 ∧
      ∀ τ ∈ Ioc (0 : ℝ) 1, γ τ 1 ≠ 0 ∧ γ τ 2 ≠ 0 := by
  obtain ⟨hu, -⟩ := abs_flat_le_of_height_eq_zero h0 (hs.trans (by norm_num))
  set u := p 0
  set lev : ℝ → ℝ := fun s =>
    u ^ 3 / 3 + (1 - 2 * smoothTransition (2 - (u ^ 2 + s) / 1024)) * u
  have hval : ∀ q : Space, q 0 = u → height 1 (-1) 0 q =
      lev (q 1 ^ 2 + q 2 ^ 2) + (q 1 ^ 2 - q 2 ^ 2) := fun q hq => by
    simp only [height, coeff, cutoff, norm_sq_eq_sum, hq, lev]
    ring
  have hd : ∀ s, HasDerivAt lev
      (deriv smoothTransition (2 - (u ^ 2 + s) / 1024) * (2 / 1024) * u) s := fun s => by
    have h1 : HasDerivAt (fun s => 2 - (u ^ 2 + s) / 1024) (-(1 / 1024)) s :=
      (((hasDerivAt_id s).const_add (u ^ 2)).div_const 1024).const_sub 2 |>.congr_deriv (by norm_num)
    exact (((((smoothTransition.contDiffAt.differentiableAt (n := 1)
      (by simp)).hasDerivAt.comp s h1).const_mul 2).const_sub 1).mul_const u).const_add
        (u ^ 3 / 3) |>.congr_deriv (by ring)
  have hslope : ∀ s, |deriv smoothTransition (2 - (u ^ 2 + s) / 1024) * (2 / 1024) * u| ≤ 1 / 2 :=
    fun s => by
    have hD0 : 0 ≤ deriv smoothTransition (2 - (u ^ 2 + s) / 1024) :=
      smoothTransition.monotone.deriv_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg hD0, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2 / 1024)]
    nlinarith [deriv_smoothTransition_le_two (2 - (u ^ 2 + s) / 1024), abs_nonneg u]
  set s₀ := p 1 ^ 2 + p 2 ^ 2
  have hlip : ∀ s, s₀ ≤ s → |lev s - lev s₀| ≤ 1 / 2 * (s - s₀) := fun s hs' => by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hslope x) (mem_univ s₀) (mem_univ s)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs')] using h
  have hp : lev s₀ + (p 1 ^ 2 - p 2 ^ 2) = 0 := (hval p rfl).symm.trans h0
  set S : ℝ → ℝ := fun τ => (1 - τ) * s₀ + τ * 3025
  set ε : ℝ → ℝ := fun x => if x < 0 then -1 else 1
  have hε : ∀ x, ε x * |x| = x := fun x => by
    simp only [ε]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have hεsq : ∀ x, ε x ^ 2 = 1 := fun x => by simp only [ε]; split_ifs <;> norm_num
  set A : ℝ → ℝ := fun τ => (S τ - lev (S τ)) / 2
  set B : ℝ → ℝ := fun τ => (S τ + lev (S τ)) / 2
  have hS : ∀ τ ∈ Icc (0 : ℝ) 1, s₀ ≤ S τ ∧ S τ ≤ 3025 ∧ (0 < τ → s₀ < S τ) := fun τ hτ =>
    ⟨by simp only [S]; nlinarith [hτ.1], by simp only [S]; nlinarith [hτ.2],
      fun h => by simp only [S]; nlinarith⟩
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ A τ ∧ (0 < τ → 0 < A τ) := fun τ hτ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hlip _ (hS τ hτ).1)
    refine ⟨?_, fun h => ?_⟩
    · simp only [A]; nlinarith [sq_nonneg (p 1), (hS τ hτ).1]
    · simp only [A]; nlinarith [sq_nonneg (p 1), (hS τ hτ).2.2 h]
  have hB : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ B τ ∧ (0 < τ → 0 < B τ) := fun τ hτ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hlip _ (hS τ hτ).1)
    refine ⟨?_, fun h => ?_⟩
    · simp only [B]; nlinarith [sq_nonneg (p 2), (hS τ hτ).1]
    · simp only [B]; nlinarith [sq_nonneg (p 2), (hS τ hτ).2.2 h]
  set γ : ℝ → Space := fun τ => !₂[u, ε (p 1) * √(A τ), ε (p 2) * √(B τ)]
  have hsq : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ 1 ^ 2 = A τ ∧ γ τ 2 ^ 2 = B τ := fun τ hτ => by
    simp [γ, mul_pow, hεsq, sq_sqrt (hA τ hτ).1, sq_sqrt (hB τ hτ).1]
  have hlev : Continuous lev := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  refine ⟨γ, ?_, ?_, fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
  · refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp [A, B, S] <;> fun_prop
  · have eA : A 0 = p 1 ^ 2 := by simp [A, S]; linarith [show s₀ = p 1 ^ 2 + p 2 ^ 2 from rfl]
    have eB : B 0 = p 2 ^ 2 := by simp [B, S]; linarith [show s₀ = p 1 ^ 2 + p 2 ^ 2 from rfl]
    ext i
    fin_cases i <;> simp [γ, eA, eB, sqrt_sq_eq_abs, hε, u]
  · obtain ⟨e1, e2⟩ := hsq τ hτ
    have hsum : γ τ 1 ^ 2 + γ τ 2 ^ 2 = S τ := by rw [e1, e2]; simp only [A, B]; ring
    refine ⟨?_, hsum ▸ (hS τ hτ).2.1⟩
    rw [hval _ (by simp [γ]), hsum, e1, e2]
    simp only [A, B]; ring
  · obtain ⟨e1, e2⟩ := hsq 1 (right_mem_Icc.2 zero_le_one)
    rw [e1, e2]; simp only [A, B, S]; ring
  · obtain ⟨e1, e2⟩ := hsq τ (Ioc_subset_Icc_self hτ)
    exact ⟨fun h => by have := (hA τ (Ioc_subset_Icc_self hτ)).2 hτ.1; rw [h] at e1; linarith,
      fun h => by have := (hB τ (Ioc_subset_Icc_self hτ)).2 hτ.1; rw [h] at e2; linarith⟩

end Sutured.Moves

end
