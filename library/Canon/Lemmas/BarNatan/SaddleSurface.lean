/-
Saddle surfaces in the cylinder over the unit disc.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.BarNatan.CylinderModels
import Canon.Lemmas.BarNatan.Reparam

/-!
# Saddle surfaces in the cylinder over the unit disc

The saddle surface with profile `σ` consists of the points `(z, t)` of the solid cylinder
`D × [0, 1]` with `2 x y = σ t (1 - ‖z‖ ^ 2)`, where `z = x + i y`.  Its level at the height `t` is
the curve `2 x y = σ t (1 - ‖z‖ ^ 2)`, which joins the four points `1`, `-1`, `i` and `-i` of the
unit circle in pairs: through the quadrants where `x y < 0` if `σ t < 0`, through the quadrants
where `x y > 0` if `σ t > 0`, and along the two diameters, which cross, if `σ t = 0`.  If `σ` is
smooth, stays between `-1` and `1` and has only simple zeros, none of them at the two ends, the
surface is a cobordism between its bottom and its top level.  The file gives one profile, which
is constant near the two ends and passes through `0` once, at the height `1 / 2`.

## Main results

* `BarNatan.SaddleSurface.isCobordism_surface`: the saddle surface is a cobordism.
* `BarNatan.SaddleSurface.exists_collar`: a saddle surface whose profile is constant near the
  two ends is a product near the two discs.
* `BarNatan.SaddleSurface.saddleProfile`, `BarNatan.SaddleSurface.isCobordism_saddle`,
  `BarNatan.SaddleSurface.exists_collar_saddle`: the example.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace BarNatan

namespace SaddleSurface

open CylinderCobordism CylinderModels

/-- The saddle surface with the profile `σ`: the points `(z, t)` of the solid cylinder with
`2 x y = σ t (1 - ‖z‖ ^ 2)`, where `z = x + i y`. -/
def surface (σ : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {q | q ∈ solidCylinder ∧ 2 * q.1.re * q.1.im = σ q.2 * (1 - ‖q.1‖ ^ 2)}

/-- A point `(z, t)` lies on the saddle surface with the profile `σ` exactly when it lies in the
solid cylinder and `2 * z.re * z.im = σ t * (1 - ‖z‖ ^ 2)`. -/
theorem mem_surface {σ : ℝ → ℝ} {z : ℂ} {t : ℝ} :
    (z, t) ∈ surface σ ↔
      (‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) ∧ 2 * z.re * z.im = σ t * (1 - ‖z‖ ^ 2) := by
  simp [surface, solidCylinder]

/-- The equation of the saddle surface with a smooth profile is smooth. -/
theorem contDiff_eqn {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)) :=
  ((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).mul
    (Complex.imCLM.contDiff.comp contDiff_fst)).sub
    ((hσ.comp contDiff_snd).mul (contDiff_const.sub
      (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2))))

/-- The differential of the equation of the saddle surface. -/
theorem fderiv_eqn_apply {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2))) q v =
      (2 * q.1.im + 2 * σ q.2 * q.1.re) * v.1.re +
        (2 * q.1.re + 2 * σ q.2 * q.1.im) * v.1.im -
        deriv σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)) * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hd : HasDerivAt σ (deriv σ q.2) q.2 := (hσ.differentiable (by simp) q.2).hasDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => σ q.2)
      (deriv σ q.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) q := hd.comp_hasFDerivAt q hasFDerivAt_snd
  have h4 := ((h1.const_mul 2).mul h2).sub (h3.mul (((h1.pow 2).add (h2.pow 2)).const_sub 1))
  have h5 : fderiv ℝ (fun q : ℂ × ℝ =>
      2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2))) q = _ := h4.fderiv
  rw [h5]
  simp
  ring

/-- The saddle surface with a smooth profile `σ` which stays between `-1` and `1` and has only
simple zeros, none of them at the two ends of the interval, is a cobordism from its bottom level
to its top level, when these two levels are smoothings. -/
theorem isCobordism_surface {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, σ t ^ 2 < 1)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, σ t = 0 → 0 < t ∧ t < 1 ∧ deriv σ t ≠ 0)
    (h0 : IsSmoothing {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = σ 0 * (1 - ‖z‖ ^ 2)})
    (h1 : IsSmoothing {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = σ 1 * (1 - ‖z‖ ^ 2)}) :
    IsCobordism {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = σ 0 * (1 - ‖z‖ ^ 2)}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = σ 1 * (1 - ‖z‖ ^ 2)}
      (surface σ) := by
  have hiff : ∀ q : ℂ × ℝ, 2 * q.1.re * q.1.im = σ q.2 * (1 - ‖q.1‖ ^ 2) ↔
      2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)) = 0 := fun q => by
    rw [← re_mul_re_add_im_mul_im, sub_eq_zero, sq, sq]
  have hclosed : IsClosed {q : ℂ × ℝ | 2 * q.1.re * q.1.im = σ q.2 * (1 - ‖q.1‖ ^ 2)} :=
    isClosed_eq (by fun_prop) ((hσ.continuous.comp continuous_snd).mul (by fun_prop))
  refine ⟨h0, h1, ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right hclosed,
    fun q hq => hq.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp1 : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1.1
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := hp.1.2
    have hpe := (hiff p).1 hp.2
    have hn := re_mul_re_add_im_mul_im p.1
    by_cases hd : p.1.re ^ 2 = p.1.im ^ 2
    · have hlt1 : ‖p.1‖ < 1 := by
        refine lt_of_le_of_ne hp1 fun h1 => ?_
        rw [h1] at hn
        have hs : p.1.re ^ 2 + p.1.im ^ 2 = 1 := by linarith
        rw [hs] at hpe
        have hxy : p.1.re * p.1.im = 0 := by linarith
        have h2 : p.1.re ^ 2 = 1 / 2 := by linarith
        have h3 : p.1.im ^ 2 = 1 / 2 := by linarith
        have h4 : (p.1.re * p.1.im) ^ 2 = 1 / 4 := by
          rw [mul_pow, h2, h3]
          norm_num
        rw [hxy] at h4
        norm_num at h4
      by_cases hz : p.1 = 0
      · have hσ0 : σ p.2 = 0 := by
          rw [hz] at hpe
          simpa using hpe
        obtain ⟨ht0, ht1, hd'⟩ := hreg p.2 hp2 hσ0
        refine ⟨{q | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ deriv σ q.2 ≠ 0},
          fun q => 2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              ((isOpen_lt continuous_snd continuous_const).inter
                (isOpen_ne_fun ((hσ.continuous_deriv (by simp)).comp continuous_snd)
                  continuous_const))), ⟨hlt1, ht0, ht1, hd'⟩, contDiff_eqn hσ,
          fun q hq => ⟨(0, 1), ⟨fun h => absurd h hq.1.ne, fun h => h.elim
            (fun h => absurd h hq.2.1.ne') fun h => absurd h hq.2.2.1.ne⟩, ?_⟩, ?_⟩
        · rw [fderiv_eqn_apply hσ]
          have hq1 : ‖q.1‖ ^ 2 < 1 := by
            have := norm_nonneg q.1
            nlinarith [hq.1]
          rw [← re_mul_re_add_im_mul_im] at hq1
          simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, mul_one, zero_sub]
          intro h0'
          rcases mul_eq_zero.1 (neg_eq_zero.1 h0') with h | h
          · exact hq.2.2.2 h
          · nlinarith
        · ext q
          constructor
          · rintro ⟨hq, hqU⟩
            exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
          · rintro ⟨hqU, hq, hq0⟩
            exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
      · refine ⟨{q | q.1 ≠ 0 ∧ ‖q.1‖ < 1 ∧ σ q.2 ^ 2 < 1},
          fun q => 2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
          (isOpen_ne_fun continuous_fst continuous_const).inter
            ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
              (isOpen_lt ((hσ.continuous.comp continuous_snd).pow 2) continuous_const)),
          ⟨hz, hlt1, hlt p.2 hp2⟩, contDiff_eqn hσ, fun q hq =>
            ⟨(⟨2 * q.1.im + 2 * σ q.2 * q.1.re, 2 * q.1.re + 2 * σ q.2 * q.1.im⟩, 0),
              ⟨fun h => absurd h hq.2.1.ne, fun _ => rfl⟩, ?_⟩, ?_⟩
        · rw [fderiv_eqn_apply hσ]
          have hq0 : q.1.re ≠ 0 ∨ q.1.im ≠ 0 := by
            by_contra h
            rw [not_or, not_not, not_not] at h
            exact hq.1 (Complex.ext (by simpa using h.1) (by simpa using h.2))
          have := saddle_grad_pos hq0 hq.2.2
          simp only [mul_zero, sub_zero]
          nlinarith
        · ext q
          constructor
          · rintro ⟨hq, hqU⟩
            exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
          · rintro ⟨hqU, hq, hq0⟩
            exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
    · refine ⟨{q | q.1.re ^ 2 ≠ q.1.im ^ 2},
        fun q => 2 * q.1.re * q.1.im - σ q.2 * (1 - (q.1.re ^ 2 + q.1.im ^ 2)),
        isOpen_ne_fun (by fun_prop) (by fun_prop), hd, contDiff_eqn hσ,
        fun q hq => ⟨(Complex.I * q.1, 0), ⟨fun _ => ?_, fun _ => rfl⟩, ?_⟩, ?_⟩
      · show q.1.re * (Complex.I * q.1).re + q.1.im * (Complex.I * q.1).im = 0
        rw [Complex.I_mul_re, Complex.I_mul_im]
        ring
      · rw [fderiv_eqn_apply hσ]
        simp only [Complex.I_mul_re, Complex.I_mul_im, mul_zero, sub_zero]
        have hq' : q.1.re ^ 2 - q.1.im ^ 2 ≠ 0 := sub_ne_zero.2 hq
        intro h0'
        exact hq' (by linear_combination h0' / 2)
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (hiff q).1 hq.2⟩
        · rintro ⟨hqU, hq, hq0⟩
          exact ⟨⟨hq, (hiff q).2 hq0⟩, hqU⟩
  · intro z
    simp only [surface, mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, le_refl, zero_le_one,
      and_self, and_true]
  · intro z
    simp only [surface, mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, le_refl, zero_le_one,
      and_self, and_true]
  · intro z t hz
    simp only [surface, mem_ofPred_eq, solidCylinder, mem_prod, mem_Icc, mem_closedBall_zero_iff,
      hz, le_refl, true_and, mem_insert_iff, mem_singleton_iff]
    rw [← re_mul_im_eq_zero_iff_of_norm_eq_one hz]
    constructor
    · rintro ⟨ht, he⟩
      exact ⟨by linarith, ht⟩
    · rintro ⟨he, ht⟩
      exact ⟨ht, by linarith⟩

/-- A saddle surface whose profile is constant near each of the two ends of the interval is a
product near the two discs: its levels near `0` are its bottom level and its levels near `1` are
its top level. -/
theorem exists_collar {σ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t, 0 ≤ t → t < ε → σ t = σ 0) (h1 : ∀ t, 1 - ε < t → t ≤ 1 → σ t = σ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε → ((z, t) ∈ surface σ ↔ (z, (0 : ℝ)) ∈ surface σ)) ∧
      (1 - ε < t → t ≤ 1 → ((z, t) ∈ surface σ ↔ (z, (1 : ℝ)) ∈ surface σ)) := by
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have key : ∀ (z : ℂ) (t e : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ e → e ≤ 1 → σ t = σ e →
      ((z, t) ∈ surface σ ↔ (z, e) ∈ surface σ) := by
    intro z t e ht ht' he he' h
    rw [mem_surface, mem_surface, h]
    constructor
    · rintro ⟨⟨hz, -, -⟩, h2⟩
      exact ⟨⟨hz, he, he'⟩, h2⟩
    · rintro ⟨⟨hz, -, -⟩, h2⟩
      exact ⟨⟨hz, ht, ht'⟩, h2⟩
  refine ⟨min ε 1, hε', fun z t => ⟨fun ht ht' => ?_, fun ht ht' => ?_⟩⟩
  · exact key z t 0 ht (ht'.trans_le (min_le_right _ _)).le le_rfl zero_le_one
      (h0 t ht (ht'.trans_le (min_le_left _ _)))
  · have hgt : 1 - ε < t := lt_of_le_of_lt (by linarith [min_le_left ε 1]) ht
    have hgt0 : 0 < t := lt_of_le_of_lt (by linarith [min_le_right ε 1]) ht
    exact key z t 1 hgt0.le ht' zero_le_one le_rfl (h1 t hgt ht')

/-! ### A saddle that is a product near the two discs -/

/-- The profile of a saddle: `-1 / 4` up to the level `1 / 4`, equal to `t - 1 / 2` between the
levels `3 / 8` and `5 / 8`, and `1 / 4` from the level `3 / 4` on. -/
noncomputable def saddleProfile (t : ℝ) : ℝ :=
  -(1 / 4) + Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) -
    Reparam.step (5 / 8) (3 / 4) t * (t - 3 / 4)

/-- The profile of the saddle is smooth. -/
theorem contDiff_saddleProfile : ContDiff ℝ ∞ saddleProfile :=
  (contDiff_const.add ((Reparam.contDiff_step _ _).mul (contDiff_id.sub contDiff_const))).sub
    ((Reparam.contDiff_step _ _).mul (contDiff_id.sub contDiff_const))

/-- Up to the level `1 / 4` the profile of the saddle is `-(1 / 4)`. -/
theorem saddleProfile_of_le {t : ℝ} (h : t ≤ 1 / 4) : saddleProfile t = -(1 / 4) := by
  rw [saddleProfile, Reparam.step_of_le (by norm_num) h,
    Reparam.step_of_le (by norm_num) (by linarith)]
  ring

/-- Between the levels `3 / 8` and `5 / 8` the profile of the saddle is `t - 1 / 2`. -/
theorem saddleProfile_of_mem {t : ℝ} (h : 3 / 8 ≤ t) (h' : t ≤ 5 / 8) :
    saddleProfile t = t - 1 / 2 := by
  rw [saddleProfile, Reparam.step_of_ge (by norm_num) h, Reparam.step_of_le (by norm_num) h']
  ring

/-- From the level `3 / 4` on the profile of the saddle is `1 / 4`. -/
theorem saddleProfile_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : saddleProfile t = 1 / 4 := by
  rw [saddleProfile, Reparam.step_of_ge (by norm_num) (by linarith),
    Reparam.step_of_ge (by norm_num) h]
  ring

/-- The profile of the saddle is negative below the level `1 / 2`, and at least `-1 / 4`. -/
theorem saddleProfile_neg {t : ℝ} (h : t < 1 / 2) :
    -(1 / 4) ≤ saddleProfile t ∧ saddleProfile t < 0 := by
  rcases le_total t (1 / 4) with h1 | h1
  · rw [saddleProfile_of_le h1]
    norm_num
  rcases le_total t (3 / 8) with h2 | h2
  · have h3 := Reparam.step_le_one (1 / 4) (3 / 8) t
    have h4 := Reparam.step_nonneg (1 / 4) (3 / 8) t
    have h5 : Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) ≤ 1 * (1 / 8) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    have h6 : 0 ≤ Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) := mul_nonneg h4 (by linarith)
    rw [saddleProfile, Reparam.step_of_le (by norm_num) (by linarith : t ≤ 5 / 8)]
    constructor <;> linarith
  · rw [saddleProfile_of_mem h2 (by linarith)]
    constructor <;> linarith

/-- The profile of the saddle is positive above the level `1 / 2`, and at most `1 / 4`. -/
theorem saddleProfile_pos {t : ℝ} (h : 1 / 2 < t) :
    0 < saddleProfile t ∧ saddleProfile t ≤ 1 / 4 := by
  rcases le_total (3 / 4) t with h1 | h1
  · rw [saddleProfile_of_ge h1]
    norm_num
  rcases le_total (5 / 8) t with h2 | h2
  · have h3 := Reparam.step_le_one (5 / 8) (3 / 4) t
    have h4 := Reparam.step_nonneg (5 / 8) (3 / 4) t
    have h5 : Reparam.step (5 / 8) (3 / 4) t * (3 / 4 - t) ≤ 1 * (3 / 4 - t) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have h6 : 0 ≤ Reparam.step (5 / 8) (3 / 4) t * (3 / 4 - t) := mul_nonneg h4 (by linarith)
    rw [saddleProfile, Reparam.step_of_ge (by norm_num) (by linarith : (3 : ℝ) / 8 ≤ t)]
    constructor <;> nlinarith
  · rw [saddleProfile_of_mem (by linarith) h2]
    constructor <;> linarith

/-- The square of the profile of the saddle is less than `1`. -/
theorem saddleProfile_sq_lt_one (t : ℝ) : saddleProfile t ^ 2 < 1 := by
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · have := saddleProfile_neg h
    nlinarith
  · rw [h, saddleProfile_of_mem (by norm_num) (by norm_num)]
    norm_num
  · have := saddleProfile_pos h
    nlinarith

/-- The profile of the saddle vanishes only at the level `1 / 2`. -/
theorem eq_half_of_saddleProfile_eq_zero {t : ℝ} (h : saddleProfile t = 0) : t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h' | h' | h'
  · exact absurd h (saddleProfile_neg h').2.ne
  · exact h'
  · exact absurd h (saddleProfile_pos h').1.ne'

/-- Strictly between the levels `3 / 8` and `5 / 8` the profile of the saddle has derivative `1`. -/
theorem deriv_saddleProfile {t : ℝ} (h : 3 / 8 < t) (h' : t < 5 / 8) :
    deriv saddleProfile t = 1 := by
  have he : saddleProfile =ᶠ[𝓝 t] fun s => s - 1 / 2 := by
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with s hs hs'
    exact saddleProfile_of_mem hs.le hs'.le
  rw [he.deriv_eq]
  simp

/-- **The saddle.**  The saddle surface with the profile of a saddle is a cobordism from the
two arcs through the quadrants where `x y < 0`, in the bottom disc, to the two arcs through the
quadrants where `x y > 0`, in the top disc, when these two curves are smoothings. -/
theorem isCobordism_saddle
    (h0 : IsSmoothing {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = -(1 / 4) * (1 - ‖z‖ ^ 2)})
    (h1 : IsSmoothing {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = 1 / 4 * (1 - ‖z‖ ^ 2)}) :
    IsCobordism {1, -1, Complex.I, -Complex.I}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = -(1 / 4) * (1 - ‖z‖ ^ 2)}
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 2 * z.re * z.im = 1 / 4 * (1 - ‖z‖ ^ 2)}
      (surface saddleProfile) := by
  have e0 : saddleProfile 0 = -(1 / 4) := saddleProfile_of_le (by norm_num)
  have e1 : saddleProfile 1 = 1 / 4 := saddleProfile_of_ge (by norm_num)
  have h := isCobordism_surface contDiff_saddleProfile (fun t _ => saddleProfile_sq_lt_one t)
    (fun t _ ht => by
      have ht' := eq_half_of_saddleProfile_eq_zero ht
      rw [ht', deriv_saddleProfile (by norm_num) (by norm_num)]
      norm_num) (by rwa [e0]) (by rwa [e1])
  rwa [e0, e1] at h

/-- The saddle is a product near the two discs. -/
theorem exists_collar_saddle :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε →
        ((z, t) ∈ surface saddleProfile ↔ (z, (0 : ℝ)) ∈ surface saddleProfile)) ∧
      (1 - ε < t → t ≤ 1 →
        ((z, t) ∈ surface saddleProfile ↔ (z, (1 : ℝ)) ∈ surface saddleProfile)) :=
  exists_collar (ε := 1 / 4) (by norm_num)
    (fun t _ ht => by rw [saddleProfile_of_le ht.le, saddleProfile_of_le (by norm_num)])
    fun t ht _ => by rw [saddleProfile_of_ge (by linarith), saddleProfile_of_ge (by norm_num)]

/-- The level of the saddle at the height `1 / 2` is the pair of the two diameters of the disc
along the axes, which cross at the origin. -/
theorem mem_surface_saddleProfile_half (z : ℂ) :
    (z, (1 / 2 : ℝ)) ∈ surface saddleProfile ↔ ‖z‖ ≤ 1 ∧ z.re * z.im = 0 := by
  rw [mem_surface, saddleProfile_of_mem (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨⟨hz, -, -⟩, h⟩
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨hz, by norm_num, by norm_num⟩, by linarith⟩

end SaddleSurface

end BarNatan
