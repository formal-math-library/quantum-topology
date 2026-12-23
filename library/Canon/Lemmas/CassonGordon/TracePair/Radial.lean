/-
Radial functions for the handle of a rational surgery trace.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial functions of the trace of a surgery

The radius `ρ` of a point of the plane and the number `ρ - ρ⁻¹` determine each other.  Multiplying
this number by a positive `s` is a smooth change of the plane, also at the origin; these changes
glue a handle to the cylinder over a zero surgery.

## Main definitions and results

* `Knot.CassonGordon.hyperbolicRadius`: the inverse of `ρ ↦ ρ - ρ⁻¹`.
* `Knot.CassonGordon.discStretch`, `Knot.CassonGordon.discStretch_inv`: the changes of the plane.
* `Knot.CassonGordon.exists_blendRadius`: the radius `hyperbolicRadius` blended to the identity.
* `Knot.CassonGordon.levelScale`: the identity near zero, one from two on.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Knot.CassonGordon

/-- The positive `ρ` with `ρ - ρ⁻¹ = t`. -/
def hyperbolicRadius (t : ℝ) : ℝ := (t + √(t ^ 2 + 4)) / 2

/-- The radius is positive. -/
theorem hyperbolicRadius_pos (t : ℝ) : 0 < hyperbolicRadius t := by
  have h1 : |t| < √(t ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have h2 := neg_abs_le t
  rw [hyperbolicRadius]
  linarith

/-- The defining equation. -/
theorem hyperbolicRadius_sub_inv (t : ℝ) : hyperbolicRadius t - (hyperbolicRadius t)⁻¹ = t := by
  have h := hyperbolicRadius_pos t
  field_simp
  rw [hyperbolicRadius]
  have := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 by positivity)
  ring_nf
  ring_nf at this
  linarith

/-- The radius undoes `ρ ↦ ρ - ρ⁻¹`. -/
theorem hyperbolicRadius_sub_inv_self {ρ : ℝ} (hρ : 0 < ρ) :
    hyperbolicRadius (ρ - ρ⁻¹) = ρ := by
  have h : √((ρ - ρ⁻¹) ^ 2 + 4) = ρ + ρ⁻¹ :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by field_simp; ring)
  rw [hyperbolicRadius, h]
  ring

/-- The radius is smooth. -/
theorem contDiff_hyperbolicRadius {n : ℕ∞} : ContDiff ℝ n hyperbolicRadius :=
  (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt fun t =>
    (show (0 : ℝ) < t ^ 2 + 4 by positivity).ne')).div_const 2

/-- The radius increases. -/
theorem strictMono_hyperbolicRadius : StrictMono hyperbolicRadius := fun a b hab => by
  by_contra h
  rw [not_lt] at h
  have h' := inv_anti₀ (hyperbolicRadius_pos b) h
  linarith [hyperbolicRadius_sub_inv a, hyperbolicRadius_sub_inv b]

/-- The radius of zero is one. -/
theorem hyperbolicRadius_zero : hyperbolicRadius 0 = 1 := by
  simpa using hyperbolicRadius_sub_inv_self one_pos

/-- The radius exceeds one at positive arguments. -/
theorem one_lt_hyperbolicRadius {t : ℝ} (ht : 0 < t) : 1 < hyperbolicRadius t :=
  hyperbolicRadius_zero ▸ strictMono_hyperbolicRadius ht

/-- The denominator of the factor of `discStretch`. -/
def stretchDenominator (s R : ℝ) : ℝ := √(s ^ 2 * (1 - R) ^ 2 + 4 * R) + s * (1 - R)

/-- The denominator is positive. -/
theorem stretchDenominator_pos {s : ℝ} (hs : 0 < s) (R : ℝ) :
    0 < stretchDenominator s R := by
  rw [stretchDenominator]
  rcases lt_or_ge R 1 with h | h
  · have := Real.sqrt_nonneg (s ^ 2 * (1 - R) ^ 2 + 4 * R)
    nlinarith
  · have h1 : s * (R - 1) < √(s ^ 2 * (1 - R) ^ 2 + 4 * R) := by
      rw [Real.lt_sqrt (by nlinarith)]
      nlinarith
    linarith

/-- The plane stretched by `s`: the number `ρ - ρ⁻¹` of a point of radius `ρ` is multiplied
by `s`. -/
def discStretch (s : ℝ) (z : ℂ) : ℂ := (2 / stretchDenominator s (‖z‖ ^ 2)) • z

/-- The stretch keeps the origin. -/
@[simp]
theorem discStretch_zero (s : ℝ) : discStretch s 0 = 0 := smul_zero _

/-- The stretch of a point off the origin. -/
theorem discStretch_of_ne_zero {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ≠ 0) :
    discStretch s z = (hyperbolicRadius (s * (‖z‖ - ‖z‖⁻¹)) / ‖z‖) • z := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [discStretch]
  congr 1
  have hD := stretchDenominator_pos hs (‖z‖ ^ 2)
  rw [stretchDenominator] at hD ⊢
  have e : s ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 + 4 * ‖z‖ ^ 2 =
      ‖z‖ ^ 2 * ((s * (‖z‖ - ‖z‖⁻¹)) ^ 2 + 4) := by
    field_simp
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le] at hD ⊢
  have hq := Real.sq_sqrt (show 0 ≤ (s * (‖z‖ - ‖z‖⁻¹)) ^ 2 + 4 by positivity)
  have he : ‖z‖ * (s * (‖z‖ - ‖z‖⁻¹)) = s * (‖z‖ ^ 2 - 1) := by field_simp
  rw [hyperbolicRadius, div_eq_div_iff hD.ne' hρ.ne']
  linear_combination (-‖z‖ / 2) * hq -
    ((√((s * (‖z‖ - ‖z‖⁻¹)) ^ 2 + 4) + s * (‖z‖ - ‖z‖⁻¹)) / 2) * he

/-- The radius of a stretched point off the origin. -/
theorem norm_discStretch {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ≠ 0) :
    ‖discStretch s z‖ = hyperbolicRadius (s * (‖z‖ - ‖z‖⁻¹)) := by
  rw [discStretch_of_ne_zero hs hz, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (hyperbolicRadius_pos _) (norm_pos_iff.2 hz)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- **The stretch by the inverse undoes the stretch.** -/
theorem discStretch_inv {s : ℝ} (hs : 0 < s) (z : ℂ) : discStretch s⁻¹ (discStretch s z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn := norm_discStretch hs hz
  have hz' : discStretch s z ≠ 0 := norm_pos_iff.1 (hn ▸ hyperbolicRadius_pos _)
  rw [discStretch_of_ne_zero (inv_pos.2 hs) hz', hn, hyperbolicRadius_sub_inv,
    inv_mul_cancel_left₀ hs.ne', hyperbolicRadius_sub_inv_self (norm_pos_iff.2 hz),
    discStretch_of_ne_zero hs hz, smul_smul]
  rw [div_mul_div_comm, mul_comm (hyperbolicRadius _), div_self, one_smul]
  exact mul_ne_zero (norm_ne_zero_iff.2 hz) (hyperbolicRadius_pos _).ne'

/-- The stretch commutes with rotations. -/
theorem discStretch_mul (s : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    discStretch s (c * z) = c * discStretch s z := by
  rw [discStretch, discStretch, norm_mul, hc, one_mul, mul_smul_comm]

/-- The stretch is smooth in the factor and the point. -/
theorem contDiffOn_discStretch :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => discStretch q.1 q.2) (Ioi 0 ×ˢ univ) := by
  intro q hq
  have hs : 0 < q.1 := hq.1
  refine ContDiffAt.contDiffWithinAt ?_
  have hR : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_snd
  have hin : 0 < q.1 ^ 2 * (1 - ‖q.2‖ ^ 2) ^ 2 + 4 * ‖q.2‖ ^ 2 := by
    rcases eq_or_ne q.2 0 with h | h
    · simp [h]
      positivity
    · have := norm_pos_iff.2 h
      positivity
  have hD : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => stretchDenominator q.1 (‖q.2‖ ^ 2)) q :=
    ((((contDiffAt_fst.pow 2).mul ((contDiffAt_const.sub hR).pow 2)).add
      (contDiffAt_const.mul hR)).sqrt hin.ne').add (contDiffAt_fst.mul (contDiffAt_const.sub hR))
  exact (contDiffAt_const.div hD (stretchDenominator_pos hs _).ne').smul contDiffAt_snd

/-- The identity near zero, one from two on. -/
def levelScale (m : ℝ) : ℝ := m * (1 - smoothTransition (m - 1)) + smoothTransition (m - 1)

/-- Near zero it is the identity. -/
theorem levelScale_of_le {m : ℝ} (h : m ≤ 1) : levelScale m = m := by
  simp [levelScale, smoothTransition.zero_of_nonpos (by linarith : m - 1 ≤ 0)]

/-- From two on it is one. -/
theorem levelScale_of_two_le {m : ℝ} (h : 2 ≤ m) : levelScale m = 1 := by
  simp [levelScale, smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ m - 1)]

/-- It is positive at positive numbers. -/
theorem levelScale_pos {m : ℝ} (h : 0 < m) : 0 < levelScale m := by
  have h0 := smoothTransition.nonneg (m - 1)
  have h1 := smoothTransition.le_one (m - 1)
  rw [levelScale]
  rcases h0.lt_or_eq with h2 | h2
  · nlinarith
  · rw [← h2]
    linarith

/-- It is at most two. -/
theorem levelScale_le_two {m : ℝ} : levelScale m ≤ 2 := by
  have h0 := smoothTransition.nonneg (m - 1)
  have h1 := smoothTransition.le_one (m - 1)
  rcases le_or_gt m 2 with h | h
  · rw [levelScale]
    nlinarith
  · rw [levelScale_of_two_le h.le]
    norm_num

/-- It is smooth. -/
theorem contDiff_levelScale {n : ℕ∞} : ContDiff ℝ n levelScale :=
  (contDiff_id.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))).add
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The derivative of the radius at nonnegative arguments is at least one half. -/
theorem one_half_le_deriv_hyperbolicRadius {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, 1 / 2 ≤ d ∧ HasDerivAt hyperbolicRadius d t := by
  refine ⟨(1 + 2 * t / (2 * √(t ^ 2 + 4))) / 2, ?_, ?_⟩
  · have : 0 ≤ 2 * t / (2 * √(t ^ 2 + 4)) := by positivity
    linarith
  · have h := ((hasDerivAt_pow 2 t).add_const (4 : ℝ)).sqrt
      (show t ^ 2 + 4 ≠ 0 by positivity)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact ((hasDerivAt_id t).add h).div_const 2

/-- **The radius blended to the identity.** -/
theorem exists_blendRadius : ∃ f : ℝ → ℝ, ∃ L : ℝ, 1 ≤ L ∧ ContDiff ℝ ∞ f ∧
    (∀ m, 0 ≤ m → 0 < deriv f m) ∧ (∀ m ≤ (1 : ℝ), f m = hyperbolicRadius m) ∧
    (∀ m, L ≤ m → f m = m) := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc.norm).bddAbove (s := _ '' Icc (0 : ℝ) 1)
  have hS : ∀ x, |deriv smoothTransition x| ≤ max C 0 := fun x => by
    rcases lt_or_ge x 0 with h | h
    · rw [((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy =>
          smoothTransition.zero_of_nonpos (le_of_lt hy))).deriv]
      simp
    rcases lt_or_ge 1 x with h' | h'
    · rw [((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds h') fun y hy =>
          smoothTransition.one_of_one_le (le_of_lt hy))).deriv]
      simp
    exact le_max_of_le_left (hC ⟨x, ⟨h, h'⟩, rfl⟩)
  set A := 3 * max C 0 + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; have := le_max_right C 0; linarith
  let f : ℝ → ℝ := fun m =>
    m + (hyperbolicRadius m - m) * (1 - smoothTransition ((m - 1) / A))
  refine ⟨f, 1 + A, by linarith, ?_, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · exact contDiff_id.add ((contDiff_hyperbolicRadius.sub contDiff_id).mul
      (contDiff_const.sub (smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const A))))
  · obtain ⟨d, hd, hψ⟩ := one_half_le_deriv_hyperbolicRadius hm
    have hs : HasDerivAt smoothTransition (deriv smoothTransition ((m - 1) / A)) ((m - 1) / A) :=
      ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
    have h := (hasDerivAt_id m).add ((hψ.sub (hasDerivAt_id m)).mul
      ((hs.comp m (((hasDerivAt_id m).sub_const 1).div_const A)).const_sub 1))
    rw [show deriv f m = _ from h.deriv]
    have hgap : |hyperbolicRadius m - m| ≤ 1 := by
      have h1 := hyperbolicRadius_sub_inv m
      have h2 : (1 : ℝ) ≤ hyperbolicRadius m :=
        hyperbolicRadius_zero ▸ strictMono_hyperbolicRadius.monotone hm
      have h3 : (hyperbolicRadius m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      have h4 : 0 < (hyperbolicRadius m)⁻¹ := inv_pos.2 (hyperbolicRadius_pos m)
      rw [abs_le]
      constructor <;> linarith
    have h5 : |(hyperbolicRadius m - m) * (deriv smoothTransition ((m - 1) / A) * (1 / A))| ≤
        max C 0 / A := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / A by positivity)]
      calc |hyperbolicRadius m - m| * (|deriv smoothTransition ((m - 1) / A)| * (1 / A))
          ≤ 1 * (max C 0 * (1 / A)) := by
            gcongr
            exact hS _
        _ = max C 0 / A := by ring
    have h6 : max C 0 / A < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have := le_max_right C 0
      linarith
    have h7 := (abs_le.1 h5).2
    have h8 := smoothTransition.nonneg ((m - 1) / A)
    have h9 := smoothTransition.le_one ((m - 1) / A)
    simp only [id_eq, Function.comp_apply, Pi.sub_apply]
    nlinarith
  · simp only [f]
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))]
    ring
  · simp only [f]
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
    ring

end Knot.CassonGordon
