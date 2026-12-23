/-
A plane loop with a straight window.
-/
import Canon.Bridge.Proofs.Knot.LongKnot.PlanarUnknot
import Canon.Bridge.Proofs.Knot.LongKnot.WindowReparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A plane loop with a straight window

An unknot of the plane `z = 0` that runs up the line `x = 1` at speed `2π` for parameters near `0`:
a radial graph over the unit circle, flattened where the cosine is at least one half.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.Knot

/-- A loop of the plane `z = 0` with the straight window `(1, 2π s, 0)`. -/
theorem exists_flatLoop : ∃ P : Knot, P.1.IsUnknot ∧ (∀ t, P.curve t 2 = 0) ∧
    ∀ s, |s| ≤ 1 / 8 → P.curve s = !₂[1, 2 * π * s, 0] := by
  set χ : ℝ → ℝ := fun u => smoothTransition (4 * (cos u - 1 / 4)) with hχ
  set D : ℝ → ℝ := fun u => 1 - χ u * (1 - cos u) with hD
  have hDs : ContDiff ℝ ∞ D := contDiff_const.sub
    ((smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_cos.sub contDiff_const))).mul
      (contDiff_const.sub contDiff_cos))
  have hpos : ∀ u, 0 < D u := fun u => by
    rcases le_or_gt (cos u) (1 / 4) with h | h
    · have : χ u = 0 := smoothTransition.zero_of_nonpos (by linarith)
      simp [hD, this]
    · have h1 : χ u * (1 - cos u) ≤ 1 - cos u :=
        mul_le_of_le_one_left (by linarith [cos_le_one u]) (smoothTransition.le_one _)
      simp only [hD]
      linarith
  set g : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => (D (2 * π * t))⁻¹ • !₂[cos (2 * π * t), sin (2 * π * t), 0] with hg
  have hk : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
  have hinv : ContDiff ℝ ∞ fun t => (D (2 * π * t))⁻¹ :=
    (hDs.comp hk).inv fun t => (hpos _).ne'
  have hgs : ContDiff ℝ ∞ g := hinv.smul (contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact contDiff_cos.comp hk
    · exact contDiff_sin.comp hk
    · exact contDiff_const)
  have hg0 : ∀ t, g t 0 = cos (2 * π * t) / D (2 * π * t) := fun t => by
    simp [hg, div_eq_inv_mul]
  have hg1 : ∀ t, g t 1 = sin (2 * π * t) / D (2 * π * t) := fun t => by
    simp [hg, div_eq_inv_mul]
  obtain ⟨K, hK⟩ : ∃ K : Knot, K.curve = g := by
    refine ⟨ofCurve g hgs (fun t => ?_) (fun t e => ?_) (fun a b e => ?_), rfl⟩
    · simp [hg, hD, hχ, mul_add]
    · set u := 2 * π * t with hu
      have hd : HasDerivAt (fun s => 2 * π * s) (2 * π * 1) t :=
        (hasDerivAt_id' t).const_mul (2 * π)
      have hDd := (hDs.differentiable (by simp) u).hasDerivAt.comp t hd
      have h := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hgs.differentiable (by simp) t).hasDerivAt
      have hx := (h 0).unique ((((hasDerivAt_cos u).comp t hd).div hDd
        (hpos _).ne').congr_of_eventuallyEq (Eventually.of_forall hg0))
      have hy := (h 1).unique ((((hasDerivAt_sin u).comp t hd).div hDd
        (hpos _).ne').congr_of_eventuallyEq (Eventually.of_forall hg1))
      simp only [e, map_zero, Function.comp_apply] at hx hy
      rw [eq_comm, div_eq_zero_iff] at hx hy
      have h0 := hx.resolve_right (pow_ne_zero _ (hpos _).ne')
      have h1 := hy.resolve_right (pow_ne_zero _ (hpos _).ne')
      have : 2 * π * D u = 0 := by
        linear_combination -sin u * h0 + cos u * h1 - 2 * π * D u * sin_sq_add_cos_sq u
      exact absurd this (mul_ne_zero (by positivity) (hpos u).ne')
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
      simp only [hg0, hg1] at h0 h1
      have hp := hpos (2 * π * a)
      have hq := hpos (2 * π * b)
      generalize D (2 * π * a) = p at h0 h1 hp
      generalize D (2 * π * b) = q at h0 h1 hq
      rw [div_eq_div_iff hp.ne' hq.ne'] at h0 h1
      have hpq : p = q := by
        refine (sq_eq_sq₀ hp.le hq.le).1 ?_
        linear_combination -(cos (2 * π * a) * q + cos (2 * π * b) * p) * h0 -
          (sin (2 * π * a) * q + sin (2 * π * b) * p) * h1 +
          q ^ 2 * sin_sq_add_cos_sq (2 * π * a) - p ^ 2 * sin_sq_add_cos_sq (2 * π * b)
      rw [← hpq] at h0 h1
      have hc := mul_right_cancel₀ hp.ne' h0
      have hs := mul_right_cancel₀ hp.ne' h1
      obtain ⟨n, hn⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hc hs)
      have : a = b + n := mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (by linarith)
      rw [this, AddCircle.coe_add, add_eq_left]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨n, by simp⟩
  set φ : ℝ → ℝ := fun s => arctan (2 * π * s) / (2 * π) with hφ
  have hφd : ∀ s, 0 < deriv φ s := fun s => by
    rw [hφ, (((hasDerivAt_id' s).const_mul (2 * π)).arctan.div_const (2 * π)).deriv]
    positivity
  obtain ⟨h, hh⟩ := CircleReparam.exists_eq_on (φ := φ) ((contDiff_arctan.comp hk).div_const _) hφd
    (a := -1 / 8) (b := 1 / 8) (by norm_num) (by norm_num) (by
      have h1 := arctan_lt_pi_div_two (2 * π * (1 / 8))
      have h2 := neg_pi_div_two_lt_arctan (2 * π * (-1 / 8))
      simp only [hφ]
      rw [div_add_one (by positivity), div_lt_div_iff_of_pos_right (by positivity)]
      linarith [pi_pos])
  have hz : ∀ t, (K.reparam h).curve t 2 = 0 := fun t => by
    simp [Canon.Knot.reparam_curve, hK, hg]
  refine ⟨K.reparam h, isUnknot_of_planar hz, hz, fun s hs => ?_⟩
  rw [Canon.Knot.reparam_curve, hK, hh s ⟨by linarith [(abs_le.1 hs).1], (abs_le.1 hs).2⟩]
  set u := arctan (2 * π * s) with hu
  have hu' : 2 * π * φ s = u := by simp only [hφ, hu]; field_simp
  have hc : 1 / 2 ≤ cos u := by
    rw [hu, cos_arctan, one_div_le_one_div (by norm_num) (by positivity),
      sqrt_le_left (by norm_num)]
    have h1 : π ^ 2 ≤ 16 := by nlinarith [pi_pos, pi_le_four]
    have h2 : s ^ 2 ≤ 1 / 64 := by nlinarith [sq_abs s, abs_nonneg s]
    nlinarith [mul_le_mul h1 h2 (sq_nonneg s) (by norm_num : (0 : ℝ) ≤ 16)]
  have hDu : D u = cos u := by
    simp only [hD, hχ]
    rw [smoothTransition.one_of_one_le (by linarith)]
    ring
  simp only [hg, hu', hDu]
  ext i
  fin_cases i
  · simp [inv_mul_cancel₀ (show cos u ≠ 0 by linarith)]
  · simp [← div_eq_inv_mul, ← tan_eq_sin_div_cos, hu, tan_arctan]
  · simp

end Canon.Knot
