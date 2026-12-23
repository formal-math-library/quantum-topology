/-
The inverse of a steep function of the line, and smooth functions between two others.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# The inverse of a steep function; a smooth function between two others

Two facts of one-variable calculus used to move a strand in a picture made of graphs.

## Main results

* `MonotoneInterpolation.exists_inverse_of_one_lt_deriv`: a smooth function of the line with
  derivative larger than `1` has a smooth inverse, whose derivative lies between `0` and `1`.
* `MonotoneInterpolation.exists_contDiff_between`: a smooth function which lies between two
  others near the ends of an interval can be changed inside the interval into one which lies
  between them on the whole interval.
-/

open Set
open scoped ContDiff

namespace MonotoneInterpolation

/-- A function of the line with derivative larger than `1` is onto. -/
theorem surjective_of_one_lt_deriv {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkd : ∀ u, 1 < deriv k u) : Function.Surjective k := by
  have hdiff : Differentiable ℝ k := hk.differentiable (by simp)
  have hmv : ∀ x y : ℝ, x ≤ y → y - x ≤ k y - k x := by
    intro x y hxy
    have h := Convex.mul_sub_le_image_sub_of_le_deriv (D := univ) convex_univ
      hdiff.continuous.continuousOn hdiff.differentiableOn (C := 1)
      (fun u _ => (hkd u).le) x (mem_univ x) y (mem_univ y) hxy
    rwa [one_mul] at h
  intro v
  have h1 := hmv 0 (max 0 (v - k 0)) (le_max_left _ _)
  have h2 := hmv (min 0 (v - k 0)) 0 (min_le_left _ _)
  have h3 : min 0 (v - k 0) ≤ max 0 (v - k 0) := (min_le_left _ _).trans (le_max_left _ _)
  have hv : v ∈ Icc (k (min 0 (v - k 0))) (k (max 0 (v - k 0))) :=
    ⟨by linarith [min_le_right 0 (v - k 0)], by linarith [le_max_right 0 (v - k 0)]⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc h3 hdiff.continuous.continuousOn hv
  exact ⟨u, hu⟩

/-- **The inverse of a steep function is flat.**  A smooth function of the line with derivative
everywhere larger than `1` has a smooth inverse, whose derivative lies strictly between `0` and
`1`. -/
theorem exists_inverse_of_one_lt_deriv {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkd : ∀ u, 1 < deriv k u) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, κ (k u) = u) ∧ (∀ v, k (κ v) = v) ∧
      ∀ v, 0 < deriv κ v ∧ deriv κ v < 1 := by
  have hd : ∀ t, 0 < deriv k t := fun t => zero_lt_one.trans (hkd t)
  have hsurj := surjective_of_one_lt_deriv hk hkd
  refine ⟨Function.invFun k, contDiff_iff_contDiffAt.2 fun s => contDiffAt_invFun hk hd (hsurj s),
    invFun_apply hd, fun v => apply_invFun (hsurj v), fun v => ?_⟩
  obtain ⟨t, rfl⟩ := hsurj v
  rw [(hasDerivAt_invFun hk hd t).deriv]
  exact ⟨inv_pos.2 (hd t), inv_lt_one_of_one_lt₀ (hkd t)⟩

/-- **A smooth function between two others with prescribed ends.**  Let `lo < hi` on `[a, b]`
and let `φ` lie strictly between them on `[a, a']` and on `[b', b]`.  Then there is a smooth
function which is `φ` outside `(a, b)` and lies strictly between `lo` and `hi` on `[a, b]`. -/
theorem exists_contDiff_between {lo hi φ : ℝ → ℝ} (hlo : ContDiff ℝ ∞ lo)
    (hhi : ContDiff ℝ ∞ hi) (hφ : ContDiff ℝ ∞ φ) {a a' b' b : ℝ} (ha : a < a') (hb : b' < b)
    (hlh : ∀ x ∈ Icc a b, lo x < hi x)
    (hφa : ∀ x ∈ Icc a a', lo x < φ x ∧ φ x < hi x)
    (hφb : ∀ x ∈ Icc b' b, lo x < φ x ∧ φ x < hi x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, x ≤ a → g x = φ x) ∧ (∀ x, b ≤ x → g x = φ x) ∧
      ∀ x ∈ Icc a b, lo x < g x ∧ g x < hi x := by
  refine ⟨fun x => φ x + switch a a' x * (1 - switch b' b x) * ((lo x + hi x) / 2 - φ x),
    hφ.add (((contDiff_switch a a').mul (contDiff_const.sub (contDiff_switch b' b))).mul
      (((hlo.add hhi).div_const 2).sub hφ)), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [switch_of_le ha hx, zero_mul, add_zero]
  · simp only [switch_of_ge hb hx, sub_self, mul_zero, zero_mul, add_zero]
  · -- a convex combination of `φ` and the mean of `lo` and `hi`
    show lo x < φ x + switch a a' x * (1 - switch b' b x) * ((lo x + hi x) / 2 - φ x) ∧
      φ x + switch a a' x * (1 - switch b' b x) * ((lo x + hi x) / 2 - φ x) < hi x
    set χ : ℝ := switch a a' x * (1 - switch b' b x) with hχ
    have hχ0 : 0 ≤ χ := mul_nonneg (switch_nonneg _ _ _) (sub_nonneg.2 (switch_le_one _ _ _))
    have hχ1 : χ ≤ 1 := by
      have h1 := switch_nonneg b' b x
      have h2 := switch_le_one a a' x
      have h3 := switch_nonneg a a' x
      have h4 := switch_le_one b' b x
      rw [hχ]
      nlinarith
    have hm := hlh x hx
    by_cases hin : x ∈ Icc a a' ∨ x ∈ Icc b' b
    · have hφx : lo x < φ x ∧ φ x < hi x := by
        rcases hin with h | h
        · exact hφa x h
        · exact hφb x h
      constructor
      · have h1 : 0 ≤ χ * ((lo x + hi x) / 2 - lo x) := mul_nonneg hχ0 (by linarith)
        have h2 : 0 ≤ (1 - χ) * (φ x - lo x) := mul_nonneg (by linarith) (by linarith [hφx.1])
        rcases hχ0.eq_or_lt with h0 | h0
        · rw [← h0] at h2 ⊢
          linarith [hφx.1]
        · have h3 : 0 < χ * ((lo x + hi x) / 2 - lo x) := mul_pos h0 (by linarith)
          nlinarith
      · have h2 : 0 ≤ (1 - χ) * (hi x - φ x) := mul_nonneg (by linarith) (by linarith [hφx.2])
        rcases hχ0.eq_or_lt with h0 | h0
        · rw [← h0] at h2 ⊢
          linarith [hφx.2]
        · have h3 : 0 < χ * (hi x - (lo x + hi x) / 2) := mul_pos h0 (by linarith)
          nlinarith
    · -- in the middle the function is the mean
      rw [not_or] at hin
      have hxa : a' ≤ x := by
        by_contra h
        exact hin.1 ⟨hx.1, (not_le.1 h).le⟩
      have hxb : x ≤ b' := by
        by_contra h
        exact hin.2 ⟨(not_le.1 h).le, hx.2⟩
      have hχe : χ = 1 := by
        rw [hχ, switch_of_ge ha hxa, switch_of_le hb hxb]
        ring
      rw [hχe]
      constructor <;> linarith

end MonotoneInterpolation
