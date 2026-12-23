/-
Model Morse functions in the plane.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Model Morse functions in the plane

* `MorseModel.exists_contDiff_deriv_pos_eventuallyEq`: monotone interpolation of two germs.  Two
  smooth germs with positive derivative, at `u₀ < v₀`, with the value of the first at `u₀` below
  the value of the second at `v₀`, are joined by a smooth function with positive derivative on
  the whole line.  The germs are first continued by affine functions and then blended with
  smooth monotone switches (`MonotoneInterpolation.switch`); a blend `(1 - μ) * a + μ * b` of two
  increasing functions with `a ≤ b` where `μ` varies is increasing whatever the derivative of
  the nondecreasing switch `μ` is.
* `MorseModel.exists_contDiff_deriv_pos_eventuallyEq₃`: the same for three germs at
  `u₀ < u₁ < u₂` with increasing values.
* `MorseModel.exists_disc_function`: a smooth function on the plane whose only critical point in
  the closed unit disc is the origin, where it is `F 0 + ‖z‖ ^ 2`, with values in `(0, 1)` on the
  open disc and equal to `1 - s` on the circle of radius `1 - arctan s / π` for small `s ≥ 0`.
  It is a function `h (‖z‖ ^ 2)` of the squared radius, `h` interpolating monotonically between
  `1 / 2 + u` near `0` and `1 - tan (π * (1 - √u))` near `1`.
* `MorseModel.exists_pants_function`: a smooth function on the plane whose only critical point in
  the standard pair of pants `MorseModel.pantsRegion` (the closed unit disc minus the open discs
  of radius `1 / 12` around `±1 / 4`) is the origin, a nondegenerate saddle, with values in
  `(0, 1)` off the three boundary circles, equal to `s` on the circles of radius
  `(1 + arctan s / π) / 12` around `±1 / 4` and to `1 - s` on the circle of radius
  `1 - arctan s / π` around the origin, for small `s ≥ 0`.  It is `κ (H z)`, where `H`
  (`MorseModel.pantsBlend`) is the polynomial `|z² - 1/16|²` made radial near the three circles
  by smooth switches in the squared distances, and `κ` interpolates monotonically between the
  profiles `tan (π * (32 * √u - 1))` and `1 - tan (π * (1 - (16 * v / 25) ^ (1 / 4)))` that the
  collars force.
-/

open scoped ContDiff Topology
open Set MonotoneInterpolation

namespace MorseModel

/-- Blending two increasing functions: if `a` is smooth with positive derivative up to `q`, `b`
is smooth with positive derivative from `p` on inside `T`, and `a ≤ b` between `p` and `q`,
there is a function equal to `a` up to `p` and to `b` from `q` on, smooth with positive
derivative before `p` and on `T`. -/
private theorem exists_blend {a b : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (T : Set ℝ)
    (ha : ∀ u ≤ q, ContDiffAt ℝ ∞ a u ∧ 0 < deriv a u)
    (hb : ∀ u ∈ T, p ≤ u → ContDiffAt ℝ ∞ b u ∧ 0 < deriv b u)
    (hab : ∀ u ∈ Icc p q, a u ≤ b u) :
    ∃ c : ℝ → ℝ, (∀ u, (u < p ∨ u ∈ T) → ContDiffAt ℝ ∞ c u ∧ 0 < deriv c u) ∧
      (∀ u ≤ p, c u = a u) ∧ ∀ u ≥ q, c u = b u := by
  set μ : ℝ → ℝ := switch p q with hμdef
  have h0 : ∀ u ≤ p, μ u = 0 := fun u hu => switch_of_le hpq hu
  have h1 : ∀ u ≥ q, μ u = 1 := fun u hu => switch_of_ge hpq hu
  refine ⟨fun u => (1 - μ u) * a u + μ u * b u, ?_, fun u hu => by simp [h0 u hu],
    fun u hu => by simp [h1 u hu]⟩
  intro u hu
  rcases lt_or_ge u p with hup | hup
  · have he : (fun u => (1 - μ u) * a u + μ u * b u) =ᶠ[𝓝 u] a := by
      filter_upwards [Iio_mem_nhds hup] with w hw
      simp [h0 w (le_of_lt hw)]
    have hA := ha u (by linarith)
    exact ⟨hA.1.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hA.2⟩
  · have huT : u ∈ T := hu.resolve_left (not_lt.2 hup)
    have hB := hb u huT hup
    rcases le_or_gt u q with huq | huq
    · have hA := ha u huq
      have hμu : ContDiffAt ℝ ∞ μ u := (contDiff_switch p q).contDiffAt
      refine ⟨((contDiffAt_const.sub hμu).mul hA.1).add (hμu.mul hB.1), ?_⟩
      have hda : HasDerivAt a (deriv a u) u := (hA.1.differentiableAt (by simp)).hasDerivAt
      have hdb : HasDerivAt b (deriv b u) u := (hB.1.differentiableAt (by simp)).hasDerivAt
      have hdμ : HasDerivAt μ (deriv μ u) u := (hμu.differentiableAt (by simp)).hasDerivAt
      have hd : HasDerivAt (fun u => (1 - μ u) * a u + μ u * b u)
          ((0 - deriv μ u) * a u + (1 - μ u) * deriv a u + (deriv μ u * b u + μ u * deriv b u))
          u := (((hasDerivAt_const u (1 : ℝ)).sub hdμ).mul hda).add (hdμ.mul hdb)
      rw [hd.deriv]
      have h2 : 0 ≤ deriv μ u := deriv_switch_nonneg hpq u
      have h3 := hab u ⟨hup, huq⟩
      have h4 : 0 ≤ μ u ∧ μ u ≤ 1 := ⟨switch_nonneg p q u, switch_le_one p q u⟩
      have h5 := mul_nonneg h2 (sub_nonneg.2 h3)
      rcases le_or_gt (μ u) (1 / 2) with h6 | h6
      · nlinarith [mul_nonneg h4.1 hB.2.le, mul_pos (show (0 : ℝ) < 1 - μ u by linarith) hA.2]
      · nlinarith [mul_nonneg (sub_nonneg.2 h4.2) hA.2.le,
          mul_pos (show (0 : ℝ) < μ u by linarith) hB.2]
    · have he : (fun u => (1 - μ u) * a u + μ u * b u) =ᶠ[𝓝 u] b := by
        filter_upwards [Ioi_mem_nhds huq] with w hw
        simp [h1 w (le_of_lt hw)]
      exact ⟨hB.1.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hB.2⟩

/-- An affine function with positive slope is smooth with positive derivative. -/
private theorem line_good (c m x : ℝ) (hm : 0 < m) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ => c + m * (u - x)) u ∧
      0 < deriv (fun u : ℝ => c + m * (u - x)) u := by
  refine ⟨(contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt,
    ?_⟩
  have h : HasDerivAt (fun u : ℝ => c + m * (u - x)) (m * 1) u :=
    (((hasDerivAt_id u).sub_const x).const_mul m).const_add c
  rw [h.deriv]
  linarith

/-- Monotone interpolation: two smooth germs with positive derivative, at `u₀ < v₀`, the value
of the first at `u₀` below the value of the second at `v₀`, are joined by a smooth function with
positive derivative everywhere. -/
theorem exists_contDiff_deriv_pos_eventuallyEq {κ₁ κ₂ : ℝ → ℝ} {u₀ v₀ : ℝ} (h : u₀ < v₀)
    (h₁ : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ κ₁ u ∧ 0 < deriv κ₁ u)
    (h₂ : ∀ᶠ u in 𝓝 v₀, ContDiffAt ℝ ∞ κ₂ u ∧ 0 < deriv κ₂ u) (hv : κ₁ u₀ < κ₂ v₀) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, 0 < deriv κ u) ∧ κ =ᶠ[𝓝 u₀] κ₁ ∧ κ =ᶠ[𝓝 v₀] κ₂ := by
  obtain ⟨ρ₁, hρ₁, hg₁⟩ := Metric.eventually_nhds_iff.1 h₁
  obtain ⟨ρ₂, hρ₂, hg₂⟩ := Metric.eventually_nhds_iff.1 h₂
  have hc₁ : ContinuousAt κ₁ u₀ := h₁.self_of_nhds.1.continuousAt
  have hc₂ : ContinuousAt κ₂ v₀ := h₂.self_of_nhds.1.continuousAt
  -- the radius of the two neighbourhoods
  have hlt : ∀ᶠ r : ℝ in 𝓝 0, κ₁ (u₀ + 2 * r) < κ₂ (v₀ - 2 * r) := by
    have e1 : ContinuousAt (fun r : ℝ => κ₁ (u₀ + 2 * r)) 0 := by
      have e : ContinuousAt (fun r : ℝ => u₀ + 2 * r) 0 := by fun_prop
      exact ContinuousAt.comp (f := fun r : ℝ => u₀ + 2 * r) (by simpa using hc₁) e
    have e2 : ContinuousAt (fun r : ℝ => κ₂ (v₀ - 2 * r)) 0 := by
      have e : ContinuousAt (fun r : ℝ => v₀ - 2 * r) 0 := by fun_prop
      exact ContinuousAt.comp (f := fun r : ℝ => v₀ - 2 * r) (by simpa using hc₂) e
    exact e1.eventually_lt e2 (by simpa using hv)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 3 * r < ρ₁ ∧ 3 * r < ρ₂ ∧ 4 * r < v₀ - u₀ ∧
      κ₁ (u₀ + 2 * r) < κ₂ (v₀ - 2 * r) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ρ₁ / 3 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ρ₂ / 3 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (v₀ - u₀) / 4 by linarith)),
      nhdsWithin_le_nhds hlt] with r h1 h2 h3 h4 h5
    exact ⟨h1, by linarith [mem_Iio.1 h2], by linarith [mem_Iio.1 h3],
      by linarith [mem_Iio.1 h4], h5⟩
  obtain ⟨r, hr0, hr1, hr2, hr3, hr4⟩ := hr.exists
  have G₁ : ∀ u, u₀ - 3 * r < u → u < u₀ + 3 * r → ContDiffAt ℝ ∞ κ₁ u ∧ 0 < deriv κ₁ u :=
    fun u h1 h2 => hg₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have G₂ : ∀ u, v₀ - 3 * r < u → u < v₀ + 3 * r → ContDiffAt ℝ ∞ κ₂ u ∧ 0 < deriv κ₂ u :=
    fun u h1 h2 => hg₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have M₁ : StrictMonoOn κ₁ (Icc (u₀ - 2 * r) (u₀ + 2 * r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu =>
        (G₁ u (by linarith [hu.1]) (by linarith [hu.2])).1.continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (G₁ u (by linarith [hu.1]) (by linarith [hu.2])).2)
  have M₂ : StrictMonoOn κ₂ (Icc (v₀ - 2 * r) (v₀ + 2 * r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu =>
        (G₂ u (by linarith [hu.1]) (by linarith [hu.2])).1.continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        exact (G₂ u (by linarith [hu.1]) (by linarith [hu.2])).2)
  -- the slope of the line in the middle
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧
      κ₁ (u₀ + 2 * r) + m * ((v₀ - r) - (u₀ + r)) = κ₂ (v₀ - 2 * r) := by
    have hd : (0 : ℝ) < (v₀ - r) - (u₀ + r) := by linarith
    refine ⟨(κ₂ (v₀ - 2 * r) - κ₁ (u₀ + 2 * r)) / ((v₀ - r) - (u₀ + r)),
      div_pos (sub_pos.2 hr4) hd, ?_⟩
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  -- a line below the first germ, then the first germ
  obtain ⟨c₁, g1, -, f1⟩ := exists_blend (a := fun u : ℝ => κ₁ (u₀ - 2 * r) + 1 * (u - (u₀ - r)))
    (b := κ₁) (p := u₀ - 2 * r) (q := u₀ - r) (by linarith) (Iio (u₀ + 3 * r))
    (fun u _ => line_good _ _ _ one_pos u) (fun u hu hpu => G₁ u (by linarith) hu)
    (fun u hu => by
      have h1 := M₁.monotoneOn (a := u₀ - 2 * r) (b := u) ⟨le_rfl, by linarith⟩
        ⟨hu.1, by linarith [hu.2]⟩ hu.1
      linarith [hu.2])
  -- then the line in the middle
  obtain ⟨c₂, g2, e2, f2⟩ := exists_blend (a := c₁)
    (b := fun u : ℝ => κ₁ (u₀ + 2 * r) + m * (u - (u₀ + r))) (p := u₀ + r) (q := u₀ + 2 * r)
    (by linarith) univ (fun u hu => g1 u (Or.inr (mem_Iio.2 (by linarith))))
    (fun u _ _ => line_good _ _ _ hm0 u)
    (fun u hu => by
      have h1 := M₁.monotoneOn (a := u) (b := u₀ + 2 * r) ⟨by linarith [hu.1], hu.2⟩
        ⟨by linarith, le_rfl⟩ hu.2
      have h2 : 0 ≤ m * (u - (u₀ + r)) := mul_nonneg hm0.le (by linarith [hu.1])
      rw [f1 u (by linarith [hu.1])]
      linarith)
  -- then the second germ
  obtain ⟨c₃, g3, e3, f3⟩ := exists_blend (a := c₂) (b := κ₂) (p := v₀ - 2 * r) (q := v₀ - r)
    (by linarith) (Iio (v₀ + 3 * r)) (fun u _ => g2 u (Or.inr (mem_univ u)))
    (fun u hu hpu => G₂ u (by linarith) hu)
    (fun u hu => by
      have h1 := M₂.monotoneOn (a := v₀ - 2 * r) (b := u) ⟨le_rfl, by linarith⟩
        ⟨hu.1, by linarith [hu.2]⟩ hu.1
      have h2 : m * (u - (u₀ + r)) ≤ m * ((v₀ - r) - (u₀ + r)) :=
        mul_le_mul_of_nonneg_left (by linarith [hu.2]) hm0.le
      rw [f2 u (by linarith [hu.1])]
      linarith)
  -- then a line above the second germ
  obtain ⟨c₄, g4, e4, -⟩ := exists_blend (a := c₃)
    (b := fun u : ℝ => κ₂ (v₀ + 2 * r) + 1 * (u - (v₀ + r))) (p := v₀ + r) (q := v₀ + 2 * r)
    (by linarith) univ (fun u hu => g3 u (Or.inr (mem_Iio.2 (by linarith))))
    (fun u _ _ => line_good _ _ _ one_pos u)
    (fun u hu => by
      have h1 := M₂.monotoneOn (a := u) (b := v₀ + 2 * r) ⟨by linarith [hu.1], hu.2⟩
        ⟨by linarith, le_rfl⟩ hu.2
      rw [f3 u (by linarith [hu.1])]
      linarith [hu.1])
  refine ⟨c₄, contDiff_iff_contDiffAt.2 fun u => (g4 u (Or.inr (mem_univ u))).1,
    fun u => (g4 u (Or.inr (mem_univ u))).2, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (show u₀ - r < u₀ by linarith) (show u₀ < u₀ + r by linarith)]
      with u hu
    rw [e4 u (by linarith [hu.2]), e3 u (by linarith [hu.2]), e2 u hu.2.le, f1 u hu.1.le]
  · filter_upwards [Ioo_mem_nhds (show v₀ - r < v₀ by linarith) (show v₀ < v₀ + r by linarith)]
      with u hu
    rw [e4 u hu.2.le, f3 u hu.1.le]

/-- Monotone interpolation of three germs: three smooth germs with positive derivative, at
`u₀ < u₁ < u₂`, with increasing values at these points, are joined by a smooth function with
positive derivative on the whole line. -/
theorem exists_contDiff_deriv_pos_eventuallyEq₃ {κ₀ κ₁ κ₂ : ℝ → ℝ} {u₀ u₁ u₂ : ℝ}
    (h₀₁ : u₀ < u₁) (h₁₂ : u₁ < u₂)
    (h₀ : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ κ₀ u ∧ 0 < deriv κ₀ u)
    (h₁ : ∀ᶠ u in 𝓝 u₁, ContDiffAt ℝ ∞ κ₁ u ∧ 0 < deriv κ₁ u)
    (h₂ : ∀ᶠ u in 𝓝 u₂, ContDiffAt ℝ ∞ κ₂ u ∧ 0 < deriv κ₂ u)
    (hv₀₁ : κ₀ u₀ < κ₁ u₁) (hv₁₂ : κ₁ u₁ < κ₂ u₂) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, 0 < deriv κ u) ∧ κ =ᶠ[𝓝 u₀] κ₀ ∧ κ =ᶠ[𝓝 u₁] κ₁ ∧
      κ =ᶠ[𝓝 u₂] κ₂ := by
  obtain ⟨l, hl, hl', hl0, hl1⟩ := exists_contDiff_deriv_pos_eventuallyEq h₀₁ h₀ h₁ hv₀₁
  obtain ⟨r, hr, hr', hr1, hr2⟩ := exists_contDiff_deriv_pos_eventuallyEq h₁₂ h₁ h₂ hv₁₂
  obtain ⟨δ, hδ, hlr⟩ := Metric.eventually_nhds_iff.1 (hl1.trans hr1.symm)
  set κ : ℝ → ℝ := fun u => if u < u₁ then l u else r u with hκ
  have hleft : ∀ u, u < u₁ → κ =ᶠ[𝓝 u] l := fun u hu => by
    filter_upwards [Iio_mem_nhds hu] with w hw
    exact if_pos hw
  have hright : ∀ u, u₁ - δ < u → κ =ᶠ[𝓝 u] r := fun u hu => by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    rcases lt_or_ge w u₁ with h | h
    · rw [hκ]
      simp only [if_pos h]
      exact hlr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [mem_Ioi.1 hw])
    · exact if_neg (not_lt.2 h)
  have hcases : ∀ u, u < u₁ ∨ u₁ - δ < u := fun u => by
    rcases lt_or_ge u u₁ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨κ, contDiff_iff_contDiffAt.2 fun u => ?_, fun u => ?_, (hleft u₀ h₀₁).trans hl0,
    (hright u₁ (by linarith)).trans hr1, (hright u₂ (by linarith)).trans hr2⟩
  · rcases hcases u with h | h
    · exact hl.contDiffAt.congr_of_eventuallyEq (hleft u h)
    · exact hr.contDiffAt.congr_of_eventuallyEq (hright u h)
  · rcases hcases u with h | h
    · rw [(hleft u h).deriv_eq]
      exact hl' u
    · rw [(hright u h).deriv_eq]
      exact hr' u

/-- A Morse function on the closed unit disc with one minimum, adapted to the radial collar. -/
theorem exists_disc_function :
    ∃ F : ℂ → ℝ, ContDiff ℝ ∞ F ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε → ∀ w : ℂ, ‖w‖ = 1 →
        F (((1 - Real.arctan s / Real.pi : ℝ) : ℂ) * w) = 1 - s) ∧
      (∀ z : ℂ, ‖z‖ < 1 → F z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → (fderiv ℝ F z = 0 ↔ z = 0)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ → F z = F 0 + ‖z‖ ^ 2) := by
  -- the profile of the function of the squared radius near `0` and near `1`
  set κ₁ : ℝ → ℝ := fun u => 1 / 2 + u with hκ₁
  set κ₂ : ℝ → ℝ := fun u => 1 - Real.tan (Real.pi * (1 - Real.sqrt u)) with hκ₂
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ κ₁ u ∧ 0 < deriv κ₁ u := by
    refine Filter.Eventually.of_forall fun u => ⟨contDiffAt_const.add contDiffAt_id, ?_⟩
    have hd : HasDerivAt κ₁ 1 u := (hasDerivAt_id u).const_add _
    rw [hd.deriv]
    exact one_pos
  have h₂ : ∀ᶠ u in 𝓝 (1 : ℝ), ContDiffAt ℝ ∞ κ₂ u ∧ 0 < deriv κ₂ u := by
    have hcos : ∀ᶠ u in 𝓝 (1 : ℝ), Real.cos (Real.pi * (1 - Real.sqrt u)) ≠ 0 := by
      have hc : ContinuousAt (fun u : ℝ => Real.cos (Real.pi * (1 - Real.sqrt u))) 1 := by
        fun_prop
      exact hc.eventually_ne (by simp)
    filter_upwards [hcos, Ioi_mem_nhds (zero_lt_one' ℝ)] with u hu hu0
    have hu0' : (0 : ℝ) < u := hu0
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0'.ne'
    have hin : HasDerivAt (fun u : ℝ => Real.pi * (1 - Real.sqrt u))
        (Real.pi * (0 - 1 / (2 * Real.sqrt u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul Real.pi
    have htan : HasDerivAt (Real.tan ∘ fun u : ℝ => Real.pi * (1 - Real.sqrt u))
        (1 / Real.cos (Real.pi * (1 - Real.sqrt u)) ^ 2 *
          (Real.pi * (0 - 1 / (2 * Real.sqrt u)))) u :=
      HasDerivAt.comp u (Real.hasDerivAt_tan hu) hin
    have hd : HasDerivAt κ₂ (0 - 1 / Real.cos (Real.pi * (1 - Real.sqrt u)) ^ 2 *
        (Real.pi * (0 - 1 / (2 * Real.sqrt u)))) u := (hasDerivAt_const u (1 : ℝ)).sub htan
    refine ⟨?_, ?_⟩
    · have c1 : ContDiffAt ℝ ∞ Real.sqrt u := Real.contDiffAt_sqrt hu0'.ne'
      have c2 : ContDiffAt ℝ ∞ (fun u : ℝ => Real.pi * (1 - Real.sqrt u)) u :=
        contDiffAt_const.mul (contDiffAt_const.sub c1)
      have c3 : ContDiffAt ℝ ∞ Real.tan (Real.pi * (1 - Real.sqrt u)) :=
        Real.contDiffAt_tan.2 hu
      exact contDiffAt_const.sub (ContDiffAt.comp (g := Real.tan) u c3 c2)
    · rw [hd.deriv]
      have e1 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0'
      have e2 : 0 < Real.cos (Real.pi * (1 - Real.sqrt u)) ^ 2 := by positivity
      have e3 : 0 - 1 / Real.cos (Real.pi * (1 - Real.sqrt u)) ^ 2 *
          (Real.pi * (0 - 1 / (2 * Real.sqrt u))) =
          Real.pi / (Real.cos (Real.pi * (1 - Real.sqrt u)) ^ 2 * (2 * Real.sqrt u)) := by
        field_simp
        ring
      rw [e3]
      have := Real.pi_pos
      positivity
  have hv : κ₁ 0 < κ₂ 1 := by
    simp only [hκ₁, hκ₂, Real.sqrt_one, sub_self, mul_zero, Real.tan_zero]
    norm_num
  obtain ⟨h, hsm, hpos, he₁, he₂⟩ := exists_contDiff_deriv_pos_eventuallyEq zero_lt_one h₁ h₂ hv
  have hmono : StrictMono h := strictMono_of_deriv_pos hpos
  have h0 : h 0 = 1 / 2 := by
    have := he₁.eq_of_nhds
    simpa [hκ₁] using this
  have h1 : h 1 = 1 := by
    have := he₂.eq_of_nhds
    simpa [hκ₂] using this
  refine ⟨fun z => h (‖z‖ ^ 2), hsm.comp (contDiff_norm_sq ℝ), ?_, ?_, ?_, ?_⟩
  · -- the collar at the boundary circle
    have hg : ContinuousAt (fun s : ℝ => (1 - Real.arctan s / Real.pi) ^ 2) 0 := by fun_prop
    have hg' : Filter.Tendsto (fun s : ℝ => (1 - Real.arctan s / Real.pi) ^ 2) (𝓝 0) (𝓝 1) := by
      have := hg.tendsto
      simpa using this
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (hg'.eventually he₂)
    refine ⟨ε, hε, fun s hs0 hsε w hw => ?_⟩
    have hpi := Real.pi_pos
    have ha : 0 < 1 - Real.arctan s / Real.pi := by
      have h3 := Real.arctan_lt_pi_div_two s
      have h4 : Real.arctan s / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hpi]
        linarith
      linarith
    have hn : ‖((1 - Real.arctan s / Real.pi : ℝ) : ℂ) * w‖ = 1 - Real.arctan s / Real.pi := by
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have h5 := hε' (show dist s 0 < ε by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs0])
    show h (‖((1 - Real.arctan s / Real.pi : ℝ) : ℂ) * w‖ ^ 2) = 1 - s
    rw [hn, h5]
    simp only [hκ₂]
    rw [Real.sqrt_sq ha.le]
    have h6 : Real.pi * (1 - (1 - Real.arctan s / Real.pi)) = Real.arctan s := by
      field_simp
      ring
    rw [h6, Real.tan_arctan]
  · intro z hz
    have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    have h2 := hmono.monotone (sq_nonneg ‖z‖)
    have h3 := hmono hz2
    exact ⟨by show 0 < h (‖z‖ ^ 2); linarith, by show h (‖z‖ ^ 2) < 1; linarith⟩
  · intro z _
    have hd : HasFDerivAt (fun z : ℂ => h (‖z‖ ^ 2))
        (deriv h (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
      have hh : HasDerivAt h (deriv h (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
        (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
      exact hh.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rw [hd.fderiv]
    constructor
    · intro hz
      have h2 : (deriv h (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z = 0 := by
        rw [hz]
        rfl
      have h3 := hpos (‖z‖ ^ 2)
      have h4 : (deriv h (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z = deriv h (‖z‖ ^ 2) * (2 * ‖z‖ ^ 2) := by
        simp [innerSL_apply_apply]
      rw [h4] at h2
      have h5 : ‖z‖ ^ 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h6 | h6
        · exact absurd h6 h3.ne'
        · linarith
      simpa using h5
    · rintro rfl
      simp
  · obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 he₁
    refine ⟨min 1 η, lt_min one_pos hη, fun z hz => ?_⟩
    have hz1 : ‖z‖ < 1 := hz.trans_le (min_le_left _ _)
    have hz2 : ‖z‖ < η := hz.trans_le (min_le_right _ _)
    have hz3 : ‖z‖ ^ 2 < η := by nlinarith [norm_nonneg z]
    have h2 := hη' (show dist (‖z‖ ^ 2) 0 < η by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)])
    show h (‖z‖ ^ 2) = h (‖(0 : ℂ)‖ ^ 2) + ‖z‖ ^ 2
    rw [h2, norm_zero, zero_pow two_ne_zero, h0]

/-! ## The pair of pants -/

/-- The standard pair of pants region of the plane. -/
def pantsRegion : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}

/-! ### The blended function -/

/-- The cutoff near the two inner circles, in the squared distance to the centre: `0` up to
distance `0.09` and `1` from distance `0.12` on. -/
noncomputable def holeSwitch : ℝ → ℝ :=
  switch (81 / 10000) (9 / 625)

/-- The cutoff near the outer circle, in the squared distance to the origin: `0` up to distance
`0.6` and `1` from distance `0.9` on. -/
noncomputable def rimSwitch : ℝ → ℝ :=
  switch (9 / 25) (81 / 100)

/-- The polynomial `|z² - 1/16|²`, with zeros at the centres `±1/4` of the two inner circles and
a saddle at the origin. -/
noncomputable def pantsPoly (z : ℂ) : ℝ :=
  ‖z ^ 2 - 1 / 16‖ ^ 2

/-- The polynomial `|z² - 1/16|²` made radial near the three boundary circles of the standard
pair of pants: near the inner circles it is blended with `9/64` times the squared distance to
the centre, near the outer circle with `25/16` times the fourth power of the distance to the
origin. -/
noncomputable def pantsBlend (z : ℂ) : ℝ :=
  pantsPoly z + (1 - holeSwitch (‖z - 1 / 4‖ ^ 2)) * (9 / 64 * ‖z - 1 / 4‖ ^ 2 - pantsPoly z)
    + (1 - holeSwitch (‖z + 1 / 4‖ ^ 2)) * (9 / 64 * ‖z + 1 / 4‖ ^ 2 - pantsPoly z)
    + rimSwitch (‖z‖ ^ 2) * (25 / 16 * (‖z‖ ^ 2) ^ 2 - pantsPoly z)

/-- The polynomial `|z² - 1/16|²` is smooth. -/
theorem contDiff_pantsPoly : ContDiff ℝ ∞ pantsPoly :=
  (contDiff_norm_sq ℝ).comp ((contDiff_id.pow 2).sub contDiff_const)

/-- The blend is smooth on the whole plane. -/
theorem contDiff_pantsBlend : ContDiff ℝ ∞ pantsBlend := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => ‖z - 1 / 4‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z : ℂ => ‖z + 1 / 4‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
  have h3 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  unfold pantsBlend
  exact ((contDiff_pantsPoly.add ((contDiff_const.sub ((contDiff_switch _ _).comp h1)).mul
    ((contDiff_const.mul h1).sub contDiff_pantsPoly))).add
    ((contDiff_const.sub ((contDiff_switch _ _).comp h2)).mul
      ((contDiff_const.mul h2).sub contDiff_pantsPoly))).add
    (((contDiff_switch _ _).comp h3).mul ((contDiff_const.mul (h3.pow 2)).sub contDiff_pantsPoly))

/-- The squared norm of a complex number in coordinates. -/
private theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The squared distance to `1/4` in coordinates. -/
private theorem sq_norm_sub_eq (z : ℂ) : ‖z - 1 / 4‖ ^ 2 = (z.re - 1 / 4) ^ 2 + z.im ^ 2 := by
  rw [sq_norm_eq]
  simp

/-- The squared distance to `-1/4` in coordinates. -/
private theorem sq_norm_add_eq (z : ℂ) : ‖z + 1 / 4‖ ^ 2 = (z.re + 1 / 4) ^ 2 + z.im ^ 2 := by
  rw [sq_norm_eq]
  simp

/-- The polynomial `|z² - 1/16|²` in coordinates. -/
theorem pantsPoly_eq (z : ℂ) :
    pantsPoly z = (z.re ^ 2 - z.im ^ 2 - 1 / 16) ^ 2 + (2 * z.re * z.im) ^ 2 := by
  rw [pantsPoly, sq_norm_eq]
  simp [sq]
  ring

/-- The polynomial `|z² - 1/16|²` is the product of the squared distances to `1/4` and to
`-1/4`. -/
theorem pantsPoly_eq_mul (z : ℂ) : pantsPoly z = ‖z - 1 / 4‖ ^ 2 * ‖z + 1 / 4‖ ^ 2 := by
  rw [pantsPoly_eq, sq_norm_sub_eq, sq_norm_add_eq]
  ring

/-- The polynomial `|z² - 1/16|²` is even. -/
theorem pantsPoly_neg (z : ℂ) : pantsPoly (-z) = pantsPoly z := by
  rw [pantsPoly, pantsPoly, neg_sq]

/-- The blend is even. -/
theorem pantsBlend_neg (z : ℂ) : pantsBlend (-z) = pantsBlend z := by
  have h1 : ‖-z - 1 / 4‖ = ‖z + 1 / 4‖ := by rw [← norm_neg]; ring_nf
  have h2 : ‖-z + 1 / 4‖ = ‖z - 1 / 4‖ := by rw [← norm_neg]; ring_nf
  rw [pantsBlend, pantsBlend, pantsPoly_neg, h1, h2, norm_neg]
  ring

/-! ### The blended function in the four zones -/

/-- Near the right inner circle the blend involves only the radial minorant and the
polynomial. -/
theorem pantsBlend_of_near_right {z : ℂ} (h : ‖z - 1 / 4‖ ^ 2 < 1 / 64) :
    pantsBlend z = (1 - holeSwitch (‖z - 1 / 4‖ ^ 2)) * (9 / 64 * ‖z - 1 / 4‖ ^ 2)
      + holeSwitch (‖z - 1 / 4‖ ^ 2) * pantsPoly z := by
  have h' := h
  rw [sq_norm_sub_eq] at h'
  have hx1 : 1 / 8 < z.re := by nlinarith [sq_nonneg z.im]
  have hx2 : z.re < 3 / 8 := by nlinarith [sq_nonneg z.im]
  have h1 : holeSwitch (‖z + 1 / 4‖ ^ 2) = 1 := by
    apply switch_of_ge (by norm_num)
    rw [sq_norm_add_eq]
    nlinarith [sq_nonneg z.im]
  have h2 : rimSwitch (‖z‖ ^ 2) = 0 := by
    apply switch_of_le (by norm_num)
    rw [sq_norm_eq]
    nlinarith
  rw [pantsBlend, h1, h2]
  ring

/-- Away from the three boundary circles the blend is the polynomial. -/
theorem pantsBlend_of_middle {z : ℂ} (h1 : 9 / 625 ≤ ‖z - 1 / 4‖ ^ 2)
    (h2 : 9 / 625 ≤ ‖z + 1 / 4‖ ^ 2) (h3 : ‖z‖ ^ 2 ≤ 9 / 25) : pantsBlend z = pantsPoly z := by
  rw [pantsBlend, holeSwitch, switch_of_ge (by norm_num) h1, switch_of_ge (by norm_num) h2,
    rimSwitch, switch_of_le (by norm_num) h3]
  ring

/-- Outside the circle of radius `1/2` the blend involves only the polynomial and the radial
majorant. -/
theorem pantsBlend_of_outer {z : ℂ} (h : 1 / 4 < ‖z‖ ^ 2) :
    pantsBlend z = (1 - rimSwitch (‖z‖ ^ 2)) * pantsPoly z
      + rimSwitch (‖z‖ ^ 2) * (25 / 16 * (‖z‖ ^ 2) ^ 2) := by
  have h' := h
  rw [sq_norm_eq] at h'
  have h1 : holeSwitch (‖z - 1 / 4‖ ^ 2) = 1 := by
    apply switch_of_ge (by norm_num)
    rw [sq_norm_sub_eq]
    rcases le_or_gt z.re (1 / 2) with hx | hx
    · nlinarith
    · nlinarith [sq_nonneg z.im]
  have h2 : holeSwitch (‖z + 1 / 4‖ ^ 2) = 1 := by
    apply switch_of_ge (by norm_num)
    rw [sq_norm_add_eq]
    rcases le_or_gt (-(1 / 2)) z.re with hx | hx
    · nlinarith
    · nlinarith [sq_nonneg z.im]
  rw [pantsBlend, h1, h2]
  ring

/-- A function on the plane that agrees along a curve with a function of one variable whose
derivative does not vanish has a nonzero derivative at the point of the curve. -/
private theorem fderiv_ne_zero_of_hasDerivAt {H : ℂ → ℝ} (hH : Differentiable ℝ H)
    {γ : ℝ → ℂ} {γ' : ℂ} {t₀ : ℝ} (hγ : HasDerivAt γ γ' t₀) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' t₀)
    (hg' : g' ≠ 0) (heq : ∀ᶠ t in 𝓝 t₀, H (γ t) = g t) : fderiv ℝ H (γ t₀) ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (H ∘ γ) (fderiv ℝ H (γ t₀) γ') t₀ :=
    (hH (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ hγ
  have h2 : HasDerivAt (H ∘ γ) g' t₀ := hg.congr_of_eventuallyEq heq
  have h3 := h1.unique h2
  rw [h0] at h3
  exact hg' h3.symm

/-! ### The radial derivative near the inner circles -/

/-- The blend along a ray from the centre of the right inner circle. -/
theorem pantsBlend_ray_right {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : t ^ 2 < 1 / 64) :
    pantsBlend (1 / 4 + (t : ℂ) * w)
      = (1 - holeSwitch (t ^ 2)) * (9 / 64 * t ^ 2)
        + holeSwitch (t ^ 2) * (t ^ 2 * (t ^ 2 + w.re * t + 1 / 4)) := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← sq_norm_eq, hw, one_pow]
  have h1 : ‖(1 / 4 + (t : ℂ) * w) - 1 / 4‖ ^ 2 = t ^ 2 := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(1 / 4 + (t : ℂ) * w) + 1 / 4‖ ^ 2 = t ^ 2 + w.re * t + 1 / 4 := by
    rw [sq_norm_add_eq]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_add]
    linear_combination t ^ 2 * hw2
  rw [pantsBlend_of_near_right (by rw [h1]; exact ht), pantsPoly_eq_mul, h1, h2]

/-- The blend has no critical point on the rays from the centre of the right inner circle, at
the distances between `1/12` and `1/8`. -/
theorem fderiv_pantsBlend_ray_right_ne_zero {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht1 : 1 / 12 ≤ t)
    (ht2 : t < 1 / 8) : fderiv ℝ pantsBlend (1 / 4 + (t : ℂ) * w) ≠ 0 := by
  obtain ⟨hW1, hW2⟩ := abs_le.mp ((Complex.abs_re_le_norm w).trans hw.le)
  have hm0 : 0 ≤ holeSwitch (t ^ 2) := switch_nonneg _ _ _
  have hm1 : holeSwitch (t ^ 2) ≤ 1 := switch_le_one _ _ _
  have hD0 : 0 ≤ deriv holeSwitch (t ^ 2) := deriv_switch_nonneg (by norm_num) _
  have hγ : HasDerivAt (fun s : ℝ => (1 / 4 : ℂ) + (s : ℂ) * w) w t := by
    have := ((hasDerivAt_id t).ofReal_comp).mul_const w
    simpa using this.const_add (1 / 4 : ℂ)
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hsw : HasDerivAt (fun s : ℝ => holeSwitch (s ^ 2)) (deriv holeSwitch (t ^ 2) * (2 * t)) t :=
    (hasDerivAt_of_contDiff (contDiff_switch _ _) (t ^ 2)).comp t hsq
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 + w.re * s + 1 / 4) (2 * t + w.re) t := by
    simpa using (hsq.add ((hasDerivAt_id t).const_mul w.re)).add_const (1 / 4 : ℝ)
  have hg : HasDerivAt (fun s : ℝ => (1 - holeSwitch (s ^ 2)) * (9 / 64 * s ^ 2)
        + holeSwitch (s ^ 2) * (s ^ 2 * (s ^ 2 + w.re * s + 1 / 4)))
      (t / 8 + (1 - holeSwitch (t ^ 2)) * (5 / 32 * t)
        + holeSwitch (t ^ 2) * (t * (4 * t ^ 2 + 3 * w.re * t + 1 / 2 - 1 / 8))
        + deriv holeSwitch (t ^ 2) * (2 * t ^ 3 * (t ^ 2 + w.re * t + 7 / 64))) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hsw).mul (hsq.const_mul (9 / 64 : ℝ))
    have h3 := hsw.mul (hsq.mul h2)
    refine (h1.add h3).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have ht0 : 0 ≤ t := by linarith
  have hB : 0 ≤ 4 * t ^ 2 + 3 * w.re * t + 1 / 2 - 1 / 8 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w.re + 1) ht0]
  have hC : 0 ≤ t ^ 2 + w.re * t + 7 / 64 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w.re + 1) ht0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 8 - t) (by linarith : (0 : ℝ) ≤ 7 / 8 - t)]
  refine fderiv_ne_zero_of_hasDerivAt (γ := fun s : ℝ => (1 / 4 : ℂ) + (s : ℂ) * w) (t₀ := t)
    (contDiff_pantsBlend.differentiable (by simp)) hγ hg (ne_of_gt ?_) ?_
  · have e1 : 0 ≤ (1 - holeSwitch (t ^ 2)) * (5 / 32 * t) :=
      mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ holeSwitch (t ^ 2) * (t * (4 * t ^ 2 + 3 * w.re * t + 1 / 2 - 1 / 8)) :=
      mul_nonneg hm0 (mul_nonneg ht0 hB)
    have e3 : 0 ≤ deriv holeSwitch (t ^ 2) * (2 * t ^ 3 * (t ^ 2 + w.re * t + 7 / 64)) :=
      mul_nonneg hD0 (mul_nonneg (by positivity) hC)
    linarith
  · have hc : ContinuousAt (fun s : ℝ => s ^ 2) t := (continuous_pow 2).continuousAt
    have hev : ∀ᶠ s in 𝓝 t, s ^ 2 < 1 / 64 :=
      hc.eventually (gt_mem_nhds (by nlinarith))
    filter_upwards [hev] with s hs
    exact pantsBlend_ray_right hw hs

/-! ### The radial derivative near the outer circle -/

/-- The blend along a ray from the origin, outside the circle of radius `1/2`. -/
theorem pantsBlend_ray_outer {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : 1 / 4 < t ^ 2) :
    pantsBlend ((t : ℂ) * w)
      = (1 - rimSwitch (t ^ 2)) * (t ^ 4 - (w.re ^ 2 - w.im ^ 2) / 8 * t ^ 2 + 1 / 256)
        + rimSwitch (t ^ 2) * (25 / 16 * t ^ 4) := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← sq_norm_eq, hw, one_pow]
  have h1 : ‖(t : ℂ) * w‖ ^ 2 = t ^ 2 := by
    rw [norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 : pantsPoly ((t : ℂ) * w) = t ^ 4 - (w.re ^ 2 - w.im ^ 2) / 8 * t ^ 2 + 1 / 256 := by
    rw [pantsPoly_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero]
    linear_combination (t ^ 4 * (w.re ^ 2 + w.im ^ 2 + 1)) * hw2
  rw [pantsBlend_of_outer (by rw [h1]; exact ht), h1, h2]
  ring

/-- The blend has no critical point outside the circle of radius `1/2`. -/
theorem fderiv_pantsBlend_ray_outer_ne_zero {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : 1 / 2 < t) :
    fderiv ℝ pantsBlend ((t : ℂ) * w) ≠ 0 := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← sq_norm_eq, hw, one_pow]
  have hV1 : -1 ≤ w.re ^ 2 - w.im ^ 2 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hV2 : w.re ^ 2 - w.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have hn0 : 0 ≤ rimSwitch (t ^ 2) := switch_nonneg _ _ _
  have hn1 : rimSwitch (t ^ 2) ≤ 1 := switch_le_one _ _ _
  have hD0 : 0 ≤ deriv rimSwitch (t ^ 2) := deriv_switch_nonneg (by norm_num) _
  have ht0 : 0 < t := by linarith
  have ht2 : 1 / 4 < t ^ 2 := by nlinarith
  have hγ : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const w
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hfour : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have hsw : HasDerivAt (fun s : ℝ => rimSwitch (s ^ 2)) (deriv rimSwitch (t ^ 2) * (2 * t)) t :=
    (hasDerivAt_of_contDiff (contDiff_switch _ _) (t ^ 2)).comp t hsq
  have h2 : HasDerivAt (fun s : ℝ => s ^ 4 - (w.re ^ 2 - w.im ^ 2) / 8 * s ^ 2 + 1 / 256)
      (4 * t ^ 3 - (w.re ^ 2 - w.im ^ 2) / 8 * (2 * t)) t :=
    (hfour.sub (hsq.const_mul ((w.re ^ 2 - w.im ^ 2) / 8))).add_const (1 / 256 : ℝ)
  have hg : HasDerivAt (fun s : ℝ => (1 - rimSwitch (s ^ 2))
        * (s ^ 4 - (w.re ^ 2 - w.im ^ 2) / 8 * s ^ 2 + 1 / 256)
        + rimSwitch (s ^ 2) * (25 / 16 * s ^ 4))
      (3 / 4 * t + (1 - rimSwitch (t ^ 2)) * (t * (4 * t ^ 2 - (w.re ^ 2 - w.im ^ 2) / 4 - 3 / 4))
        + rimSwitch (t ^ 2) * (t * (25 / 4 * t ^ 2 - 3 / 4))
        + deriv rimSwitch (t ^ 2) * (2 * t * (9 / 16 * t ^ 4 + (w.re ^ 2 - w.im ^ 2) / 8 * t ^ 2
          - 1 / 256))) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hsw).mul h2
    have h3 := hsw.mul (hfour.const_mul (25 / 16 : ℝ))
    refine (h1.add h3).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  refine fderiv_ne_zero_of_hasDerivAt (γ := fun s : ℝ => (s : ℂ) * w) (t₀ := t)
    (contDiff_pantsBlend.differentiable (by simp)) hγ hg (ne_of_gt ?_) ?_
  · have e1 : 0 ≤ (1 - rimSwitch (t ^ 2))
        * (t * (4 * t ^ 2 - (w.re ^ 2 - w.im ^ 2) / 4 - 3 / 4)) :=
      mul_nonneg (by linarith) (mul_nonneg ht0.le (by linarith))
    have e2 : 0 ≤ rimSwitch (t ^ 2) * (t * (25 / 4 * t ^ 2 - 3 / 4)) :=
      mul_nonneg hn0 (mul_nonneg ht0.le (by linarith))
    have e3 : 0 ≤ deriv rimSwitch (t ^ 2) * (2 * t * (9 / 16 * t ^ 4
        + (w.re ^ 2 - w.im ^ 2) / 8 * t ^ 2 - 1 / 256)) := by
      refine mul_nonneg hD0 (mul_nonneg (by linarith) ?_)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t ^ 2 - 1 / 4)
        (by positivity : (0 : ℝ) ≤ t ^ 2 + 1 / 36),
        mul_nonneg (by linarith : (0 : ℝ) ≤ w.re ^ 2 - w.im ^ 2 + 1) (sq_nonneg t)]
    linarith
  · have hc : ContinuousAt (fun s : ℝ => s ^ 2) t := (continuous_pow 2).continuousAt
    have hev : ∀ᶠ s in 𝓝 t, 1 / 4 < s ^ 2 := hc.eventually (lt_mem_nhds ht2)
    filter_upwards [hev] with s hs
    exact pantsBlend_ray_outer hw hs

/-! ### The critical points -/

/-- The derivatives of an even differentiable function on the plane at opposite points are
opposite. -/
private theorem fderiv_neg_of_even {H : ℂ → ℝ} (hH : Differentiable ℝ H) (h : ∀ z, H (-z) = H z)
    (z : ℂ) : fderiv ℝ H (-z) = -fderiv ℝ H z := by
  have h1 : HasFDerivAt (fun x : ℂ => H (-x))
      ((fderiv ℝ H (-z)).comp (-ContinuousLinearMap.id ℝ ℂ)) z :=
    (hH (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  rw [funext h] at h1
  rw [h1.fderiv]
  ext v
  simp

/-- An even differentiable function on the plane has derivative zero at the origin. -/
private theorem fderiv_eq_zero_of_even {H : ℂ → ℝ} (hH : Differentiable ℝ H)
    (h : ∀ z, H (-z) = H z) : fderiv ℝ H 0 = 0 := by
  have h1 := fderiv_neg_of_even hH h 0
  rw [neg_zero] at h1
  ext v
  have h2 : fderiv ℝ H 0 v = -fderiv ℝ H 0 v := by
    conv_lhs => rw [h1]
    rfl
  simp only [zero_apply]
  linarith

/-- The derivative of the polynomial `|z² - 1/16|²` along a line. -/
theorem hasDerivAt_pantsPoly_line (z v : ℂ) :
    HasDerivAt (fun s : ℝ => pantsPoly (z + (s : ℂ) * v))
      (2 * inner ℝ (z ^ 2 - 1 / 16) (2 * z * v)) 0 := by
  have hγc : HasDerivAt (fun s : ℂ => z + s * v) v ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const v).const_add z
  have hec : HasDerivAt (fun s : ℂ => (z + s * v) ^ 2 - 1 / 16) (2 * z * v) ((0 : ℝ) : ℂ) := by
    refine ((hγc.pow 2).sub_const (1 / 16 : ℂ)).congr_deriv ?_
    simp
  have hn := hec.comp_ofReal.norm_sq
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hn
  exact hn

/-- The derivative of the polynomial `|z² - 1/16|²` at `z` in the direction `v` is
`2 ⟪z² - 1/16, 2 z v⟫`. -/
theorem fderiv_pantsPoly_apply (z v : ℂ) :
    fderiv ℝ pantsPoly z v = 2 * inner ℝ (z ^ 2 - 1 / 16) (2 * z * v) := by
  have hγ : HasDerivAt (fun s : ℝ => z + (s : ℂ) * v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const v
    simpa using this.const_add z
  have h0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
  have h1 : HasDerivAt (pantsPoly ∘ fun s : ℝ => z + (s : ℂ) * v) (fderiv ℝ pantsPoly z v) 0 :=
    ((contDiff_pantsPoly.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hγ h0.symm)
  exact h1.unique (hasDerivAt_pantsPoly_line z v)

/-- The polynomial `|z² - 1/16|²` has no critical point other than the origin and its two
zeros: its derivative at `z` in the direction `(z² - 1/16) conj(2 z)` is
`2 |z² - 1/16|² |2 z|²`. -/
theorem fderiv_pantsPoly_ne_zero {z : ℂ} (hz : z ≠ 0) (hz' : z ^ 2 - 1 / 16 ≠ 0) :
    fderiv ℝ pantsPoly z ≠ 0 := by
  intro h0
  have h := fderiv_pantsPoly_apply z ((z ^ 2 - 1 / 16) * (starRingEnd ℂ) (2 * z))
  have e : inner ℝ (z ^ 2 - 1 / 16) (2 * z * ((z ^ 2 - 1 / 16) * (starRingEnd ℂ) (2 * z)))
      = Complex.normSq (z ^ 2 - 1 / 16) * Complex.normSq (2 * z) := by
    rw [Complex.inner]
    have e2 : 2 * z * ((z ^ 2 - 1 / 16) * (starRingEnd ℂ) (2 * z)) * (starRingEnd ℂ)
        (z ^ 2 - 1 / 16)
        = ((Complex.normSq (z ^ 2 - 1 / 16) * Complex.normSq (2 * z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, ← Complex.mul_conj]
      ring
    rw [e2, Complex.ofReal_re]
  rw [h0, e] at h
  have h1 : 0 < Complex.normSq (z ^ 2 - 1 / 16) := Complex.normSq_pos.mpr hz'
  have h2 : 0 < Complex.normSq (2 * z) := Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hz)
  have h3 : 0 < 2 * (Complex.normSq (z ^ 2 - 1 / 16) * Complex.normSq (2 * z)) := by positivity
  simp only [zero_apply] at h
  linarith

/-- Away from the three boundary circles the blend agrees with the polynomial near the
point. -/
theorem pantsBlend_eventuallyEq_pantsPoly {z : ℂ} (h1 : 9 / 625 < ‖z - 1 / 4‖ ^ 2)
    (h2 : 9 / 625 < ‖z + 1 / 4‖ ^ 2) (h3 : ‖z‖ ^ 2 < 9 / 25) :
    pantsBlend =ᶠ[𝓝 z] pantsPoly := by
  have c1 : ContinuousAt (fun z : ℂ => ‖z - 1 / 4‖ ^ 2) z := by fun_prop
  have c2 : ContinuousAt (fun z : ℂ => ‖z + 1 / 4‖ ^ 2) z := by fun_prop
  have c3 : ContinuousAt (fun z : ℂ => ‖z‖ ^ 2) z := by fun_prop
  filter_upwards [c1.eventually (lt_mem_nhds h1), c2.eventually (lt_mem_nhds h2),
    c3.eventually (gt_mem_nhds h3)] with z' e1 e2 e3
  exact pantsBlend_of_middle e1.le e2.le e3.le

/-- The only critical point of the blend in the standard pair of pants is the origin. -/
theorem fderiv_pantsBlend_eq_zero_iff {z : ℂ} (hz : z ∈ pantsRegion) :
    fderiv ℝ pantsBlend z = 0 ↔ z = 0 := by
  have hdiff : Differentiable ℝ pantsBlend := contDiff_pantsBlend.differentiable (by simp)
  refine ⟨fun h => ?_, fun h => h ▸ fderiv_eq_zero_of_even hdiff pantsBlend_neg⟩
  by_contra hz0
  have key : ∀ z : ℂ, 1 / 12 ≤ ‖z - 1 / 4‖ → ‖z - 1 / 4‖ ^ 2 < 1 / 64 →
      fderiv ℝ pantsBlend z ≠ 0 := by
    intro z hz1 hz2
    have hρ : ‖z - 1 / 4‖ < 1 / 8 := by
      by_contra hcon
      have : (1 / 8 : ℝ) ^ 2 ≤ ‖z - 1 / 4‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (not_lt.mp hcon) 2
      norm_num at this
      linarith
    have hρ0 : (‖z - 1 / 4‖ : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ‖z - 1 / 4‖ := by linarith
      exact_mod_cast this.ne'
    have hw : ‖(z - 1 / 4) / (‖z - 1 / 4‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self]
      have : (0 : ℝ) < ‖z - 1 / 4‖ := by linarith
      exact this.ne'
    have hzw : z = 1 / 4 + (‖z - 1 / 4‖ : ℂ) * ((z - 1 / 4) / (‖z - 1 / 4‖ : ℂ)) := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hρ0]
      ring
    rw [hzw]
    exact fderiv_pantsBlend_ray_right_ne_zero hw hz1 hρ
  obtain ⟨hr, hl, hr'⟩ := hz
  by_cases h1 : ‖z - 1 / 4‖ ^ 2 < 1 / 64
  · exact key z hr' h1 h
  by_cases h2 : ‖z + 1 / 4‖ ^ 2 < 1 / 64
  · have e : ‖-z - 1 / 4‖ = ‖z + 1 / 4‖ := by rw [← norm_neg]; ring_nf
    exact key (-z) (by rw [e]; exact hl) (by rw [e]; exact h2)
      (by rw [fderiv_neg_of_even hdiff pantsBlend_neg, h, neg_zero])
  by_cases h3 : ‖z‖ ^ 2 < 9 / 25
  · rw [(pantsBlend_eventuallyEq_pantsPoly (by linarith) (by linarith) h3).fderiv_eq] at h
    refine fderiv_pantsPoly_ne_zero hz0 (fun h0 => ?_) h
    have hP : pantsPoly z = 0 := by rw [pantsPoly, h0, norm_zero]; norm_num
    rw [pantsPoly_eq_mul] at hP
    nlinarith
  · have hr2 : 1 / 2 < ‖z‖ := by
      by_contra hcon
      have : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) (not_lt.mp hcon) 2
      norm_num at this
      linarith
    have hz0' : (‖z‖ : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ‖z‖ := by linarith
      exact_mod_cast this.ne'
    have hw : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self]
      have : (0 : ℝ) < ‖z‖ := by linarith
      exact this.ne'
    have hzw : z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hz0']
    rw [hzw] at h
    exact fderiv_pantsBlend_ray_outer_ne_zero hw hr2 h

/-! ### Bounds -/

/-- Off the two inner circles of the standard pair of pants, and outside them, the blend is
larger than its value `1/1024` on these circles. -/
theorem lt_pantsBlend {z : ℂ} (h1 : 1 / 12 < ‖z - 1 / 4‖) (h2 : 1 / 12 < ‖z + 1 / 4‖) :
    1 / 1024 < pantsBlend z := by
  have key : ∀ z : ℂ, 1 / 12 < ‖z - 1 / 4‖ → ‖z - 1 / 4‖ ^ 2 < 1 / 64 →
      1 / 1024 < pantsBlend z := by
    intro z hz1 hz2
    have hq : 1 / 144 < ‖z - 1 / 4‖ ^ 2 := by
      have := pow_lt_pow_left₀ hz1 (by norm_num) (two_ne_zero)
      norm_num at this
      linarith
    have hz2' := hz2
    rw [sq_norm_sub_eq] at hz2'
    have hx1 : 1 / 8 < z.re := by nlinarith [sq_nonneg z.im]
    have hq' : 9 / 64 ≤ ‖z + 1 / 4‖ ^ 2 := by
      rw [sq_norm_add_eq]
      nlinarith [sq_nonneg z.im]
    rw [pantsBlend_of_near_right hz2, pantsPoly_eq_mul]
    have hm0 : 0 ≤ holeSwitch (‖z - 1 / 4‖ ^ 2) := switch_nonneg _ _ _
    nlinarith [mul_nonneg hm0 (mul_nonneg (by linarith : (0 : ℝ) ≤ ‖z - 1 / 4‖ ^ 2)
      (by linarith : (0 : ℝ) ≤ ‖z + 1 / 4‖ ^ 2 - 9 / 64))]
  by_cases c1 : ‖z - 1 / 4‖ ^ 2 < 1 / 64
  · exact key z h1 c1
  by_cases c2 : ‖z + 1 / 4‖ ^ 2 < 1 / 64
  · have e : ‖-z - 1 / 4‖ = ‖z + 1 / 4‖ := by rw [← norm_neg]; ring_nf
    rw [← pantsBlend_neg]
    exact key (-z) (by rw [e]; exact h2) (by rw [e]; exact c2)
  have c1' := not_lt.mp c1
  have c2' := not_lt.mp c2
  have hsum : 1 / 8 ≤ ‖z - 1 / 4‖ ^ 2 + ‖z + 1 / 4‖ ^ 2 := by
    rw [sq_norm_sub_eq, sq_norm_add_eq]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hP : 1 / 1024 < pantsPoly z := by
    rw [pantsPoly_eq_mul]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ‖z - 1 / 4‖ ^ 2 - 1 / 64)
      (by linarith : (0 : ℝ) ≤ ‖z + 1 / 4‖ ^ 2 - 1 / 64)]
  by_cases c3 : ‖z‖ ^ 2 ≤ 9 / 25
  · rw [pantsBlend_of_middle (by linarith) (by linarith) c3]
    exact hP
  · have c3' := not_le.mp c3
    rw [pantsBlend_of_outer (by linarith)]
    have hn0 : 0 ≤ rimSwitch (‖z‖ ^ 2) := switch_nonneg _ _ _
    have hMP : pantsPoly z ≤ 25 / 16 * (‖z‖ ^ 2) ^ 2 := by
      rw [pantsPoly_eq, sq_norm_eq]
      rw [sq_norm_eq] at c3'
      nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re ^ 2 + z.im ^ 2)]
    nlinarith [mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ 25 / 16 * (‖z‖ ^ 2) ^ 2 - pantsPoly z)]

/-- Inside the unit circle the blend is smaller than its value `25/16` on this circle. -/
theorem pantsBlend_lt {z : ℂ} (h : ‖z‖ < 1) : pantsBlend z < 25 / 16 := by
  have hR : ‖z‖ ^ 2 < 1 := by
    have := pow_lt_pow_left₀ h (norm_nonneg z) (two_ne_zero)
    simpa using this
  have hPle : pantsPoly z ≤ (‖z‖ ^ 2 + 1 / 16) ^ 2 := by
    rw [pantsPoly_eq, sq_norm_eq]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have key : ∀ z : ℂ, ‖z - 1 / 4‖ ^ 2 < 1 / 64 → pantsBlend z < 25 / 16 := by
    intro z hz2
    have hz2' := hz2
    rw [sq_norm_sub_eq] at hz2'
    have hx1 : 1 / 8 < z.re := by nlinarith [sq_nonneg z.im]
    have hx2 : z.re < 3 / 8 := by nlinarith [sq_nonneg z.im]
    have hq' : 9 / 64 ≤ ‖z + 1 / 4‖ ^ 2 := by
      rw [sq_norm_add_eq]
      nlinarith [sq_nonneg z.im]
    have hq'' : ‖z + 1 / 4‖ ^ 2 < 1 := by
      rw [sq_norm_add_eq]
      nlinarith
    rw [pantsBlend_of_near_right hz2, pantsPoly_eq_mul]
    have hm0 : 0 ≤ holeSwitch (‖z - 1 / 4‖ ^ 2) := switch_nonneg _ _ _
    have hm1 : holeSwitch (‖z - 1 / 4‖ ^ 2) ≤ 1 := switch_le_one _ _ _
    have hq0 : 0 ≤ ‖z - 1 / 4‖ ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - holeSwitch (‖z - 1 / 4‖ ^ 2))
      (mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ ‖z + 1 / 4‖ ^ 2 - 9 / 64)),
      mul_nonneg hq0 (by linarith : (0 : ℝ) ≤ 1 - ‖z + 1 / 4‖ ^ 2)]
  by_cases c1 : ‖z - 1 / 4‖ ^ 2 < 1 / 64
  · exact key z c1
  by_cases c2 : ‖z + 1 / 4‖ ^ 2 < 1 / 64
  · have e : ‖-z - 1 / 4‖ = ‖z + 1 / 4‖ := by rw [← norm_neg]; ring_nf
    rw [← pantsBlend_neg]
    exact key (-z) (by rw [e]; exact c2)
  have c1' := not_lt.mp c1
  have c2' := not_lt.mp c2
  by_cases c3 : ‖z‖ ^ 2 ≤ 9 / 25
  · rw [pantsBlend_of_middle (by linarith) (by linarith) c3]
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  · have c3' := not_le.mp c3
    rw [pantsBlend_of_outer (by linarith)]
    have hn0 : 0 ≤ rimSwitch (‖z‖ ^ 2) := switch_nonneg _ _ _
    have hn1 : rimSwitch (‖z‖ ^ 2) ≤ 1 := switch_le_one _ _ _
    have hMP : pantsPoly z ≤ 25 / 16 * (‖z‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ ^ 2)]
    have hM : 25 / 16 * (‖z‖ ^ 2) ^ 2 < 25 / 16 := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - rimSwitch (‖z‖ ^ 2))
      (by linarith : (0 : ℝ) ≤ 25 / 16 * (‖z‖ ^ 2) ^ 2 - pantsPoly z)]

/-! ### The profiles on the collars -/

/-- The profile of the Morse function near the inner circles, as a function of the blend:
`tan(π (32 √u - 1))`. On the circle of radius `ρ` around a centre, where the blend is
`9/64 ρ²`, it is `tan(π (12 ρ - 1))`. -/
noncomputable def innerProfile (u : ℝ) : ℝ :=
  Real.tan (Real.pi * (32 * Real.sqrt u - 1))

/-- The profile of the Morse function near the outer circle, as a function of the blend:
`1 - tan(π (1 - (16 v / 25)^(1/4)))`. On the circle of radius `r` around the origin, where the
blend is `25/16 r⁴`, it is `1 - tan(π (1 - r))`. -/
noncomputable def outerProfile (v : ℝ) : ℝ :=
  1 - Real.tan (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v))))

/-- The inner profile vanishes at the value `1/1024` of the blend on the two inner circles. -/
theorem innerProfile_base : innerProfile (1 / 1024) = 0 := by
  have h : Real.sqrt (1 / 1024) = 1 / 32 := by
    rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [innerProfile, h]
  norm_num

/-- The outer profile is `1` at the value `25/16` of the blend on the outer circle. -/
theorem outerProfile_base : outerProfile (25 / 16) = 1 := by
  rw [outerProfile]
  norm_num

/-- The inner profile at the value of the blend on the circle of radius `ρ` around a centre. -/
theorem innerProfile_collar {ρ : ℝ} (hρ : 0 ≤ ρ) :
    innerProfile (9 / 64 * ρ ^ 2) = Real.tan (Real.pi * (12 * ρ - 1)) := by
  have h : Real.sqrt (9 / 64 * ρ ^ 2) = 3 / 8 * ρ := by
    rw [show (9 / 64 * ρ ^ 2 : ℝ) = (3 / 8 * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [innerProfile, h]
  ring_nf

/-- The outer profile at the value of the blend on the circle of radius `r` around the origin. -/
theorem outerProfile_collar {r : ℝ} (hr : 0 ≤ r) :
    outerProfile (25 / 16 * r ^ 4) = 1 - Real.tan (Real.pi * (1 - r)) := by
  have h : Real.sqrt (Real.sqrt (16 / 25 * (25 / 16 * r ^ 4))) = r := by
    rw [show (16 / 25 * (25 / 16 * r ^ 4) : ℝ) = (r ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq hr]
  rw [outerProfile, h]

/-- Near `1/1024` the inner profile is smooth with positive derivative. -/
theorem innerProfile_spec :
    ∀ᶠ u in 𝓝 (1 / 1024 : ℝ), ContDiffAt ℝ ∞ innerProfile u ∧ 0 < deriv innerProfile u := by
  have hI : Ioo (1 / 4096 : ℝ) (9 / 4096) ∈ 𝓝 (1 / 1024 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hI] with u hu
  obtain ⟨hu1, hu2⟩ := hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu1
    norm_num at hu1
  have hs1 : 1 / 64 < Real.sqrt u := by
    rw [show (1 / 64 : ℝ) = Real.sqrt ((1 / 64) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  have hs2 : Real.sqrt u < 3 / 64 := by
    rw [show (3 / 64 : ℝ) = Real.sqrt ((3 / 64) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by linarith) (by norm_num; linarith)
  have hcos : 0 < Real.cos (Real.pi * (32 * Real.sqrt u - 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_pos Real.pi_pos (by linarith : (0 : ℝ) < 32 * Real.sqrt u - 1 + 1 / 2)]
    · nlinarith [mul_pos Real.pi_pos (by linarith : (0 : ℝ) < 1 / 2 - (32 * Real.sqrt u - 1))]
  have hinner : HasDerivAt (fun u => Real.pi * (32 * Real.sqrt u - 1))
      (Real.pi * (32 * (1 / (2 * Real.sqrt u)))) u :=
    (((Real.hasDerivAt_sqrt hu0).const_mul 32).sub_const 1).const_mul Real.pi
  have htan : HasDerivAt innerProfile
      (1 / Real.cos (Real.pi * (32 * Real.sqrt u - 1)) ^ 2
        * (Real.pi * (32 * (1 / (2 * Real.sqrt u))))) u :=
    (Real.hasDerivAt_tan hcos.ne').comp u hinner
  refine ⟨?_, ?_⟩
  · exact (Real.contDiffAt_tan.mpr hcos.ne').comp u (contDiffAt_const.mul
      ((contDiffAt_const.mul (Real.contDiffAt_sqrt hu0)).sub contDiffAt_const))
  · rw [htan.deriv]
    have hpos : 0 < Real.sqrt u := by linarith
    have := Real.pi_pos
    positivity

/-- Near `25/16` the outer profile is smooth with positive derivative. -/
theorem outerProfile_spec :
    ∀ᶠ v in 𝓝 (25 / 16 : ℝ), ContDiffAt ℝ ∞ outerProfile v ∧ 0 < deriv outerProfile v := by
  have hI : Ioo (25 / 256 : ℝ) (2025 / 256) ∈ 𝓝 (25 / 16 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hI] with v hv
  obtain ⟨hv1, hv2⟩ := hv
  have ha1 : 1 / 4 < Real.sqrt (16 / 25 * v) := by
    rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  have ha2 : Real.sqrt (16 / 25 * v) < 9 / 4 := by
    rw [show (9 / 4 : ℝ) = Real.sqrt ((9 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by linarith) (by norm_num; linarith)
  have hb1 : 1 / 2 < Real.sqrt (Real.sqrt (16 / 25 * v)) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]
    exact ha1
  have hb2 : Real.sqrt (Real.sqrt (16 / 25 * v)) < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_lt_sqrt (by linarith) ?_
    rw [show ((3 / 2 : ℝ)) ^ 2 = 9 / 4 by norm_num]
    exact ha2
  have hcos : 0 < Real.cos (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_pos Real.pi_pos
        (by linarith : (0 : ℝ) < 1 - Real.sqrt (Real.sqrt (16 / 25 * v)) + 1 / 2)]
    · nlinarith [mul_pos Real.pi_pos
        (by linarith : (0 : ℝ) < 1 / 2 - (1 - Real.sqrt (Real.sqrt (16 / 25 * v))))]
  have hlin : HasDerivAt (fun v : ℝ => 16 / 25 * v) (16 / 25) v := by
    simpa using (hasDerivAt_id v).const_mul (16 / 25 : ℝ)
  have hφ : HasDerivAt (fun v : ℝ => Real.sqrt (Real.sqrt (16 / 25 * v)))
      (16 / 25 / (2 * Real.sqrt (16 / 25 * v)) / (2 * Real.sqrt (Real.sqrt (16 / 25 * v)))) v :=
    (hlin.sqrt (by linarith)).sqrt (by linarith)
  have hinner : HasDerivAt (fun v : ℝ => Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v))))
      (Real.pi * (0 - 16 / 25 / (2 * Real.sqrt (16 / 25 * v))
        / (2 * Real.sqrt (Real.sqrt (16 / 25 * v))))) v :=
    ((hasDerivAt_const v (1 : ℝ)).sub hφ).const_mul Real.pi
  have htan' : HasDerivAt
      (fun v : ℝ => Real.tan (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))))
      (1 / Real.cos (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))) ^ 2
        * (Real.pi * (0 - 16 / 25 / (2 * Real.sqrt (16 / 25 * v))
          / (2 * Real.sqrt (Real.sqrt (16 / 25 * v)))))) v :=
    HasDerivAt.comp (h₂ := Real.tan) v (Real.hasDerivAt_tan hcos.ne') hinner
  have htan : HasDerivAt outerProfile
      (0 - 1 / Real.cos (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))) ^ 2
        * (Real.pi * (0 - 16 / 25 / (2 * Real.sqrt (16 / 25 * v))
          / (2 * Real.sqrt (Real.sqrt (16 / 25 * v)))))) v :=
    (hasDerivAt_const v (1 : ℝ)).sub htan'
  refine ⟨?_, ?_⟩
  · have hc1 : ContDiffAt ℝ ∞ (fun v : ℝ => Real.sqrt (16 / 25 * v)) v :=
      (Real.contDiffAt_sqrt (by linarith)).comp v (contDiffAt_const.mul contDiffAt_id)
    have hc2 : ContDiffAt ℝ ∞ (fun v : ℝ => Real.sqrt (Real.sqrt (16 / 25 * v))) v :=
      (Real.contDiffAt_sqrt (by linarith)).comp v hc1
    have hc3 : ContDiffAt ℝ ∞
        (fun v : ℝ => Real.tan (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v))))) v :=
      ContDiffAt.comp (g := Real.tan) v (Real.contDiffAt_tan.mpr hcos.ne')
        (contDiffAt_const.mul (contDiffAt_const.sub hc2))
    exact contDiffAt_const.sub hc3
  · rw [htan.deriv]
    have hp1 : 0 < Real.sqrt (16 / 25 * v) := by linarith
    have hp2 : 0 < Real.sqrt (Real.sqrt (16 / 25 * v)) := by linarith
    have hpi := Real.pi_pos
    have e : 0 - 1 / Real.cos (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))) ^ 2
        * (Real.pi * (0 - 16 / 25 / (2 * Real.sqrt (16 / 25 * v))
          / (2 * Real.sqrt (Real.sqrt (16 / 25 * v)))))
        = 1 / Real.cos (Real.pi * (1 - Real.sqrt (Real.sqrt (16 / 25 * v)))) ^ 2
        * (Real.pi * (16 / 25 / (2 * Real.sqrt (16 / 25 * v))
          / (2 * Real.sqrt (Real.sqrt (16 / 25 * v))))) := by ring
    rw [e]
    positivity

/-! ### The blend on the collars -/

/-- On a circle of radius at most `0.09` around `1/4` the blend is `9/64` times the squared
radius. -/
theorem pantsBlend_collar_right {w : ℂ} (hw : ‖w‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 81 / 10000) :
    pantsBlend (1 / 4 + (ρ : ℂ) * w) = 9 / 64 * ρ ^ 2 := by
  rw [pantsBlend_ray_right hw (by linarith), holeSwitch, switch_of_le (by norm_num) hρ]
  ring

/-- On a circle of radius at most `0.09` around `-1/4` the blend is `9/64` times the squared
radius. -/
theorem pantsBlend_collar_left {w : ℂ} (hw : ‖w‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 81 / 10000) :
    pantsBlend (-1 / 4 + (ρ : ℂ) * w) = 9 / 64 * ρ ^ 2 := by
  have e : (-1 / 4 + (ρ : ℂ) * w) = -(1 / 4 + (ρ : ℂ) * (-w)) := by ring
  rw [e, pantsBlend_neg, pantsBlend_collar_right (by rwa [norm_neg]) hρ]

/-- On a circle of radius at least `0.9` around the origin the blend is `25/16` times the
fourth power of the radius. -/
theorem pantsBlend_collar_outer {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : 81 / 100 ≤ r ^ 2) :
    pantsBlend ((r : ℂ) * w) = 25 / 16 * r ^ 4 := by
  rw [pantsBlend_ray_outer hw (by linarith), rimSwitch, switch_of_ge (by norm_num) hr]
  ring

/-! ### The saddle at the origin -/

/-- The derivative of a function of the blend. -/
theorem fderiv_comp_pantsBlend {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ) (z : ℂ) :
    fderiv ℝ (κ ∘ pantsBlend) z = deriv κ (pantsBlend z) • fderiv ℝ pantsBlend z :=
  ((hκ (pantsBlend z)).hasDerivAt.comp_hasFDerivAt z
    ((contDiff_pantsBlend.differentiable (by simp)) z).hasFDerivAt).fderiv

/-- The second derivative at the origin of an increasing function of the blend is
nondegenerate: in the directions `u` and `conj u` it is `-κ'(1/256) |u|² / 4`. -/
theorem exists_hessian_ne_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ u, 0 < deriv κ u)
    {u : ℂ} (hu : u ≠ 0) : ∃ v : ℂ, fderiv ℝ (fderiv ℝ (κ ∘ pantsBlend)) 0 u v ≠ 0 := by
  set v : ℂ := (starRingEnd ℂ) u with hv
  refine ⟨v, ?_⟩
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hF : ContDiff ℝ ∞ (κ ∘ pantsBlend) := hκ.comp contDiff_pantsBlend
  have hΦ : Differentiable ℝ (fderiv ℝ (κ ∘ pantsBlend)) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const u
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (κ ∘ pantsBlend) ((t : ℂ) * u))
      (fderiv ℝ (fderiv ℝ (κ ∘ pantsBlend)) 0 u) 0 :=
    (hΦ 0).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ (κ ∘ pantsBlend) ((t : ℂ) * u) v)
      (fderiv ℝ (fderiv ℝ (κ ∘ pantsBlend)) 0 u v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
  set ψ : ℝ → ℝ := fun t => deriv κ (pantsPoly ((t : ℂ) * u))
    * (2 * inner ℝ (((t : ℂ) * u) ^ 2 - 1 / 16) (2 * u * v)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have hd : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
    have hp : Continuous fun t : ℝ => pantsPoly ((t : ℂ) * u) :=
      contDiff_pantsPoly.continuous.comp (by fun_prop)
    have hi : Continuous fun t : ℝ => inner ℝ (((t : ℂ) * u) ^ 2 - 1 / 16) (2 * u * v) :=
      Continuous.inner (by fun_prop) continuous_const
    exact ((hd.comp hp).mul (continuous_const.mul hi)).continuousAt
  have h3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      fderiv ℝ (κ ∘ pantsBlend) ((t : ℂ) * u) v = t * ψ t := by
    have hz1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 9 / 625 < ‖(t : ℂ) * u - 1 / 4‖ ^ 2 := by
      have hc1 : ContinuousAt (fun t : ℝ => ‖(t : ℂ) * u - 1 / 4‖ ^ 2) 0 := by fun_prop
      refine hc1.eventually (lt_mem_nhds ?_)
      beta_reduce
      rw [sq_norm_sub_eq]
      norm_num
    have hz2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 9 / 625 < ‖(t : ℂ) * u + 1 / 4‖ ^ 2 := by
      have hc1 : ContinuousAt (fun t : ℝ => ‖(t : ℂ) * u + 1 / 4‖ ^ 2) 0 := by fun_prop
      refine hc1.eventually (lt_mem_nhds ?_)
      beta_reduce
      rw [sq_norm_add_eq]
      norm_num
    have hz3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖(t : ℂ) * u‖ ^ 2 < 9 / 25 := by
      have hc1 : ContinuousAt (fun t : ℝ => ‖(t : ℂ) * u‖ ^ 2) 0 := by fun_prop
      refine hc1.eventually (gt_mem_nhds ?_)
      norm_num
    filter_upwards [hz1, hz2, hz3] with t e1 e2 e3
    rw [fderiv_comp_pantsBlend hκd, smul_apply, smul_eq_mul,
      (pantsBlend_eventuallyEq_pantsPoly e1 e2 e3).fderiv_eq,
      pantsBlend_of_middle e1.le e2.le e3.le, fderiv_pantsPoly_apply]
    have e : (2 * ((t : ℂ) * u) * v) = t • (2 * u * v) := by
      rw [Complex.real_smul]
      ring
    rw [e, real_inner_smul_right, hψ]
    ring
  have h4 : HasDerivAt (fun t : ℝ => t * ψ t) (ψ 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Filter.Tendsto ψ (𝓝[≠] 0) (𝓝 (ψ 0)) :=
      hψc.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht0' : t ≠ 0 := ht0
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
    field_simp
  have h5 := h2.unique (h4.congr_of_eventuallyEq h3)
  rw [h5, hψ]
  have e1 : ((((0 : ℝ) : ℂ) * u) ^ 2 - 1 / 16 : ℂ) = ((-1 / 16 : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (2 * u * v : ℂ) = ((2 * Complex.normSq u : ℝ) : ℂ) := by
    rw [hv]
    push_cast
    rw [← Complex.mul_conj]
    ring
  have e3 : inner ℝ ((((0 : ℝ) : ℂ) * u) ^ 2 - 1 / 16) (2 * u * v)
      = 2 * Complex.normSq u * (-1 / 16) := by
    rw [e1, e2, Complex.inner, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [e3]
  have hN : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  exact (mul_neg_of_pos_of_neg (hκ' _) (by linarith)).ne

/-- The value of the blend at the origin. -/
theorem pantsBlend_zero : pantsBlend 0 = 1 / 256 := by
  rw [pantsBlend_of_middle (by rw [sq_norm_sub_eq]; norm_num)
    (by rw [sq_norm_add_eq]; norm_num) (by norm_num), pantsPoly_eq]
  norm_num

/-- On the imaginary axis the blend is at least its value at the origin. -/
theorem pantsBlend_zero_le_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    pantsBlend 0 ≤ pantsBlend z := by
  rw [pantsBlend_zero]
  have hP : pantsPoly z = (z.im ^ 2 + 1 / 16) ^ 2 := by
    rw [pantsPoly_eq, hz]
    ring
  have hn : ‖z‖ ^ 2 = z.im ^ 2 := by
    rw [sq_norm_eq, hz]
    ring
  have h1 : 1 / 256 ≤ (z.im ^ 2 + 1 / 16) ^ 2 := by nlinarith [sq_nonneg z.im]
  rcases le_or_gt (‖z‖ ^ 2) (9 / 25) with h | h
  · rwa [pantsBlend_of_middle (by rw [sq_norm_sub_eq, hz]; nlinarith [sq_nonneg z.im])
      (by rw [sq_norm_add_eq, hz]; nlinarith [sq_nonneg z.im]) h, hP]
  · rw [pantsBlend_of_outer (by linarith), hP, hn]
    rw [hn] at h
    have hn0 : 0 ≤ rimSwitch (z.im ^ 2) := switch_nonneg _ _ _
    have hn1 : rimSwitch (z.im ^ 2) ≤ 1 := switch_le_one _ _ _
    have h2 : 1 / 256 ≤ 25 / 16 * (z.im ^ 2) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hn0 (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 h1)]

/-- An increasing function of the blend decreases from the origin along the real axis and
increases along the imaginary axis. -/
theorem eventually_saddle {κ : ℝ → ℝ} (hκ : StrictMono κ) :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, (κ ∘ pantsBlend) (x : ℂ) < (κ ∘ pantsBlend) 0 ∧
      (κ ∘ pantsBlend) 0 < (κ ∘ pantsBlend) ((x : ℂ) * Complex.I) := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| < 1 / 10 := by
    have hc : ContinuousAt (fun x : ℝ => |x|) 0 := continuous_abs.continuousAt
    exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds (by simp)))
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have hx0' : x ≠ 0 := hx0
  have hxsq : 0 < x ^ 2 := by positivity
  have hxsq' : x ^ 2 < 1 / 100 := by nlinarith
  have e1 : pantsBlend (x : ℂ) = (x ^ 2 - 1 / 16) ^ 2 := by
    rw [pantsBlend_of_middle
      (by rw [sq_norm_sub_eq]; simp only [Complex.ofReal_re, Complex.ofReal_im]; nlinarith)
      (by rw [sq_norm_add_eq]; simp only [Complex.ofReal_re, Complex.ofReal_im]; nlinarith)
      (by rw [sq_norm_eq]; simp only [Complex.ofReal_re, Complex.ofReal_im]; nlinarith),
      pantsPoly_eq]
    simp
  have e2 : pantsBlend ((x : ℂ) * Complex.I) = (x ^ 2 + 1 / 16) ^ 2 := by
    rw [pantsBlend_of_middle
      (by rw [sq_norm_sub_eq]; simp; nlinarith)
      (by rw [sq_norm_add_eq]; simp; nlinarith)
      (by rw [sq_norm_eq]; simp; nlinarith), pantsPoly_eq]
    simp
    ring
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, pantsBlend_zero, e1, e2]
  exact ⟨hκ (by nlinarith), hκ (by nlinarith)⟩

/-! ### The model function -/

/-- **The model Morse function on the pair of pants.** On a neighbourhood of the standard pair of
pants `pantsRegion` (the closed unit disc minus the two open discs of radius `1/12` around
`±1/4`) there is a smooth function `F` which, in the standard collars of the three boundary
circles, is the collar parameter `s` near the two inner circles and `1 - s` near the outer
circle, takes values strictly between `0` and `1` off the boundary, and has the origin as its
only critical point, a nondegenerate saddle: `F` decreases from the origin along the real axis
and increases along the imaginary axis, on all of which it is at least its value at the
origin. -/
theorem exists_pants_function :
    ∃ (F : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ pantsRegion ⊆ U ∧ ContDiffOn ℝ ∞ F U ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s < ε → ∀ w : ℂ, ‖w‖ = 1 →
        F (-1 / 4 + (((1 + Real.arctan s / Real.pi) / 12 : ℝ) : ℂ) * w) = s ∧
        F (1 / 4 + (((1 + Real.arctan s / Real.pi) / 12 : ℝ) : ℂ) * w) = s ∧
        F (((1 - Real.arctan s / Real.pi : ℝ) : ℂ) * w) = 1 - s) ∧
      (∀ z ∈ pantsRegion, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ →
        F z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z ∈ pantsRegion, fderiv ℝ F z = 0 ↔ z = 0) ∧
      (∀ u : ℂ, u ≠ 0 → ∃ v : ℂ, fderiv ℝ (fderiv ℝ F) 0 u v ≠ 0) ∧
      (∀ z ∈ pantsRegion, z.re = 0 → F 0 ≤ F z) ∧
      (∀ᶠ x : ℝ in 𝓝[≠] 0, F (x : ℂ) < F 0 ∧ F 0 < F ((x : ℂ) * Complex.I)) := by
  obtain ⟨κ, hκ, hκ', hκ1, hκ2⟩ := exists_contDiff_deriv_pos_eventuallyEq
    (by norm_num : (1 / 1024 : ℝ) < 25 / 16) innerProfile_spec outerProfile_spec
    (by rw [innerProfile_base, outerProfile_base]; norm_num)
  have hmono : StrictMono κ := strictMono_of_deriv_pos hκ'
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hb1 : κ (1 / 1024) = 0 := by rw [hκ1.eq_of_nhds, innerProfile_base]
  have hb2 : κ (25 / 16) = 1 := by rw [hκ2.eq_of_nhds, outerProfile_base]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨κ ∘ pantsBlend, univ, isOpen_univ, subset_univ _,
    (hκ.comp contDiff_pantsBlend).contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have E1 : ∀ᶠ s in 𝓝 (0 : ℝ), |Real.arctan s / Real.pi| < 2 / 25 := by
      have hc : ContinuousAt (fun s : ℝ => |Real.arctan s / Real.pi|) 0 :=
        (continuous_abs.comp (Real.continuous_arctan.div_const _)).continuousAt
      refine hc.eventually (gt_mem_nhds ?_)
      simp
    have E2 : ∀ᶠ s in 𝓝 (0 : ℝ), κ (9 / 64 * ((1 + Real.arctan s / Real.pi) / 12) ^ 2)
        = innerProfile (9 / 64 * ((1 + Real.arctan s / Real.pi) / 12) ^ 2) := by
      have hc : Filter.Tendsto (fun s : ℝ => 9 / 64 * ((1 + Real.arctan s / Real.pi) / 12) ^ 2)
          (𝓝 0) (𝓝 (1 / 1024)) := by
        have hc' : Continuous fun s : ℝ => 9 / 64 * ((1 + Real.arctan s / Real.pi) / 12) ^ 2 :=
          continuous_const.mul (((continuous_const.add
            (Real.continuous_arctan.div_const _)).div_const _).pow 2)
        have h0 := hc'.tendsto 0
        have e0 : (9 / 64 * ((1 + Real.arctan 0 / Real.pi) / 12) ^ 2 : ℝ) = 1 / 1024 := by
          rw [Real.arctan_zero]
          norm_num
        rwa [e0] at h0
      exact hc.eventually hκ1
    have E3 : ∀ᶠ s in 𝓝 (0 : ℝ), κ (25 / 16 * (1 - Real.arctan s / Real.pi) ^ 4)
        = outerProfile (25 / 16 * (1 - Real.arctan s / Real.pi) ^ 4) := by
      have hc : Filter.Tendsto (fun s : ℝ => 25 / 16 * (1 - Real.arctan s / Real.pi) ^ 4)
          (𝓝 0) (𝓝 (25 / 16)) := by
        have hc' : Continuous fun s : ℝ => 25 / 16 * (1 - Real.arctan s / Real.pi) ^ 4 :=
          continuous_const.mul ((continuous_const.sub
            (Real.continuous_arctan.div_const _)).pow 4)
        have h0 := hc'.tendsto 0
        have e0 : (25 / 16 * (1 - Real.arctan 0 / Real.pi) ^ 4 : ℝ) = 25 / 16 := by
          rw [Real.arctan_zero]
          norm_num
        rwa [e0] at h0
      exact hc.eventually hκ2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (E1.and (E2.and E3))
    refine ⟨ε, hε, fun s hs0 hsε w hw => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hball (y := s) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs0])
    obtain ⟨e1l, e1u⟩ := abs_lt.mp e1
    have hρ0 : (0 : ℝ) ≤ (1 + Real.arctan s / Real.pi) / 12 := by linarith
    have hρ : ((1 + Real.arctan s / Real.pi) / 12) ^ 2 ≤ 81 / 10000 := by nlinarith
    have hr0 : (0 : ℝ) ≤ 1 - Real.arctan s / Real.pi := by linarith
    have hr : 81 / 100 ≤ (1 - Real.arctan s / Real.pi) ^ 2 := by nlinarith
    have t1 : Real.pi * (12 * ((1 + Real.arctan s / Real.pi) / 12) - 1) = Real.arctan s := by
      field_simp
      ring
    have t2 : Real.pi * (1 - (1 - Real.arctan s / Real.pi)) = Real.arctan s := by
      field_simp
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.comp_apply, pantsBlend_collar_left hw hρ, e2, innerProfile_collar hρ0, t1,
        Real.tan_arctan]
    · rw [Function.comp_apply, pantsBlend_collar_right hw hρ, e2, innerProfile_collar hρ0, t1,
        Real.tan_arctan]
    · rw [Function.comp_apply, pantsBlend_collar_outer hw hr, e3, outerProfile_collar hr0, t2,
        Real.tan_arctan]
  · intro z _ h1 h2 h3
    exact ⟨hb1.symm.trans_lt (hmono (lt_pantsBlend h3 h2)),
      (hmono (pantsBlend_lt h1)).trans_eq hb2⟩
  · intro z hz
    rw [fderiv_comp_pantsBlend hκd, smul_eq_zero, fderiv_pantsBlend_eq_zero_iff hz]
    exact or_iff_right (hκ' _).ne'
  · exact fun u hu => exists_hessian_ne_zero hκ hκ' hu
  · exact fun z _ hz => hmono.monotone (pantsBlend_zero_le_of_re_eq_zero hz)
  · exact eventually_saddle hmono

end MorseModel
