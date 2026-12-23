/-
An arc whose velocity stays near a fixed direction is a Lipschitz graph over its chord.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs as graphs over their chords

Let `γ` be a differentiable curve in an inner product space and `e` a unit vector such that, for
`a ≤ t ≤ b`, the component `⟪γ' t, e⟫` of the velocity along `e` is at least `c₀ > 0` and the
component orthogonal to `e` has norm at most `c₀ / 8`; let the chord `γ b - γ a` be `ℓ • e`.
Then the arc `γ '' [a, b]` is the graph, over the segment from `γ a` to `γ b`, of a function `u`
with values orthogonal to `e` that is Lipschitz with constant `1/8` and vanishes outside the
open interval `(0, ℓ)`.

* `Knot.exists_lipschitzWith_graph_of_inner_deriv`: the function `u`.
-/

namespace Knot

/-- Clamping to the interval `[0, ℓ]` does not increase distances. -/
theorem abs_max_min_sub_max_min_le (ℓ x y : ℝ) :
    |max 0 (min x ℓ) - max 0 (min y ℓ)| ≤ |x - y| := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm x, min_comm y]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- Let `γ : ℝ → E` be differentiable, `a < b`, `e` a unit vector with `γ b = γ a + ℓ • e`, and
let `c₀ ≤ ⟪γ' t, e⟫` and `‖γ' t - ⟪γ' t, e⟫ • e‖ ≤ c₀ / 8` for `a ≤ t ≤ b`, where `c₀ > 0`.
Then there is `u : ℝ → E`, Lipschitz with constant `1/8`, orthogonal to `e`, bounded by `ℓ / 8`
and vanishing outside `(0, ℓ)`, such that `γ t = γ a + x • e + u x` with `x = ⟪γ t - γ a, e⟫`
for `a ≤ t ≤ b`, and every `x` in `[0, ℓ]` is the coordinate `⟪γ t - γ a, e⟫` of some `t` in
`[a, b]`. -/
theorem exists_lipschitzWith_graph_of_inner_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} (hγ : Differentiable ℝ γ) {a b c₀ ℓ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (e : E) (he : ‖e‖ = 1) (hchord : γ b = γ a + ℓ • e)
    (hpar : ∀ t ∈ Set.Icc a b, c₀ ≤ inner ℝ (deriv γ t) e)
    (hperp : ∀ t ∈ Set.Icc a b, ‖deriv γ t - inner ℝ (deriv γ t) e • e‖ ≤ c₀ / 8) :
    ∃ u : ℝ → E, LipschitzWith (1 / 8) u ∧ (∀ x, inner ℝ (u x) e = 0) ∧
      (∀ x, ‖u x‖ ≤ ℓ / 8) ∧ (∀ x, u x ≠ 0 → x ∈ Set.Ioo 0 ℓ) ∧
      (∀ t ∈ Set.Icc a b,
        γ t = γ a + inner ℝ (γ t - γ a) e • e + u (inner ℝ (γ t - γ a) e)) ∧
      ∀ x ∈ Set.Icc 0 ℓ, ∃ t ∈ Set.Icc a b, inner ℝ (γ t - γ a) e = x := by
  -- the coordinate along the chord, and the part of the curve orthogonal to the chord
  set φ : ℝ → ℝ := fun t => inner ℝ (γ t - γ a) e with hφ
  set G : ℝ → E := fun t => γ t - γ a - φ t • e with hG
  have hφd : ∀ t, HasDerivAt φ (inner ℝ (deriv γ t) e) t := fun t => by
    have h := ((hγ t).hasDerivAt.sub_const (γ a)).inner ℝ (hasDerivAt_const t e)
    simpa using h
  have hGd : ∀ t, HasDerivAt G (deriv γ t - inner ℝ (deriv γ t) e • e) t := fun t =>
    ((hγ t).hasDerivAt.sub_const (γ a)).sub ((hφd t).smul_const e)
  have hφa : φ a = 0 := by simp [hφ]
  have hφb : φ b = ℓ := by simp [hφ, hchord, inner_smul_left, he]
  have hGa : G a = 0 := by simp [hG, hφa]
  have hGb : G b = 0 := by simp [hG, hφb, hchord]
  have hGe : ∀ t, inner ℝ (G t) e = (0 : ℝ) := fun t => by
    simp [hG, hφ, inner_sub_left, inner_smul_left, he]
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  -- the coordinate increases at speed at least `c₀`
  have hmono : ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, t ≤ t' → c₀ * (t' - t) ≤ φ t' - φ t :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hφc.continuousOn
      (fun t _ => (hφd t).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [(hφd t).deriv]
        exact hpar t (interior_subset ht)
  -- the orthogonal part moves eight times slower than the coordinate
  have hle : ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, t ≤ t' →
      ‖G t' - G t‖ ≤ 1 / 8 * |φ t' - φ t| := fun t ht t' ht' htt' => by
    have h1 : ‖G t' - G t‖ ≤ c₀ / 8 * ‖t' - t‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hGd s).differentiableAt)
        (fun s hs => by
          rw [(hGd s).deriv]
          exact hperp s hs) (convex_Icc a b) ht ht'
    have h2 := hmono t ht t' ht' htt'
    have h3 : 0 ≤ t' - t := sub_nonneg.2 htt'
    rw [Real.norm_of_nonneg h3] at h1
    rw [abs_of_nonneg (le_trans (mul_nonneg hc₀.le h3) h2)]
    linarith
  have key : ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, ‖G t' - G t‖ ≤ 1 / 8 * |φ t' - φ t| :=
    fun t ht t' ht' => by
      rcases le_total t t' with h | h
      · exact hle t ht t' ht' h
      · rw [norm_sub_rev, abs_sub_comm]
        exact hle t' ht' t ht h
  have hℓ : 0 ≤ ℓ := by
    have h := hmono a (Set.left_mem_Icc.2 hab.le) b (Set.right_mem_Icc.2 hab.le) hab.le
    rw [hφa, hφb, sub_zero] at h
    exact le_trans (mul_nonneg hc₀.le (sub_nonneg.2 hab.le)) h
  -- every coordinate in `[0, ℓ]` is attained
  have hsurj : ∀ x ∈ Set.Icc 0 ℓ, ∃ t ∈ Set.Icc a b, φ t = x := fun x hx => by
    have h := intermediate_value_Icc hab.le hφc.continuousOn
    rw [hφa, hφb] at h
    exact h hx
  have hclamp : ∀ x : ℝ, max 0 (min x ℓ) ∈ Set.Icc 0 ℓ := fun x =>
    ⟨le_max_left _ _, max_le hℓ (min_le_right _ _)⟩
  choose τ hτ hφτ using fun x : ℝ => hsurj _ (hclamp x)
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab.le
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab.le
  refine ⟨fun x => G (τ x), ?_, fun x => hGe _, fun x => ?_, fun x hx => ?_, fun t ht => ?_,
    hsurj⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, Real.dist_eq]
    have h := key (τ y) (hτ y) (τ x) (hτ x)
    rw [hφτ, hφτ] at h
    have h2 := abs_max_min_sub_max_min_le ℓ x y
    have h3 : ((1 / 8 : NNReal) : ℝ) = 1 / 8 := by norm_num
    rw [h3]
    linarith
  · have h := key a ha (τ x) (hτ x)
    rw [hφτ, hφa, hGa, sub_zero, sub_zero, abs_of_nonneg (hclamp x).1] at h
    have := (hclamp x).2
    linarith
  · by_contra hx'
    refine hx ?_
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx'
    rcases hx' with h0 | h1
    · have hc : max 0 (min x ℓ) = 0 := max_eq_left ((min_le_left _ _).trans h0)
      have h := key a ha (τ x) (hτ x)
      rw [hφτ, hc, hφa, hGa, sub_zero, sub_zero, abs_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
    · have hc : max 0 (min x ℓ) = ℓ := by rw [min_eq_right h1, max_eq_right hℓ]
      have h := key b hb (τ x) (hτ x)
      rw [hφτ, hc, hφb, hGb, sub_zero, sub_self, abs_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
  · have h0 : 0 ≤ φ t := by
      have h := hmono a ha t ht ht.1
      rw [hφa, sub_zero] at h
      exact le_trans (mul_nonneg hc₀.le (sub_nonneg.2 ht.1)) h
    have h1 : φ t ≤ ℓ := by
      have h := hmono t ht b hb ht.2
      rw [hφb] at h
      have := mul_nonneg hc₀.le (sub_nonneg.2 ht.2)
      linarith
    have hc : max 0 (min (φ t) ℓ) = φ t := by rw [min_eq_left h1, max_eq_right h0]
    have h := key t ht (τ (φ t)) (hτ (φ t))
    rw [hφτ, hc, sub_self, abs_zero, mul_zero] at h
    have h2 : G (τ (φ t)) = G t := sub_eq_zero.1 (norm_le_zero_iff.1 h)
    change γ t = γ a + φ t • e + G (τ (φ t))
    rw [h2]
    change γ t = γ a + φ t • e + (γ t - γ a - φ t • e)
    abel

end Knot
