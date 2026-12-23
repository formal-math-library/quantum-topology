/-
The chord of a short arc points along the velocity of the arc.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The direction of a chord

Let `γ` be a differentiable curve in an inner product space whose velocity, on an interval
around `[a, b]`, differs from the velocity `γ' a` by at most a twentieth of a lower bound `m`
of `‖γ' a‖`.  Then the chord `γ b - γ a` is not zero, and along its direction `e` the velocity
has a component at least `4 m / 5`, while its component orthogonal to `e` is at most `m / 10`.

* `Knot.exists_chord_direction`: the direction and the length of the chord, with the estimates.
* `norm_sub_real_inner_smul_le`: the component orthogonal to a unit vector is the shortest
  difference from its multiples.
-/

/-- For a unit vector `e`, the vector `d - ⟪d, e⟫ • e` is the shortest of the vectors
`d - c • e` with `c` real. -/
theorem norm_sub_real_inner_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (d : E) (c : ℝ) : ‖d - inner ℝ d e • e‖ ≤ ‖d - c • e‖ := by
  have key : ∀ s : ℝ, ‖d - s • e‖ ^ 2 = ‖d‖ ^ 2 - 2 * s * inner ℝ d e + s ^ 2 := by
    intro s
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [key, key]
  nlinarith [sq_nonneg (c - inner ℝ d e)]

namespace Knot

/-- Let `γ : ℝ → E` be differentiable, `a < b`, `w ≥ 0`, `0 < m ≤ ‖γ' a‖`, and let
`‖γ' t - γ' a‖ ≤ m / 20` for `a - w ≤ t ≤ b + w`.  Then `γ b = γ a + ℓ • e` for a unit vector
`e` and a length `ℓ` with `0 < ℓ ≤ (b - a) (‖γ' a‖ + m / 20)`, and for `a - w ≤ t ≤ b + w` the
velocity satisfies `4 m / 5 ≤ ⟪γ' t, e⟫` and `‖γ' t - ⟪γ' t, e⟫ • e‖ ≤ m / 10`. -/
theorem exists_chord_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} (hγ : Differentiable ℝ γ) {a b w m : ℝ} (hab : a < b) (hw : 0 ≤ w) (hm : 0 < m)
    (hma : m ≤ ‖deriv γ a‖)
    (hosc : ∀ t ∈ Set.Icc (a - w) (b + w), ‖deriv γ t - deriv γ a‖ ≤ m / 20) :
    ∃ (e : E) (ℓ : ℝ), ‖e‖ = 1 ∧ 0 < ℓ ∧ γ b = γ a + ℓ • e ∧
      ℓ ≤ (b - a) * (‖deriv γ a‖ + m / 20) ∧
      (∀ t ∈ Set.Icc (a - w) (b + w), 4 / 5 * m ≤ inner ℝ (deriv γ t) e) ∧
      ∀ t ∈ Set.Icc (a - w) (b + w), ‖deriv γ t - inner ℝ (deriv γ t) e • e‖ ≤ m / 10 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨g, hg⟩ : ∃ g, g = deriv γ a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = γ b - γ a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c - (b - a) • g := ⟨_, rfl⟩
  rw [← hg] at hma hosc ⊢
  have hcr : c = (b - a) • g + r := by rw [hr]; abel
  -- the chord is `(b - a) • g` up to a small remainder
  have hrn : ‖r‖ ≤ m / 20 * (b - a) := by
    have hd : ∀ t, HasDerivAt (fun t => γ t - t • g) (deriv γ t - g) t := fun t => by
      have h := (hγ t).hasDerivAt.sub ((hasDerivAt_id t).smul_const g)
      rw [one_smul] at h
      exact h
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc a b)
      (fun t _ => (hd t).differentiableAt)
      (fun t ht => by
        rw [(hd t).deriv]
        exact hosc t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (convex_Icc a b) (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    have e1 : (γ b - b • g) - (γ a - a • g) = r := by
      rw [hr, hc, sub_smul]; abel
    rw [e1, Real.norm_eq_abs, abs_of_pos hba] at h
    exact h
  have hGn : ‖(b - a) • g‖ = (b - a) * ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hba]
  have hl_lower : (b - a) * (‖g‖ - m / 20) ≤ ‖c‖ := by
    have h := norm_sub_le c r
    rw [hr, sub_sub_cancel, hGn, ← hr] at h
    linarith
  have hl_upper : ‖c‖ ≤ (b - a) * (‖g‖ + m / 20) := by
    have h := norm_add_le ((b - a) • g) r
    rw [← hcr, hGn] at h
    linarith
  have hl_pos : 0 < ‖c‖ := lt_of_lt_of_le (mul_pos hba (by linarith)) hl_lower
  have he : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl_pos.ne']
  refine ⟨‖c‖⁻¹ • c, ‖c‖, he, hl_pos, ?_, hl_upper, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul, hc]
    abel
  · intro t ht
    have hd := hosc t ht
    have hdn : ‖deriv γ t‖ ≤ ‖g‖ + m / 20 := by
      have h := norm_add_le g (deriv γ t - g)
      rw [add_sub_cancel] at h
      linarith
    have h1 : ‖g‖ ^ 2 - m / 20 * ‖g‖ ≤ inner ℝ (deriv γ t) g := by
      have h := real_inner_le_norm (g - deriv γ t) g
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev] at h
      nlinarith [norm_nonneg g]
    have h2 : -((‖g‖ + m / 20) * (m / 20 * (b - a))) ≤ inner ℝ (deriv γ t) r := by
      have h := real_inner_le_norm (-deriv γ t) r
      rw [inner_neg_left, norm_neg] at h
      have h3 : ‖deriv γ t‖ * ‖r‖ ≤ (‖g‖ + m / 20) * (m / 20 * (b - a)) :=
        mul_le_mul hdn hrn (norm_nonneg _) (by positivity)
      linarith
    have h4 : inner ℝ (deriv γ t) c = (b - a) * inner ℝ (deriv γ t) g + inner ℝ (deriv γ t) r := by
      rw [hcr, inner_add_right, inner_smul_right]
    rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hl_pos, h4]
    have h5 : 4 / 5 * m * ‖c‖ ≤ 4 / 5 * m * ((b - a) * (‖g‖ + m / 20)) :=
      mul_le_mul_of_nonneg_left hl_upper (by positivity)
    have h6 : (b - a) * (‖g‖ ^ 2 - m / 20 * ‖g‖) ≤ (b - a) * inner ℝ (deriv γ t) g :=
      mul_le_mul_of_nonneg_left h1 hba.le
    have h7 : 0 ≤ (b - a) * (‖g‖ * (‖g‖ - m) + m * (‖g‖ - m) / 10 + 23 / 400 * m ^ 2) := by
      have : 0 ≤ ‖g‖ - m := by linarith
      positivity
    nlinarith
  · intro t ht
    refine (norm_sub_real_inner_smul_le he _ (‖c‖ / (b - a))).trans ?_
    have h1 : deriv γ t - (‖c‖ / (b - a)) • ‖c‖⁻¹ • c = (deriv γ t - g) - (b - a)⁻¹ • r := by
      rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hl_pos.ne', one_div, hr, smul_sub,
        smul_smul, inv_mul_cancel₀ hba.ne', one_smul]
      abel
    have h2 : ‖(b - a)⁻¹ • r‖ ≤ m / 20 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hba, inv_mul_le_iff₀ hba]
      linarith
    rw [h1]
    linarith [norm_sub_le (deriv γ t - g) ((b - a)⁻¹ • r), hosc t ht]

end Knot
