/-
A curve that is close in `C¹` to the axis crosses a transverse arc once.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Windows of a transverse arc

In band coordinates an arc has a height `g` and a position `σ`, and a curve of the band is the
graph of a function `h`.  If the arc crosses the axis once in a window of parameters, and there
transversally, then it crosses each graph that is `C¹`-small enough exactly once in the window,
and transversally.  So the crossings with the nearby curves of the surgery triangle correspond to
those with the meridian and the longitude.

## Main result

* `FloerAnalysis.Surgery.exists_small_existsUnique_zero`.
-/

open Set

namespace FloerAnalysis.Surgery

/-- **One crossing in the window.**  Let `g` have non-zero continuous derivative on `[a, b]` and a
zero inside.  There is `ε > 0` such that for every `h` with `|h|` and `|h'|` at most `ε` along `σ`
the equation `g θ = h (σ θ)` has exactly one solution in `[a, b]`; it lies inside, and there the
derivative of the difference is not zero. -/
theorem exists_small_existsUnique_zero {g g' σ σ' : ℝ → ℝ} {a b p : ℝ} (hp : p ∈ Ioo a b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Icc a b))
    (hne : ∀ x ∈ Icc a b, g' x ≠ 0) (hgp : g p = 0)
    (hσ : ∀ x ∈ Icc a b, HasDerivAt σ (σ' x) x) (hσ' : ContinuousOn σ' (Icc a b)) :
    ∃ ε > 0, ∀ h : ℝ → ℝ, (∀ x ∈ Icc a b, DifferentiableAt ℝ h (σ x)) →
      (∀ x ∈ Icc a b, |h (σ x)| ≤ ε ∧ |deriv h (σ x)| ≤ ε) →
      ∃ θ ∈ Ioo a b, g θ = h (σ θ) ∧ g' θ - deriv h (σ θ) * σ' θ ≠ 0 ∧
        ∀ θ' ∈ Icc a b, g θ' = h (σ θ') → θ' = θ := by
  have hab : a ≤ b := (hp.1.trans hp.2).le
  obtain ⟨m, hm, hmg⟩ := isCompact_Icc.exists_forall_le' hg'.abs
    fun x hx => abs_pos.2 (hne x hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ'
  have hgc : ContinuousOn g (Icc a b) := HasDerivAt.continuousOn hg
  -- `g` has opposite signs at the two ends
  have hsign : g a * g b < 0 := by
    obtain ⟨ξ, hξ, eξ⟩ := exists_hasDerivAt_eq_slope g g' hp.1
      (hgc.mono (Icc_subset_Icc_right hp.2.le))
      fun x hx => hg x ⟨hx.1.le, hx.2.le.trans hp.2.le⟩
    obtain ⟨ζ, hζ, eζ⟩ := exists_hasDerivAt_eq_slope g g' hp.2
      (hgc.mono (Icc_subset_Icc_left hp.1.le))
      fun x hx => hg x ⟨hp.1.le.trans hx.1.le, hx.2.le⟩
    have hξ' : ξ ∈ Icc a b := ⟨hξ.1.le, hξ.2.le.trans hp.2.le⟩
    have hζ' : ζ ∈ Icc a b := ⟨hp.1.le.trans hζ.1.le, hζ.2.le⟩
    have hpos : 0 < g' ξ * g' ζ := by
      rcases lt_trichotomy (g' ξ * g' ζ) 0 with h | h | h
      · exfalso
        have h0 : (0 : ℝ) ∈ uIcc (g' ξ) (g' ζ) := by
          rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_uIcc_of_ge h2.le h1.le
          · exact mem_uIcc_of_le h1.le h2.le
        have hsub : uIcc ξ ζ ⊆ Icc a b := uIcc_subset_Icc hξ' hζ'
        obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (hg'.mono hsub) h0
        exact hne x (hsub hx) hx0
      · exact absurd h (mul_ne_zero (hne ξ hξ') (hne ζ hζ'))
      · exact h
    rw [eq_div_iff (sub_ne_zero.2 hp.1.ne'), hgp] at eξ
    rw [eq_div_iff (sub_ne_zero.2 hp.2.ne'), hgp] at eζ
    have h1 : 0 < (p - a) * (b - p) := mul_pos (sub_pos.2 hp.1) (sub_pos.2 hp.2)
    have h2 : g a * g b = -((g' ξ * g' ζ) * ((p - a) * (b - p))) := by
      linear_combination g b * eξ + (g' ξ * (p - a)) * eζ
    rw [h2]
    exact neg_neg_of_pos (mul_pos hpos h1)
  have hga : 0 < |g a| := abs_pos.2 (left_ne_zero_of_mul hsign.ne)
  have hgb : 0 < |g b| := abs_pos.2 (right_ne_zero_of_mul hsign.ne)
  refine ⟨min (min (|g a| / 2) (|g b| / 2)) (m / (2 * (|C| + 1))),
    lt_min (lt_min (half_pos hga) (half_pos hgb)) (by positivity), fun h hd hsmall => ?_⟩
  have hk : ∀ x ∈ Icc a b,
      HasDerivAt (fun x => g x - h (σ x)) (g' x - deriv h (σ x) * σ' x) x := fun x hx =>
    (hg x hx).sub ((hd x hx).hasDerivAt.comp x (hσ x hx))
  have hk0 : ∀ x ∈ Icc a b, g' x - deriv h (σ x) * σ' x ≠ 0 := by
    intro x hx h0
    have h1 := (hsmall x hx).2.trans (min_le_right _ _)
    have h2 : |σ' x| ≤ |C| + 1 := by
      have := hC x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self C]
    have h3 : |g' x| ≤ m / (2 * (|C| + 1)) * (|C| + 1) := by
      rw [sub_eq_zero.1 h0, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 : m / (2 * (|C| + 1)) * (|C| + 1) = m / 2 := by field_simp
    linarith [hmg x hx]
  have hkc : ContinuousOn (fun x => g x - h (σ x)) (Icc a b) := HasDerivAt.continuousOn hk
  have ha := abs_le.1 ((hsmall a ⟨le_rfl, hab⟩).1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hb := abs_le.1 ((hsmall b ⟨hab, le_rfl⟩).1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h0 : (0 : ℝ) ∈ uIoo (g a - h (σ a)) (g b - h (σ b)) := by
    rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1] at ha
      rw [abs_of_neg h2] at hb
      rw [uIoo_of_ge (by linarith)]
      constructor <;> linarith
    · rw [abs_of_neg h1] at ha
      rw [abs_of_pos h2] at hb
      rw [uIoo_of_le (by linarith)]
      constructor <;> linarith
  obtain ⟨θ, hθ, hθ0⟩ : ∃ θ ∈ Ioo a b, g θ - h (σ θ) = 0 := by
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_uIcc (uIcc_of_le hab ▸ hkc)
      (Ioo_subset_Icc_self h0)
    rw [uIcc_of_le hab] at hθ
    refine ⟨θ, ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, hθ0⟩ <;> rintro rfl <;> dsimp only at hθ0 <;>
      rw [hθ0] at h0
    · exact left_notMem_uIoo h0
    · exact right_notMem_uIoo h0
  have hθ' := Ioo_subset_Icc_self hθ
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → g x - h (σ x) = g y - h (σ y) → False := by
    intro x hx y hy hlt e
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hlt (hkc.mono (Icc_subset_Icc hx.1 hy.2)) e
      fun z hz => hk z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    exact hk0 z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz0
  refine ⟨θ, hθ, sub_eq_zero.1 hθ0, hk0 θ hθ', fun x hx e => ?_⟩
  rcases lt_trichotomy x θ with hlt | heq | hlt
  · exact (key x hx θ hθ' hlt ((sub_eq_zero.2 e).trans hθ0.symm)).elim
  · exact heq
  · exact (key θ hθ' x hx hlt (hθ0.trans (sub_eq_zero.2 e).symm)).elim

end FloerAnalysis.Surgery
