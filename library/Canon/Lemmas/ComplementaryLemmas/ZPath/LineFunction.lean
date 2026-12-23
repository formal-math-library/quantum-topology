import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Morse functions on the line

At a point of the line the index is `1` if the second derivative is negative, else it is `0`. A
function does not increase along a path that runs against its derivative.
-/

open Set Bundle Manifold

namespace ComplementaryLemmas.ZPath

variable {g g' : ℝ → ℝ} {x c : ℝ}

/-- The second derivative of a function on the line, as a bilinear form. -/
theorem secondDerivInChart_line (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' c x)
    (u v : ℝ) : secondDerivInChart 𝓘(ℝ) g x u v = c * u * v := by
  have h1 : fderiv ℝ g = fun y ↦ g' y • (1 : ℝ →L[ℝ] ℝ) := by
    funext y
    rw [(hg y).hasFDerivAt.fderiv]
    ext
    simp
  have h2 : secondDerivInChart 𝓘(ℝ) g x = fderiv ℝ (fderiv ℝ g) x := by
    simp [secondDerivInChart, chartAt_self_eq]
  rw [h2, h1, (hg'.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]
  simp
  ring

/-- The index is `0` where the second derivative is not negative. -/
theorem morseIndex_eq_zero (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' c x)
    (hc : 0 ≤ c) : morseIndex 𝓘(ℝ) g x = 0 := by
  refine Nat.le_zero.1 (csSup_le' ?_)
  rintro n ⟨V, rfl, hV⟩
  have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv ↦ by
    by_contra hne
    have h := hV v hv hne
    rw [secondDerivInChart_line hg hg'] at h
    nlinarith [mul_self_nonneg v]
  rw [this, finrank_bot]

/-- The index is `1` where the second derivative is negative. -/
theorem morseIndex_eq_one (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : HasDerivAt g' c x)
    (hc : c < 0) : morseIndex 𝓘(ℝ) g x = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨⊤, by simp, fun v _ hv ↦ ?_⟩, ?_⟩
  · rw [secondDerivInChart_line hg hg']
    nlinarith [mul_self_pos.2 hv]
  · rintro n ⟨V, rfl, -⟩
    exact V.finrank_le.trans_eq (Module.finrank_self ℝ)

/-- A function does not increase along a path that runs against its derivative. -/
theorem le_of_hasDerivAt_neg (hg : ∀ y, HasDerivAt g (g' y) y) {α : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ C : ℝ, 0 < C ∧ HasDerivAt α (-(C * g' (α t))) t) :
    g (α b) ≤ g (α a) := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun y ↦ (hg y).continuousAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hc.comp_continuousOn hα) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab <;>
    obtain ⟨C, hC, h⟩ := hd t (interior_Icc (a := a) ▸ ht)
  · exact ((hg _).comp t h).differentiableAt.differentiableWithinAt
  · rw [((hg _).comp t h).deriv]
    nlinarith [mul_nonneg hC.le (sq_nonneg (g' (α t)))]

end ComplementaryLemmas.ZPath
