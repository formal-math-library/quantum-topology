/-
Solutions which stay near each other near a hyperbolic point approach each other.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Reversal
import Canon.Lemmas.Analysis.SemilinearFlow.SmallTerms

/-!
# Solutions which approach each other

Let `z` solve the equation `z' + D z + f(e(t), z) = 0`, where `e` and `z` have limits and the limit
operator of the linearised equation is hyperbolic.  Another solution which stays near `z` approaches
it exponentially.

## Main results

* `SemilinearFlow.exists_isBigO_sub_of_near`: the late end.
* `SemilinearFlow.exists_isBigO_sub_of_near_atBot`: the early end.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsEigenvalueAt countable_of_eigenvalues exists_isClear)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- **Solutions which stay near each other** late approach each other. -/
theorem exists_isBigO_sub_of_near (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {f : E × H → H} {p : E × H} (hf : ContDiffAt ℝ 1 f p)
    (hE : ∀ τ, ¬ IsEigenvalueAt b lam (fderiv ℝ f p ∘L .inr ℝ E H) 0 τ) :
    ∃ r > 0, ∃ δ > 0, ∀ {e : ℝ → E} {g g' z z' : ℝ → H}, Continuous g → Continuous g' →
      Continuous z → Continuous z' → IsSolution b lam g z → IsSolution b lam g' z' →
      Tendsto (fun t => (e t, z t)) atTop (𝓝 p) →
      (∀ᶠ t in atTop, g' t - g t = f (e t, z t) - f (e t, z' t)) →
      (∀ᶠ t in atTop, ‖z' t - z t‖ ≤ r) →
        (fun t => z' t - z t) =O[atTop] fun t => Real.exp (-δ * t) := by
  have := countable_of_eigenvalues hfin
  obtain ⟨c, hc, h1⟩ := exists_isClear hfin (isCompact_singleton (x := (0 : ℝ))) fun m hm τ => by
    rw [Set.mem_singleton_iff.1 hm]
    exact hE τ
  have h2 := h1 0 rfl
  rw [zero_smul, sub_zero] at h2
  obtain ⟨η, hη, δ, hδ, h3⟩ := exists_isBigO_of_norm_le h2 hc
  obtain ⟨S, hS, h4⟩ := (hf.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := ⟨η, hη.le⟩) (.inr hη)
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨r / 3, by positivity, δ, hδ, fun {e g g' z z'} hg hg' hz hz' hs hs' hp hgf hzr => ?_⟩
  refine h3 (f := fun t => g' t - g t + (fderiv ℝ f p ∘L .inr ℝ E H) (z' t - z t)) (by fun_prop)
    (by fun_prop) ?_ ?_ (.of_bound (r / 3) (hzr.mono fun t ht => by simpa using ht))
  · convert hs'.sub hs using 1
    · funext t
      simp
    · rfl
  · filter_upwards [hgf, hzr, hp.eventually (Metric.ball_mem_nhds p (by positivity : 0 < r / 3))]
      with t h5 h6 h7
    have h8 : (e t, z' t) ∈ Metric.ball p r := by
      refine Metric.mem_ball.2 ((dist_triangle _ (e t, z t) _).trans_lt ?_)
      have h9 : dist (e t, z' t) (e t, z t) ≤ r / 3 := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact h6
      linarith [Metric.mem_ball.1 h7]
    have h9 := h4 _ (hrS h8) _ (hrS (Metric.ball_subset_ball (by linarith) h7))
    have h10 : ((e t, z' t) - (e t, z t) : E × H) = (0, z' t - z t) := by simp
    rw [h10, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h9
    rw [h5, ← norm_neg]
    refine le_of_eq_of_le (congrArg norm ?_) h9
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    abel

/-- **Solutions which stay near each other** early have approached each other from there. -/
theorem exists_isBigO_sub_of_near_atBot (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {f : E × H → H} {p : E × H} (hf : ContDiffAt ℝ 1 f p)
    (hE : ∀ τ, ¬ IsEigenvalueAt b lam (fderiv ℝ f p ∘L .inr ℝ E H) 0 τ) :
    ∃ r > 0, ∃ δ > 0, ∀ {e : ℝ → E} {g g' z z' : ℝ → H}, Continuous g → Continuous g' →
      Continuous z → Continuous z' → IsSolution b lam g z → IsSolution b lam g' z' →
      Tendsto (fun t => (e t, z t)) atBot (𝓝 p) →
      (∀ᶠ t in atBot, g' t - g t = f (e t, z t) - f (e t, z' t)) →
      (∀ᶠ t in atBot, ‖z' t - z t‖ ≤ r) →
        (fun t => z' t - z t) =O[atBot] fun t => Real.exp (δ * t) := by
  obtain ⟨r, hr, δ, hδ, h⟩ := exists_isBigO_sub_of_near (lam := -lam) (b := b) (f := -f) (p := p)
    (by simpa using hfin) hf.neg fun τ h1 => hE (-τ) (by
      have h2 := isEigenvalueAt_reverse h1
      rw [neg_neg, neg_zero, fderiv_neg, ContinuousLinearMap.neg_comp, neg_neg] at h2
      exact h2)
  refine ⟨r, hr, δ, hδ, fun {e g g' z z'} hg hg' hz hz' hs hs' hp hgf hzr => ?_⟩
  have h1 := h (e := fun t => e (-t)) (hg.comp continuous_neg).neg (hg'.comp continuous_neg).neg
    (hz.comp continuous_neg) (hz'.comp continuous_neg) (isSolution_reverse hs)
    (isSolution_reverse hs') (hp.comp tendsto_neg_atTop_atBot)
    ((tendsto_neg_atTop_atBot.eventually hgf).mono fun t ht => by
      simp only [Function.comp_apply, Pi.neg_apply]
      rw [← neg_sub', ht]
      abel) (tendsto_neg_atTop_atBot.eventually hzr)
  simpa [Function.comp_def] using h1.comp_tendsto tendsto_neg_atBot_atTop

end SemilinearFlow
