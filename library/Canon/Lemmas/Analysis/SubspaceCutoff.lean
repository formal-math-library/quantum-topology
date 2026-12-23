import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A smooth cut-off function near coordinate subspaces

For a family of sets of coordinates there is a smooth function which vanishes where, for one set of
the family, the coordinates outside this set have a small sum, and which is one where none of these
sums is small.  Where it is not constant it depends only on these sums.

## Main results

* `exists_contDiff_subspaceCutoff`: the function.
-/

open Set Filter Topology
open scoped ContDiff

/-- **A smooth cut-off function near coordinate subspaces.**  It vanishes where the sum of the
coordinates outside a set of the family `B` is at most `δ`, it is one where all these sums are at
least `2 * δ`, and its derivative vanishes in the directions that do not change the sums which are
at most `2 * δ`. -/
theorem exists_contDiff_subspaceCutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (Finset ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ψ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ y, Ψ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, ∀ s ∈ B, ∑ v ∈ sᶜ, y v ≤ δ → Ψ y = 0) ∧
      (∀ y, (∀ s ∈ B, 2 * δ ≤ ∑ v ∈ sᶜ, y v) → Ψ y = 1) ∧
      ∀ y c, (∀ s ∈ B, (∀ v ∈ sᶜ, c v = 0) ∨ 2 * δ < ∑ v ∈ sᶜ, y v) → fderiv ℝ Ψ y c = 0 := by
  classical
  let θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ) / δ)
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hθ0 : ∀ t ≤ δ, θ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hθ1 : ∀ t, 2 * δ ≤ t → θ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
  let Ψ : (ι → ℝ) → ℝ := fun y => ∏ s ∈ Finset.univ.filter (· ∈ B), θ (∑ v ∈ sᶜ, y v)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_prod fun s _ =>
    hθ.comp (ContDiff.sum fun v _ => contDiff_apply ℝ ℝ v)
  refine ⟨Ψ, hΨ, fun y => ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) fun _ _ =>
      Real.smoothTransition.le_one _⟩, fun y s hs h => ?_, fun y h => ?_, fun y c h => ?_⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩) (hθ0 _ h)
  · exact Finset.prod_eq_one fun s hs => hθ1 _ (h s (Finset.mem_filter.1 hs).2)
  · have hev : ∀ᶠ a in 𝓝 (0 : ℝ), Ψ (y + a • c) = Ψ y := by
      have : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ s ∈ Finset.univ.filter (· ∈ B),
          θ (∑ v ∈ sᶜ, (y + a • c) v) = θ (∑ v ∈ sᶜ, y v) :=
        (eventually_all_finset _).2 fun s hs => by
          rcases h s (Finset.mem_filter.1 hs).2 with h0 | h0
          · exact Eventually.of_forall fun a => congrArg θ (Finset.sum_congr rfl fun v hv => by
              simp [h0 v hv])
          · have hc : Continuous fun a : ℝ => ∑ v ∈ sᶜ, (y + a • c) v := by fun_prop
            filter_upwards [(hc.tendsto 0).eventually_const_lt (by simpa using h0)] with a ha
            rw [hθ1 _ ha.le, hθ1 _ h0.le]
      exact this.mono fun a ha => Finset.prod_congr rfl ha
    have h1 : HasDerivAt (fun a : ℝ => Ψ (y + a • c)) (fderiv ℝ Ψ y c) 0 := by
      have h2 : HasDerivAt (fun a : ℝ => y + a • c) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add y
      exact ((hΨ.differentiable (by simp)) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (Ψ y)).congr_of_eventuallyEq hev)
