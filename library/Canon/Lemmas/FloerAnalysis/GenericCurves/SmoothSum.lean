/-
Countably many functions with compact support in one smooth family.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countably many bumps in one smooth family

Countably many smooth functions of the plane with compact support, multiplied by small weights, are
the directions of one smooth family of functions with parameters in a Hilbert space.

## Main result

* `FloerAnalysis.GenericCurves.exists_smooth_family`
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- All derivatives up to some order of a smooth function with compact support are bounded. -/
private theorem exists_norm_iteratedFDeriv_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℂ → G} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ M := by
  choose C hC using fun k : ℕ => (hg.continuous_iteratedFDeriv
    (m := k) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv k)
  refine ⟨∑ k ∈ Finset.range (n + 1), |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _,
    fun k hk z => (hC k z).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- **Countably many bumps in one smooth family.** -/
theorem exists_smooth_family {ι F : Type*} [Countable ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {b : ι → ℂ → F} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hc : ∀ i, HasCompactSupport (b i)) {η : ℝ} (hη : 0 < η) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃ Λ : ℂ → lp (fun _ : ι => ℝ) 2 →L[ℝ] F, ContDiff ℝ ∞ Λ ∧
      (∀ z c, HasSum (fun i => (w i * c i) • b i z) (Λ z c)) ∧
      ∀ z, ‖Λ z‖ ≤ η ∧ ‖fderiv ℝ Λ z‖ ≤ η := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat ι
  let T (i : ι) : F →L[ℝ] lp (fun _ : ι => ℝ) 2 →L[ℝ] F :=
    ContinuousLinearMap.smulRightL ℝ _ F (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i)
  let g (i : ι) (z : ℂ) : lp (fun _ : ι => ℝ) 2 →L[ℝ] F := T i (b i z)
  have hg (i) : ContDiff ℝ ∞ (g i) := (T i).contDiff.comp (hb i)
  choose M hM0 hM using fun i => exists_norm_iteratedFDeriv_le (hg i)
    ((hc i).comp_left (map_zero (T i))) (n i + 1)
  let u (i : ι) : ℝ := η / 2 / 2 ^ n i
  have hu0 (i) : 0 < u i := by positivity
  have hu : Summable u := (summable_geometric_two' η).comp_injective hn
  have hu1 : ∑' i, u i ≤ η := by
    exact (tsum_comp_le_tsum_of_inj (summable_geometric_two' η) (fun k => by positivity)
      hn).trans_eq (tsum_geometric_two' η)
  let w (i : ι) : ℝ := u i / (M i + 1)
  have hw (i) : 0 < w i := div_pos (hu0 i) (by linarith [hM0 i])
  have h1 (i : ι) (k : ℕ) (hk : k ≤ n i + 1) (z : ℂ) :
      ‖iteratedFDeriv ℝ k (fun z => w i • g i z) z‖ ≤ u i := by
    have h2 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := w i) (i := k) (x := z)
      ((hg i).of_le (by exact_mod_cast le_top)).contDiffAt
    refine (congrArg norm h2).trans_le ?_
    rw [norm_smul, Real.norm_of_nonneg (hw i).le, div_mul_eq_mul_div, div_le_iff₀
      (by linarith [hM0 i])]
    exact mul_le_mul_of_nonneg_left ((hM i k hk z).trans (by linarith)) (hu0 i).le
  have h2 (i) : ContDiff ℝ ∞ fun z => w i • g i z := (hg i).const_smul (w i)
  have h3 (i z) : ‖w i • g i z‖ ≤ u i := by simpa using h1 i 0 (Nat.zero_le _) z
  have h4 (i z) : ‖fderiv ℝ (fun z => w i • g i z) z‖ ≤ u i := by
    simpa [norm_iteratedFDeriv_one] using h1 i 1 (by omega) z
  have h5 (z) : Summable fun i => w i • g i z := .of_norm_bounded hu fun i => h3 i z
  refine ⟨w, hw, fun z => ∑' i, w i • g i z, contDiff_tsum_of_eventually h2 (fun _ _ => hu)
    fun k _ => ?_, fun z c => ?_, fun z => ⟨?_, ?_⟩⟩
  · refine eventually_cofinite.2 (((finite_lt_nat k).preimage hn.injOn).subset fun i hi => ?_)
    exact not_le.1 fun h => hi (h1 i k (h.trans (Nat.le_succ _)))
  · have h6 (i) : (w i * c i) • b i z = ContinuousLinearMap.apply ℝ F c (w i • g i z) :=
      mul_smul _ _ _
    simp only [h6]
    exact (h5 z).hasSum.mapL (ContinuousLinearMap.apply ℝ F c)
  · exact (tsum_of_norm_bounded hu.hasSum fun i => h3 i z).trans hu1
  · rw [fderiv_tsum_apply hu (fun i => (h2 i).differentiable (by simp)) h4 (h5 0)]
    exact (tsum_of_norm_bounded (f := fun i => fderiv ℝ (fun z => w i • g i z) z) hu.hasSum
      fun i => h4 i z).trans hu1

end FloerAnalysis.GenericCurves
