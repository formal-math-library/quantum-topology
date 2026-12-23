/-
Exponential decay of bounded solutions, and semilinear equations as linear ones.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Weak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGrowth

/-!
# Decay of solutions

Let `v` be a bounded solution of `v' + D v + B(t) v = 0`, where `D` is a diagonal operator and the
bounded operators `B(t)` tend to `B₀`.  If no eigenvalue of `D + B₀` is imaginary, then `v` decays
exponentially.  A term of higher order in a semilinear equation is the value of such an operator,
which has rank one and depends continuously on the solution.

## Main results

* `SemilinearFlow.exists_isBigO_exp`: the decay.
* `SemilinearFlow.exists_continuousAt_apply_self`: terms of higher order as operators.
-/

open Asymptotics Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **Bounded solutions decay exponentially**, if no eigenvalue of the limit is imaginary and the
right side vanishes late. -/
theorem exists_isBigO_exp [CompleteSpace H] (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : ℝ → H →L[ℝ] H} {B₀ : H →L[ℝ] H} (hB : Continuous B) (hB₀ : Tendsto B atTop (𝓝 B₀))
    (h : ∀ ω, ¬ IsEigenvalueAt b lam B₀ 0 ω) {f v : ℝ → H} (hf : Continuous f)
    (hf₀ : ∀ᶠ t in atTop, f t = 0) (hv : Continuous v) (hv₁ : v =O[atTop] fun _ => (1 : ℝ))
    (hs : IsSolution b lam (fun t => f t - B t (v t)) v) :
    ∃ δ > 0, v =O[atTop] fun t => Real.exp (-δ * t) := by
  have := countable_of_eigenvalues hfin
  obtain ⟨γ, hγ, h1⟩ := exists_forall_not_isEigenvalueAt (b := b) hfin B₀
  obtain ⟨c, hc, h2⟩ := exists_isClear hfin (isCompact_Icc (a := -γ) (b := γ)) fun m hm ω => by
    obtain rfl | h3 := eq_or_ne m 0
    · exact h ω
    · exact h1 m ω h3 (abs_le.2 hm)
  refine ⟨γ / 2, half_pos hγ, isBigO_exp_atTop (i := Finsupp.linearCombination ℝ b)
    (A := Finsupp.linearCombination ℝ fun k => lam k • b k) (e := fun k => Finsupp.single k 1)
    (μ := 0) (by simp) (by simp) hc h2 (isWeak_iff_isSolution.2 hs) hf hv hB hB₀
    (.of_bound 0 (hf₀.mono fun t ht => by simp [ht])) (by simpa using hv₁) (by linarith)
    (by linarith)⟩

/-- **Terms of higher order as operators.**  A term `r` with `r v = o(v)` is the value at `v` of an
operator which depends continuously on `v`, wherever `r` is continuous, and vanishes at zero. -/
theorem exists_continuousAt_apply_self {r : H → H} (hr : r =o[𝓝 0] fun v => v) :
    ∃ E : H → H →L[ℝ] H, (∀ v, E v v = r v) ∧ E 0 = 0 ∧
      ∀ v, ContinuousAt r v → ContinuousAt E v := by
  have h0 : r 0 = 0 := hr.isBigO.eq_zero_imp.self_of_nhds rfl
  refine ⟨fun v => (‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).smulRight (r v), fun v => ?_, by simp,
    fun v hv => ?_⟩
  · obtain rfl | hv := eq_or_ne v 0
    · simp [h0]
    · simp [smul_smul, hv]
  · obtain rfl | h := eq_or_ne v 0
    · rw [ContinuousAt, map_zero, norm_zero, zero_pow two_ne_zero, inv_zero, zero_smul,
        ← isLittleO_one_iff ℝ]
      refine .of_bound fun c hc => ?_
      filter_upwards [hr.bound hc] with v hv
      rw [norm_smul, norm_inv, norm_pow, norm_norm, ContinuousLinearMap.norm_smulRight_apply,
        innerSL_apply_norm, norm_one, mul_one]
      obtain rfl | h := eq_or_ne v 0
      · simpa using hc.le
      · rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [norm_pos_iff.2 h]
    · have h1 : ContinuousAt
          (fun v => ContinuousLinearMap.smulRightL ℝ H H (innerSL ℝ v) (r v)) v :=
        (ContinuousAt.comp (ContinuousLinearMap.smulRightL ℝ H H).continuous.continuousAt
          (innerSL ℝ).continuous.continuousAt).clm_apply hv
      exact ((continuousAt_id.norm.pow 2).inv₀ (by simpa using h)).smul h1

end SemilinearFlow
