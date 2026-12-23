import Canon.Lemmas.Analysis.WeylSystem.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weyl systems are strongly continuous

The operators of a Weyl system are continuous along lines. On a finite-dimensional space they are
strongly continuous in all variables together.

## Main results

* `WeylSystem.continuous_apply_sum`: continuity in the coefficients of a linear combination.
* `WeylSystem.continuous_apply`: continuity on a finite-dimensional space.
-/

namespace WeylSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ω : LinearMap.BilinForm ℝ E}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : E → H →L[ℂ] H}

/-- A Weyl system is jointly strongly continuous along a finite family of vectors. -/
theorem continuous_apply_sum (hW : WeylSystem ω W) {κ : Type*} (s : Finset κ) (b : κ → E)
    (x : H) : Continuous fun c : κ → ℝ => W (∑ i ∈ s, c i • b i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hmul : ∀ c : κ → ℝ, W (c i • b i + ∑ j ∈ s, c j • b j) x =
        Complex.exp ((c i * (∑ j ∈ s, c j * ω (b i) (b j)) / 2 : ℝ) * Complex.I) •
          W (c i • b i) (W (∑ j ∈ s, c j • b j) x) := fun c => by
      have hform : ω (c i • b i) (∑ j ∈ s, c j • b j) =
          c i * ∑ j ∈ s, c j * ω (b i) (b j) := by
        simp [Finset.mul_sum, mul_left_comm]
      have h := DFunLike.congr_fun (hW.map_mul (c i • b i) (∑ j ∈ s, c j • b j)) x
      simp only [mul_apply_eq_comp, smul_apply, hform] at h
      rw [h, smul_smul, ← Complex.exp_add]
      push_cast
      ring_nf
      simp
    simp_rw [hmul]
    refine Continuous.smul (by fun_prop) (continuous_iff_continuousAt.2 fun c₀ => ?_)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Continuous fun c : κ → ℝ => W (c i • b i) (W (∑ j ∈ s, c₀ j • b j) x) :=
      (hW.continuous (b i) _).comp (continuous_apply i)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun c => ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (ih.tendsto c₀)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (h1.tendsto c₀))))
    calc ‖W (c i • b i) (W (∑ j ∈ s, c j • b j) x) -
          W (c₀ i • b i) (W (∑ j ∈ s, c₀ j • b j) x)‖
        = ‖W (c i • b i) (W (∑ j ∈ s, c j • b j) x - W (∑ j ∈ s, c₀ j • b j) x) +
            (W (c i • b i) (W (∑ j ∈ s, c₀ j • b j) x) -
              W (c₀ i • b i) (W (∑ j ∈ s, c₀ j • b j) x))‖ := by
          rw [_root_.map_sub, sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by rw [hW.norm_map])

/-- A Weyl system on a finite-dimensional space is strongly continuous. -/
theorem continuous_apply [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (hW : WeylSystem ω W) (x : H) :
    Continuous fun u => W u x := by
  let b := Module.finBasis ℝ E
  have h := (continuous_apply_sum hW Finset.univ b x).comp
    b.equivFun.toContinuousLinearEquiv.continuous
  refine h.congr fun u => ?_
  simp

end WeylSystem
