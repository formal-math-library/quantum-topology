/-
Small translations and shears of the plane near the origin, as isotopies.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Small affine motions near the origin

Small translations followed by small shears along the second axis, depending on time, are near
the origin the stages of an isotopy supported in the unit ball.

## Main results

* `DefectTQFT.FRS.exists_straightenPlane`.
-/

open Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **Small translations and shears near the origin.** -/
theorem exists_straightenPlane :
    ∃ r μ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < μ ∧ ∀ (G : ℝ → ℝ × ℝ) (E : ℝ → ℝ),
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ E → G 0 = 0 → E 0 = 0 → (∀ t, ‖G t‖ ≤ μ) → (∀ t, |E t| ≤ μ) →
      ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
        ψ.support = Metric.closedBall 0 1 ∧
        (∀ t y, ‖y‖ < r →
          ψ.toFun t y = y + (-G t + (0, E t * (y.1 - (G t).1)))) ∧
        ∀ t y, G t = 0 → E t = 0 → ψ.toFun t y = y := by
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (n := (1 : ℕ∞)) (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set μ := min 1 (1 / (2 * (3 * C + 1)))
  have hμ : 0 < μ := lt_min one_pos (by positivity)
  have hμC : μ * (3 * C + 1) ≤ 1 / 2 := by
    calc μ * (3 * C + 1) ≤ 1 / (2 * (3 * C + 1)) * (3 * C + 1) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  refine ⟨1 / 2, μ, by norm_num, by norm_num, hμ, fun G E hG hE hG0 hE0 hGb hEb => ?_⟩
  set v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t y => -G t + (0, E t * (y.1 - (G t).1))
  set g : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => φ p.2 • v p.1 p.2
  have hg : ContDiff ℝ ∞ g :=
    (φ.contDiff.comp contDiff_snd).smul ((hG.comp contDiff_fst).neg.add
      (contDiff_const.prodMk ((hE.comp contDiff_fst).mul
        ((contDiff_fst.comp contDiff_snd).sub (contDiff_fst.comp (hG.comp contDiff_fst))))))
  have hout : ∀ t, ∀ y ∉ Metric.closedBall (0 : ℝ × ℝ) 1, g (t, y) = 0 := fun t y hy => by
    have h : φ y = 0 := φ.zero_of_le_dist (show (1 : ℝ) ≤ dist y 0 from (not_le.1 hy).le)
    simp [g, h]
  have hsmall : ∀ t y, ‖fderiv ℝ (fun y => g (t, y)) y‖ ≤ 1 / 2 := fun t y => by
    by_cases hy : y ∈ Metric.closedBall (0 : ℝ × ℝ) 1
    · rw [mem_closedBall_zero_iff] at hy
      have hv : HasFDerivAt (v t)
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (E t • ContinuousLinearMap.fst ℝ ℝ ℝ)) y := by
        have h2 : HasFDerivAt (fun y : ℝ × ℝ => E t * (y.1 - (G t).1))
            (E t • ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
          (hasFDerivAt_fst.sub_const _).const_mul _
        exact ((hasFDerivAt_const (0 : ℝ) y).prodMk h2).const_add (-G t)
      have hd : HasFDerivAt (fun y => g (t, y)) _ y :=
        ((φ.contDiff (n := (1 : ℕ∞))).differentiable (by simp) y).hasFDerivAt.smul hv
      rw [hd.fderiv]
      have hvb : ‖v t y‖ ≤ 3 * μ := by
        have h1 : |y.1 - (G t).1| ≤ 2 := by
          have a1 := (norm_fst_le y).trans hy
          have a2 := (norm_fst_le (G t)).trans ((hGb t).trans (min_le_left _ _))
          rw [Real.norm_eq_abs] at a1 a2
          linarith [abs_sub y.1 (G t).1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
        have h2 : ‖((0, E t * (y.1 - (G t).1)) : ℝ × ℝ)‖ ≤ μ * 2 := by
          rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hEb t) h1 (abs_nonneg _) hμ.le
        linarith [hGb t]
      have hvd : ‖(0 : ℝ × ℝ →L[ℝ] ℝ).prod (E t • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ μ := by
        refine ContinuousLinearMap.opNorm_le_bound _ hμ.le fun w => ?_
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
        simp only [zero_apply, norm_zero, smul_apply,
          ContinuousLinearMap.coe_fst', smul_eq_mul]
        rw [max_eq_right (norm_nonneg _), norm_mul]
        exact mul_le_mul (hEb t) (norm_fst_le w) (norm_nonneg _) hμ.le
      refine (norm_add_le _ _).trans ?_
      have e1 : ‖φ y • (0 : ℝ × ℝ →L[ℝ] ℝ).prod (E t • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤
          1 * μ := by
        refine (norm_smul_le _ _).trans (mul_le_mul ?_ hvd (norm_nonneg _) zero_le_one)
        rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
        exact φ.le_one
      have e2 : ‖(fderiv ℝ φ y).smulRight (v t y)‖ ≤ C * (3 * μ) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hC y) hvb (norm_nonneg _) hC0
      linarith [mul_comm μ (3 * C + 1)]
    · have h0 : (fun y => g (t, y)) =ᶠ[𝓝 y] fun _ => 0 :=
        eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz =>
          hout t z hz
      rw [h0.fderiv_eq, fderiv_fun_const]
      simp
  obtain ⟨ψ, hψs, hψ⟩ := Clasper.SupportedIsotopy.exists_ofDisplacement hg
    (isCompact_closedBall (0 : ℝ × ℝ) 1) (fun y => by simp [g, v, hG0, hE0]) hout hsmall
  refine ⟨ψ, hψs, fun t y hy => ?_, fun t y h1 h2 => by simp [hψ, g, v, h1, h2]⟩
  rw [hψ]
  simp only [g]
  rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.le), one_smul]

end DefectTQFT.FRS

end
