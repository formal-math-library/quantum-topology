/-
Smooth maps on the closed disc extend to the plane.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extension from the closed disc

## Main result

* `ContDiffOn.exists_contDiff_eqOn_closedBall`: a smooth map on the closed unit disc extends to a
  smooth map of the plane.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

/-- A smooth map on the closed unit disc is the restriction of a smooth map of the plane. -/
theorem ContDiffOn.exists_contDiff_eqOn_closedBall {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ℂ → E}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ e : ℂ → E, ContDiff ℝ ∞ e ∧ EqOn e f (closedBall 0 1) := by
  obtain ⟨e, he, heq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, ℂ))
    (C := closedBall (0 : ℂ) 1) isClosed_closedBall (f := f) (by
      intro z hz
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq1
      · exact ⟨ball 0 1, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt), f,
          contMDiffOn_iff_contDiffOn.2 (hf.mono ball_subset_closedBall), fun _ _ => rfl⟩
      · obtain ⟨g', O', hO', hzO', hg', hgf'⟩ :=
          SeeleyExtension.exists_contDiffOn_extension_of_regular (ρ := fun y : ℂ => 1 - ‖y‖ ^ 2)
            isOpen_univ (mem_univ z) (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn (v := z)
            (by
              rw [((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1).fderiv]
              simp [heq1])
            (f := f) univ_mem (hf.mono (t := univ ∩ {y : ℂ | 0 ≤ 1 - ‖y‖ ^ 2}) fun y hy =>
              mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg y)).1 (sub_nonneg.1 hy.2)))
        exact ⟨O', hO'.mem_nhds hzO', g', contMDiffOn_iff_contDiffOn.2 hg', fun y hy =>
          hgf' y hy.1 (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg y)).2
            (mem_closedBall_zero_iff.1 hy.2)))⟩)
  exact ⟨e, he.contDiff, heq⟩
