/-
Discs leaving positive framed circles preserve the orientation.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Orientation of discs with collars

Thickened discs each leaving a positive framed circle, however often turned, preserve the
orientation: near the rim they are the rim model of the circle, and their domain is connected.

## Main results

* `DiscEmbedding.PlumbedDiscs.preservesOrientation_of_hasCollar`.
-/

open Set Metric Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  {ι : Type*}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- **Discs on positive circles are positive.** -/
theorem PlumbedDiscs.preservesOrientation_of_hasCollar (hdim : finrank ℝ EM = 4)
    (D : PlumbedDiscs J M ι) (C : ι → ℂ × ℂ → M) (hC : ∀ i, IsTube J circlePeriods (C i))
    (hpos : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C i ∘ collarSwap) 0)
    (hcollar : ∀ i, ∃ j, D.HasCollar i (turnCircle j (C i))) :
    D.PreservesOrientation ν o := by
  intro i p hp
  obtain ⟨j, δ, hδ, hD⟩ := hcollar i
  have h1 : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨by simp, mem_ball_self D.radius_pos⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) D.radius)).isPreconnected
    (fun q hq => ((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le
      (by simp)) (D.bijective_mfderiv i) h1 ?_ hp
  refine ((hC i).preservesAt_rimModel hdim (j := j) (ε := 3 * δ) (by positivity) o (hpos i)
    one_ne_zero).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ z : ℂ × ℂ in 𝓝 ((1 : ℂ), (0 : ℂ)), |1 - ‖z.1‖| < min δ 1 ∧ ‖z.2‖ < δ :=
    (((continuous_const.sub continuous_fst.norm).abs).tendsto' _ 0 (by simp)
      |>.eventually_lt_const (lt_min hδ one_pos)).and
      ((continuous_snd.norm.tendsto' _ 0 (by simp)).eventually_lt_const hδ)
  filter_upwards [hev] with z hz
  obtain ⟨hz1, hz2⟩ := hz
  set q : ℂ × ℂ := (⟨Complex.arg z.1 / (2 * Real.pi), 1 - ‖z.1‖⟩, z.2)
  have hq : rimExp q = z := by
    refine Prod.ext ?_ rfl
    show ((1 - (1 - ‖z.1‖) : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (Complex.arg z.1 / (2 * Real.pi)) : ℝ) * Complex.I) = z.1
    rw [sub_sub_cancel, show 2 * Real.pi * (Complex.arg z.1 / (2 * Real.pi)) = Complex.arg z.1 by
      field_simp, Complex.norm_mul_exp_arg_mul_I]
  have hle := le_abs_self (1 - ‖z.1‖)
  have h : D.toFun i z = rimModel j (3 * δ) (C i) z := by
    conv_lhs => rw [← hq]
    conv_rhs => rw [← hq]
    rw [(hC i).rimModel_of_le j (by positivity)
      (show q.1.im ≤ 3 * δ / 3 by show 1 - ‖z.1‖ ≤ _; linarith [min_le_left δ 1])
      (show 1 - ‖z.1‖ < 1 by linarith [min_le_right δ 1])]
    exact hD _ _ _ (hz1.trans_le (min_le_left _ _)) hz2
  exact h.symm

end DiscEmbedding
