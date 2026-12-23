/-
Finitely many paths on a surface pushed off one point of a chart.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths pushed off a point

Finitely many paths can be changed inside the domain of one chart of a surface, by homotopies rel
ends, so as to miss a common point of it: near the centre of the chart they are replaced by
differentiable curves, which do not fill a disc.  So the shadows of a knot can be kept away from
the point at which a diagram is stabilised.

## Main results

* `FloerAnalysis.BP.exists_point_forall_homotopic`.
-/

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S]

/-- Paths with ends off a chart are homotopic, by moves inside the chart, to paths which miss one
point of it. -/
theorem exists_point_forall_homotopic [T2Space S] {ι : Type*} [Finite ι]
    (ψ : OpenPartialHomeomorph S ℂ) (hψ : closedBall (0 : ℂ) 1 ⊆ ψ.target) (σ : ι → ℝ → S)
    (hσ : ∀ i, Continuous (σ i)) (h0 : ∀ i, σ i 0 ∉ ψ.source) (h1 : ∀ i, σ i 1 ∉ ψ.source) :
    ∃ q ∈ ψ.source, ∀ i, ∃ H : ℝ × ℝ → S, Continuous H ∧ (∀ s, H (s, 1) = σ i s) ∧
      (∀ t, H (0, t) = σ i 0) ∧ (∀ t, H (1, t) = σ i 1) ∧
      (∀ p, H p = σ i p.1 ∨ H p ∈ ψ.source) ∧ ∀ s, H (s, 0) ≠ q := by
  classical
  set C := ψ.symm '' closedBall (0 : ℂ) 1
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hψ)).isClosed
  have hCs : C ⊆ ψ.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact ψ.map_target (hψ hp)
  have hfar : ∀ x ∈ ψ.source, x ∉ C → 1 < ‖ψ x‖ := fun x hx hxC => not_le.1 fun hle =>
    hxC ⟨ψ x, mem_closedBall_zero_iff.2 hle, ψ.left_inv hx⟩
  -- the coordinate cut off near the edge of the unit disc
  set ν : S → ℂ := fun x =>
    if x ∈ ψ.source then (max 0 (min 1 (8 - 8 * ‖ψ x‖))) • ψ x else 0 with hν
  have hνc : Continuous ν := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ ψ.source
    · have hc : ContinuousAt (fun y => (max 0 (min 1 (8 - 8 * ‖ψ y‖))) • ψ y) x :=
        ((continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_norm)))).continuousAt.comp
            (ψ.continuousAt hx)).smul (ψ.continuousAt hx)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact if_pos hy
    · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (hCs h)] with y hy
      by_cases hys : y ∈ ψ.source
      · rw [hν]
        simp only [if_pos hys]
        rw [max_eq_left ((min_le_right _ _).trans (by linarith [hfar y hys hy])), zero_smul]
      · exact if_neg hys
  choose g hg happrox _ using fun i => (hνc.comp (hσ i)).exists_contDiff_approx (1 : ℕ∞)
    (ε := fun _ => (1 / 8 : ℝ)) continuous_const fun _ => by norm_num
  have hdense : Dense (⋃ i, range (g i))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    have : Countable ι := Finite.to_countable
    rw [dimH_iUnion, Complex.finrank_real_complex]
    refine lt_of_le_of_lt (iSup_le fun i => (hg i).dimH_range_le) ?_
    rw [Module.finrank_self]
    norm_num
  obtain ⟨w, hwg, hw⟩ := hdense.exists_mem_open isOpen_ball
    ⟨0, mem_ball_self (show (0 : ℝ) < 1 / 4 by norm_num)⟩
  rw [mem_ball_zero_iff] at hw
  have hwt : w ∈ ψ.target := hψ (mem_closedBall_zero_iff.2 (by linarith))
  refine ⟨ψ.symm w, ψ.map_target hwt, fun i => ?_⟩
  -- the weight of the change
  set L : S → ℝ := fun x => max 0 (min 1 (3 - 4 * ‖ψ x‖)) with hL
  set m : ℝ → ℝ := fun t => max 0 (min 1 (1 - t)) with hm
  set Z : ℝ × ℝ → ℂ := fun p =>
    ψ (σ i p.1) + (m p.2 * L (σ i p.1)) • (g i p.1 - ψ (σ i p.1)) with hZ
  set H : ℝ × ℝ → S := fun p => if σ i p.1 ∈ ψ.source then ψ.symm (Z p) else σ i p.1 with hH
  have hm01 : ∀ t, 0 ≤ m t ∧ m t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hL01 : ∀ x, 0 ≤ L x ∧ L x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hzero : ∀ x, 3 / 4 ≤ ‖ψ x‖ → L x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hnear : ∀ s, σ i s ∈ ψ.source → ‖ψ (σ i s)‖ < 3 / 4 →
      ‖g i s - ψ (σ i s)‖ < 1 / 8 := fun s hs hlt => by
    have h := happrox i s
    rw [Function.comp_apply, dist_eq_norm, hν] at h
    simp only [if_pos hs] at h
    rwa [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul] at h
  have htgt : ∀ p : ℝ × ℝ, σ i p.1 ∈ ψ.source → Z p ∈ ψ.target := fun p hp => by
    rcases le_or_gt (3 / 4) ‖ψ (σ i p.1)‖ with h | h
    · simpa [hZ, hzero _ h] using ψ.map_source hp
    · refine hψ (mem_closedBall_zero_iff.2 ?_)
      have hk : ‖(m p.2 * L (σ i p.1)) • (g i p.1 - ψ (σ i p.1))‖ ≤ 1 / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hm01 _).1 (hL01 _).1)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hm01 _).2 (hL01 _).1
          (hL01 _).2)).trans (hnear _ hp h).le
      exact (norm_add_le _ _).trans (by linarith)
  have hfix : ∀ p : ℝ × ℝ, (σ i p.1 ∈ ψ.source → m p.2 * L (σ i p.1) = 0) → H p = σ i p.1 :=
    fun p hp => by
      by_cases hs : σ i p.1 ∈ ψ.source
      · simp only [hH, if_pos hs, hZ, hp hs, zero_smul, add_zero, ψ.left_inv hs]
      · simp only [hH, if_neg hs]
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hs : σ i p.1 ∈ ψ.source
    · have hx : ContinuousAt (fun p : ℝ × ℝ => ψ (σ i p.1)) p :=
        ContinuousAt.comp (f := fun p : ℝ × ℝ => σ i p.1) (ψ.continuousAt hs)
          ((hσ i).continuousAt.comp continuous_fst.continuousAt)
      have hLc : ContinuousAt (fun p : ℝ × ℝ => L (σ i p.1)) p :=
        (continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_norm)))).continuousAt.comp hx
      have hmc : Continuous m := by fun_prop
      have hg' : ContinuousAt (fun p : ℝ × ℝ => g i p.1) p :=
        (hg i).continuous.continuousAt.comp continuous_fst.continuousAt
      have hZc : ContinuousAt Z p :=
        hx.add (((hmc.continuousAt.comp continuous_snd.continuousAt).mul hLc).smul (hg'.sub hx))
      refine (ContinuousAt.comp (f := Z)
        (ψ.continuousAt_symm (htgt p hs)) hZc).congr_of_eventuallyEq ?_
      filter_upwards [((hσ i).comp continuous_fst).continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds hs)] with y hy
      exact if_pos hy
    · refine ((hσ i).continuousAt.comp continuous_fst.continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [((hσ i).comp continuous_fst).continuousAt.preimage_mem_nhds
        (hC.isOpen_compl.mem_nhds fun h => hs (hCs h))] with y hy
      exact hfix y fun hys => by rw [hzero _ (by linarith [hfar _ hys hy]), mul_zero]
  refine ⟨H, hHc, fun s => hfix (s, 1) fun _ => by simp [hm], fun t => hfix (0, t)
    fun h => absurd h (h0 i), fun t => hfix (1, t) fun h => absurd h (h1 i), fun p => ?_,
    fun s hq => ?_⟩
  · by_cases hs : σ i p.1 ∈ ψ.source
    · right
      simp only [hH, if_pos hs]
      exact ψ.map_target (htgt p hs)
    · left
      simp only [hH, if_neg hs]
  · by_cases hs : σ i s ∈ ψ.source
    · simp only [hH, if_pos hs] at hq
      have hZw : Z (s, 0) = w := by
        rw [← ψ.right_inv (htgt (s, 0) hs), hq, ψ.right_inv hwt]
      have hm0 : m 0 = 1 := by norm_num [hm]
      simp only [hZ, hm0, one_mul] at hZw
      rcases le_or_gt ‖ψ (σ i s)‖ (1 / 2) with h | h
      · rw [show L (σ i s) = 1 by
          simp only [hL]; rw [min_eq_left (by linarith), max_eq_right zero_le_one], one_smul,
          add_sub_cancel] at hZw
        exact hwg (mem_iUnion.2 ⟨i, s, hZw⟩)
      · rcases le_or_gt (3 / 4) ‖ψ (σ i s)‖ with h' | h'
        · rw [hzero _ h', zero_smul, add_zero] at hZw
          rw [hZw] at h
          linarith
        · have hk : ‖L (σ i s) • (g i s - ψ (σ i s))‖ ≤ 1 / 8 := by
            rw [norm_smul, Real.norm_of_nonneg (hL01 _).1]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hL01 _).2).trans (hnear s hs h').le
          have hd : ‖ψ (σ i s)‖ - ‖L (σ i s) • (g i s - ψ (σ i s))‖ ≤
              ‖ψ (σ i s) + L (σ i s) • (g i s - ψ (σ i s))‖ := norm_sub_le_norm_add _ _
          rw [hZw] at hd
          linarith
    · simp only [hH, if_neg hs] at hq
      exact hs (hq ▸ ψ.map_target hwt)

end FloerAnalysis.BP

end
