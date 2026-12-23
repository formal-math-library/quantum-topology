import Canon.Topology.Stratified.Whitney
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Limits of subspaces for the gap

Whitney's condition speaks of limits of tangent planes for the distance `Submodule.gap`. This file
shows that such limits can be read off from convergent sequences of vectors, and that the subspaces
of a finite-dimensional space form a sequentially compact set.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.mem_of_tendsto_gap`: a limit of vectors of the planes lies in
  the limit plane.
* `ComplementaryLemmas.NormallyNonsingular.exists_tendsto_of_tendsto_gap`: each vector of the limit plane
  is a limit of vectors of the planes.
* `ComplementaryLemmas.NormallyNonsingular.exists_subseq_tendsto_gap`: each sequence of planes has a
  convergent subsequence.
-/

open Set Filter Topology Metric

namespace ComplementaryLemmas.NormallyNonsingular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit ball of a subspace is not empty. -/
theorem ball_nonempty (V : Submodule ℝ E) : ((V : Set E) ∩ closedBall 0 1).Nonempty :=
  ⟨0, V.zero_mem, mem_closedBall_self zero_le_one⟩

/-- The unit balls of two subspaces have finite Hausdorff distance. -/
theorem hausdorffEDist_ball_ne_top (V W : Submodule ℝ E) :
    hausdorffEDist ((V : Set E) ∩ closedBall 0 1) ((W : Set E) ∩ closedBall 0 1) ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded (ball_nonempty V) (ball_nonempty W)
    (isBounded_closedBall.subset inter_subset_right)
    (isBounded_closedBall.subset inter_subset_right)

/-- A vector of a subspace, scaled into the unit ball. -/
theorem smul_mem_ball {V : Submodule ℝ E} {v : E} (hv : v ∈ V) :
    (‖v‖ + 1)⁻¹ • v ∈ (V : Set E) ∩ closedBall 0 1 := by
  have h : (0 : ℝ) < ‖v‖ + 1 := by positivity
  refine ⟨V.smul_mem _ hv, ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
    inv_mul_le_iff₀ h]
  linarith

/-- Each vector of the limit of a sequence of subspaces is a limit of vectors of these. -/
theorem exists_tendsto_of_tendsto_gap {V : ℕ → Submodule ℝ E} {τ : Submodule ℝ E}
    (h : Tendsto (fun n => (V n).gap τ) atTop (𝓝 0)) {v : E} (hv : v ∈ τ) :
    ∃ w : ℕ → E, (∀ n, w n ∈ V n) ∧ Tendsto w atTop (𝓝 v) := by
  have hc : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hd : ∀ n, ∃ z ∈ (V n : Set E) ∩ closedBall 0 1,
      dist z ((‖v‖ + 1)⁻¹ • v) < (V n).gap τ + 1 / ((n : ℝ) + 1) := fun n =>
    exists_dist_lt_of_hausdorffDist_lt' (smul_mem_ball hv)
      (lt_add_of_pos_right _ (by positivity)) (hausdorffEDist_ball_ne_top _ _)
  choose z hz hzd using hd
  have hlim : Tendsto z atTop (𝓝 ((‖v‖ + 1)⁻¹ • v)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hzd n).le) ?_
    have := h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  refine ⟨fun n => (‖v‖ + 1) • z n, fun n => (V n).smul_mem _ (hz n).1, ?_⟩
  have := hlim.const_smul (‖v‖ + 1)
  rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this

/-- A limit of vectors of a convergent sequence of subspaces lies in the limit, if this is
closed. -/
theorem mem_of_tendsto_gap {V : ℕ → Submodule ℝ E} {τ : Submodule ℝ E}
    (hτ : IsClosed (τ : Set E)) (h : Tendsto (fun n => (V n).gap τ) atTop (𝓝 0)) {w : ℕ → E}
    (hw : ∀ n, w n ∈ V n) {v : E} (hv : Tendsto w atTop (𝓝 v)) : v ∈ τ := by
  have hd : ∀ n, ∃ z ∈ (τ : Set E) ∩ closedBall 0 1,
      dist ((‖w n‖ + 1)⁻¹ • w n) z < (V n).gap τ + 1 / ((n : ℝ) + 1) := fun n =>
    exists_dist_lt_of_hausdorffDist_lt (smul_mem_ball (hw n))
      (lt_add_of_pos_right _ (by positivity)) (hausdorffEDist_ball_ne_top _ _)
  choose z hz hzd using hd
  have h1 : Tendsto (fun n => (‖w n‖ + 1)⁻¹ • w n) atTop (𝓝 ((‖v‖ + 1)⁻¹ • v)) :=
    ((hv.norm.add_const 1).inv₀ (by positivity)).smul hv
  have h2 : Tendsto (fun n => dist ((‖w n‖ + 1)⁻¹ • w n) (z n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hzd n).le) ?_
    have := h.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  have h3 : (‖v‖ + 1)⁻¹ • v ∈ (τ : Set E) :=
    hτ.mem_of_tendsto ((tendsto_iff_of_dist h2).1 h1) (Eventually.of_forall fun n => (hz n).1)
  have := τ.smul_mem (‖v‖ + 1) h3
  rwa [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at this

/-- Each sequence of subspaces of a finite-dimensional space has a subsequence that converges for
the gap. -/
theorem exists_subseq_tendsto_gap [FiniteDimensional ℝ E] (V : ℕ → Submodule ℝ E) :
    ∃ (τ : Submodule ℝ E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (V (φ n)).gap τ) atTop (𝓝 0) := by
  have hprop : ProperSpace E := FiniteDimensional.proper_real E
  let K (n : ℕ) : TopologicalSpace.NonemptyCompacts (closedBall (0 : E) 1) :=
    { carrier := Subtype.val ⁻¹' (V n : Set E)
      isCompact' := ((V n).closed_of_finiteDimensional.preimage continuous_subtype_val).isCompact
      nonempty' := ⟨⟨0, mem_closedBall_self zero_le_one⟩, (V n).zero_mem⟩ }
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq K
  have hdist : ∀ n, dist (K n) L = hausdorffDist ((V n : Set E) ∩ closedBall 0 1)
      (Subtype.val '' (L : Set (closedBall (0 : E) 1))) := fun n => by
    rw [NonemptyCompacts.dist_eq, ← hausdorffDist_image isometry_subtype_coe]
    congr 1
    exact Subtype.image_preimage_coe _ _ |>.trans (inter_comm _ _)
  have hne : ∀ n, hausdorffEDist ((V n : Set E) ∩ closedBall 0 1)
      (Subtype.val '' (L : Set (closedBall (0 : E) 1))) ≠ ⊤ := fun n =>
    hausdorffEDist_ne_top_of_nonempty_of_bounded (ball_nonempty _) (L.nonempty.image _)
      (isBounded_closedBall.subset inter_subset_right)
      (isBounded_closedBall.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  have hlim : Tendsto (fun n => hausdorffDist ((V (φ n) : Set E) ∩ closedBall 0 1)
      (Subtype.val '' (L : Set (closedBall (0 : E) 1)))) atTop (𝓝 0) := by
    exact (tendsto_iff_dist_tendsto_zero.1 hL).congr fun n => hdist (φ n)
  -- the vectors that are limits of vectors of the subspaces
  let τ : Submodule ℝ E :=
    { carrier := {v | ∃ w : ℕ → E, (∀ n, w n ∈ V (φ n)) ∧ Tendsto w atTop (𝓝 v)}
      zero_mem' := ⟨fun _ => 0, fun n => (V (φ n)).zero_mem, tendsto_const_nhds⟩
      add_mem' := by
        rintro v v' ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
        exact ⟨fun n => w n + w' n, fun n => (V (φ n)).add_mem (hw n) (hw' n), hv.add hv'⟩
      smul_mem' := by
        rintro c v ⟨w, hw, hv⟩
        exact ⟨fun n => c • w n, fun n => (V (φ n)).smul_mem c (hw n), hv.const_smul c⟩ }
  have hLcl : IsClosed (Subtype.val '' (L : Set (closedBall (0 : E) 1))) :=
    (L.isCompact.image continuous_subtype_val).isClosed
  have hτ : (τ : Set E) ∩ closedBall 0 1 = Subtype.val '' (L : Set (closedBall (0 : E) 1)) := by
    apply Subset.antisymm
    · rintro v ⟨⟨w, hw, hv⟩, hv1⟩
      -- scale the vectors into the unit ball
      let u (n : ℕ) : E := (max 1 ‖w n‖)⁻¹ • w n
      have hu : ∀ n, u n ∈ (V (φ n) : Set E) ∩ closedBall 0 1 := fun n => by
        have h0 : (0 : ℝ) < max 1 ‖w n‖ := lt_max_of_lt_left one_pos
        refine ⟨(V (φ n)).smul_mem _ (hw n), ?_⟩
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
          inv_mul_le_iff₀ h0, mul_one]
        exact le_max_right _ _
      have hulim : Tendsto u atTop (𝓝 v) := by
        have h1 : Tendsto (fun n => max 1 ‖w n‖) atTop (𝓝 (max 1 ‖v‖)) :=
          tendsto_const_nhds.max hv.norm
        have h2 : max 1 ‖v‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 hv1)
        rw [h2] at h1
        have := (h1.inv₀ one_ne_zero).smul hv
        rwa [inv_one, one_smul] at this
      rw [← hLcl.closure_eq, mem_closure_iff_infDist_zero (L.nonempty.image _)]
      refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist v (u n) +
        hausdorffDist ((V (φ n) : Set E) ∩ closedBall 0 1)
          (Subtype.val '' (L : Set (closedBall (0 : E) 1)))) ?_ fun n => ?_) infDist_nonneg
      · have := (tendsto_iff_dist_tendsto_zero.1 hulim).add hlim
        simpa only [dist_comm, add_zero] using this
      · rw [add_comm]
        exact infDist_le_infDist_add_dist.trans
          (add_le_add (infDist_le_hausdorffDist_of_mem (hu n) (hne _)) le_rfl)
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, v.2⟩
      have hd : ∀ n, ∃ z ∈ (V (φ n) : Set E) ∩ closedBall 0 1, dist z v.1 <
          hausdorffDist ((V (φ n) : Set E) ∩ closedBall 0 1)
            (Subtype.val '' (L : Set (closedBall (0 : E) 1))) + 1 / ((n : ℝ) + 1) := fun n =>
        exists_dist_lt_of_hausdorffDist_lt' (mem_image_of_mem _ hv)
          (lt_add_of_pos_right _ (by positivity)) (hne _)
      choose z hz hzd using hd
      refine ⟨z, fun n => (hz n).1, ?_⟩
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hzd n).le) ?_
      have := hlim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [add_zero] at this
  refine ⟨τ, φ, hφ, ?_⟩
  simpa only [Submodule.gap, hτ] using hlim

end ComplementaryLemmas.NormallyNonsingular
