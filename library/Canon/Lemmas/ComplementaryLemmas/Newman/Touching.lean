/-
Balls that touch the frontier of an open set, and averages of points of a ball.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Touching balls, averages and the inversion

## Main results

* `ComplementaryLemmas.Newman.exists_touching_ball`: a ball about a point of an open set `O` that lies in
  `O` and touches its frontier.
* `ComplementaryLemmas.Newman.eq_of_sum_smul_eq`: a weighted average of points of a round ball that lies on
  its sphere is equal to the points of positive weight.
* `ComplementaryLemmas.Newman.isOpenEmbedding_inversion_comp`: the inversion after an open embedding that
  avoids its centre is an open embedding.
-/

open Function Metric Set Topology
open EuclideanGeometry (inversion)

namespace ComplementaryLemmas.Newman

/-- **A touching ball.**  Let `j` be an open embedding of a connected space `X` into a
finite-dimensional space, and `O` a non-empty open subset of `X` other than `X`.  There are a point
`c` of `O` and a point `w` of the frontier of `O` such that all the points of `X` that are closer to
`c` than `w` lie in `O`. -/
theorem exists_touching_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {j : X → E}
    (hj : IsOpenEmbedding j) {O : Set X} (hO : IsOpen O) (hne : O.Nonempty) (hO' : O ≠ univ) :
    ∃ c ∈ O, ∃ w, w ∉ O ∧ w ∈ closure O ∧ ∀ x, dist (j x) (j c) < dist (j w) (j c) → x ∈ O := by
  obtain ⟨z, hz, hzO⟩ := nonempty_frontier_iff.2 ⟨hne, hO'⟩
  rw [hO.interior_eq] at hzO
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (hj.isOpen_range.mem_nhds (mem_range_self z))
  obtain ⟨c, hcz, hc⟩ := mem_closure_iff_nhds.1 hz (j ⁻¹' ball (j z) (δ / 2))
    (hj.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ)))
  have hcz : dist (j c) (j z) < δ / 2 := hcz
  -- the points of the ball outside of `O`
  have hA : IsCompact (closedBall (j z) δ \ j '' O) :=
    (isCompact_closedBall _ _).diff (hj.isOpenMap O hO)
  have hzA : j z ∈ closedBall (j z) δ \ j '' O :=
    ⟨mem_closedBall_self hδ.le, fun ⟨x, hx, hxz⟩ => hzO (hj.injective hxz ▸ hx)⟩
  obtain ⟨w', ⟨hw', hwO⟩, hmin⟩ := hA.exists_isMinOn ⟨_, hzA⟩
    (f := fun e => dist e (j c)) (by fun_prop)
  obtain ⟨w, rfl⟩ := hball hw'
  have hwO : w ∉ O := fun h => hwO (mem_image_of_mem j h)
  have hwc : dist (j w) (j c) < δ / 2 := lt_of_le_of_lt (hmin hzA) (by
    change dist (j z) (j c) < δ / 2
    rwa [dist_comm])
  have hin : ∀ e, dist e (j c) < dist (j w) (j c) → e ∈ j '' O := fun e he => by
    by_contra h
    refine (not_le.2 he) (hmin ⟨mem_closedBall.2 ?_, h⟩)
    linarith [dist_triangle e (j c) (j z)]
  refine ⟨c, hc, w, hwO, ?_, fun x hx => ?_⟩
  · have hr : dist (j w) (j c) ≠ 0 := fun h => hwO (hj.injective (dist_eq_zero.1 h) ▸ hc)
    rw [hj.isInducing.closure_eq_preimage_closure_image]
    have h1 : j w ∈ closure (ball (j c) (dist (j w) (j c))) := by
      rw [closure_ball _ hr]
      exact mem_closedBall.2 le_rfl
    exact closure_mono (fun e he => hin e he) h1
  · obtain ⟨y, hy, hyx⟩ := hin (j x) hx
    exact hj.injective hyx ▸ hy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Averages on the sphere.**  If a weighted average of points of a closed round ball lies on the
sphere, then it is equal to each point of positive weight. -/
theorem eq_of_sum_smul_eq {ι : Type*} {s : Finset ι} {a : ι → ℝ} {v : ι → V} {c b : V} {r : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1) (hv : ∀ i ∈ s, dist (v i) c ≤ r)
    (hb : dist b c = r) (hab : ∑ i ∈ s, a i • v i = b) {i : ι} (hi : i ∈ s) (hai : 0 < a i) :
    v i = b := by
  have hr : ‖b - c‖ = r := by rw [← dist_eq_norm, hb]
  have hle : ∀ i ∈ s, inner ℝ (v i - c) (b - c) ≤ r ^ 2 := fun i hi => by
    have h1 := real_inner_le_norm (v i - c) (b - c)
    have h2 := hv i hi
    rw [dist_eq_norm] at h2
    rw [hr] at h1
    nlinarith [norm_nonneg (b - c)]
  have h0 : ∑ i ∈ s, a i * (r ^ 2 - inner ℝ (v i - c) (b - c)) = 0 := by
    have h1 : ∑ i ∈ s, a i * inner ℝ (v i - c) (b - c) = r ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => (real_inner_smul_left (v i - c) (b - c) (a i)).symm,
        ← sum_inner, Finset.sum_congr rfl fun i _ => smul_sub (a i) (v i) c,
        Finset.sum_sub_distrib, hab, ← Finset.sum_smul, hsum, one_smul, real_inner_self_eq_norm_sq,
        hr]
    rw [Finset.sum_congr rfl fun i _ => mul_sub (a i) (r ^ 2) _, Finset.sum_sub_distrib, h1,
      ← Finset.sum_mul, hsum, one_mul, sub_self]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (ha i hi) (sub_nonneg.2 (hle i hi))).1 h0 i hi
  have h2 : inner ℝ (v i - c) (b - c) = r ^ 2 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact (hai.ne' h).elim
    · linarith
  have h3 : ‖(v i - c) - (b - c)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h2, hr]
    have h4 := hv i hi
    rw [dist_eq_norm] at h4
    nlinarith [norm_nonneg (v i - c)]
  have h4 : ‖(v i - c) - (b - c)‖ = 0 := by
    have := sq_nonneg ‖(v i - c) - (b - c)‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 this)
  rw [sub_sub_sub_cancel_right, norm_eq_zero, sub_eq_zero] at h4
  exact h4

/-- **The inversion after an open embedding.** -/
theorem isOpenEmbedding_inversion_comp {Y : Type*} [TopologicalSpace Y] {j : Y → V}
    (hj : IsOpenEmbedding j) {c : V} {r : ℝ} (hr : r ≠ 0) (hc : ∀ y, j y ≠ c) :
    IsOpenEmbedding fun y => inversion c r (j y) := by
  have hcont : ContinuousOn (inversion c r) {c}ᶜ :=
    continuousOn_const.inversion continuousOn_const continuousOn_id fun x hx => hx
  refine .of_continuous_injective_isOpenMap
    (hcont.comp_continuous hj.continuous hc)
    (fun x y hxy => hj.injective (EuclideanGeometry.inversion_injective c hr hxy)) fun U hU => ?_
  have h1 : (fun y => inversion c r (j y)) '' U = {c}ᶜ ∩ inversion c r ⁻¹' (j '' U) := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun h => hc y ((EuclideanGeometry.inversion_eq_center hr).1 h), y, hy,
        (EuclideanGeometry.inversion_inversion c hr (j y)).symm⟩
    · rintro ⟨-, y, hy, hyv⟩
      exact ⟨y, hy, by
        show inversion c r (j y) = v
        rw [hyv, EuclideanGeometry.inversion_inversion c hr]⟩
  rw [h1]
  exact hcont.isOpen_inter_preimage isOpen_compl_singleton (hj.isOpenMap U hU)

end ComplementaryLemmas.Newman
