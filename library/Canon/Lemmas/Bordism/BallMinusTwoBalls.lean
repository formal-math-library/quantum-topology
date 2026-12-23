/-
The closed unit ball with two balls removed is connected.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The closed unit ball with two balls removed is connected

In a real inner product space of dimension at least two, let two open balls have their centres
on a hyperplane through the origin and miss the unit sphere.  Then the closed unit ball with the
two balls removed is connected: from any of its points one can go straight to the unit sphere in
a direction orthogonal to the hyperplane without entering the balls, and the sphere is connected.
In particular this holds for the closed unit ball of `ℝ^(m + 1)`, `1 ≤ m`, with the balls of
radius `1/4` around the points `±1/2` of the first axis removed.
-/

open Metric

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moving from `x` by `a • v`, with `a ≥ 0`, does not bring one closer to a point `c` when
`v` is orthogonal to `c` and makes a nonnegative inner product with `x`. -/
theorem dist_le_dist_add_smul {x c v : E} {a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ inner ℝ x v)
    (hc : inner ℝ c v = 0) : dist x c ≤ dist (x + a • v) c := by
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h : x + a • v - c = (x - c) + a • v := by abel
  rw [h, norm_add_sq_real, real_inner_smul_right, inner_sub_left, hc, sub_zero]
  nlinarith [sq_nonneg ‖a • v‖, mul_nonneg ha hx]

/-- In a real inner product space, let `v` be a unit vector, and let `c₁` and `c₂` be orthogonal
to `v`.  If the unit sphere is connected and misses the open balls of radii `r₁` and `r₂` around
`c₁` and `c₂`, then the closed unit ball with these two balls removed is connected. -/
theorem isConnected_closedBall_diff_of_inner_eq_zero {v c₁ c₂ : E} {r₁ r₂ : ℝ} (hv : ‖v‖ = 1)
    (h₁ : inner ℝ c₁ v = 0) (h₂ : inner ℝ c₂ v = 0)
    (hS : IsConnected (sphere (0 : E) 1))
    (hS' : sphere (0 : E) 1 ⊆ closedBall 0 1 \ (ball c₁ r₁ ∪ ball c₂ r₂)) :
    IsConnected (closedBall (0 : E) 1 \ (ball c₁ r₁ ∪ ball c₂ r₂)) := by
  have hvS : v ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hv
  refine ⟨⟨v, hS' hvS⟩, isPreconnected_of_forall v fun x hx => ?_⟩
  -- a unit vector `w = ± v` with `0 ≤ ⟪x, w⟫`
  obtain ⟨w, hw, hxw, hw₁, hw₂⟩ : ∃ w : E, ‖w‖ = 1 ∧ 0 ≤ inner ℝ x w ∧
      inner ℝ c₁ w = 0 ∧ inner ℝ c₂ w = 0 := by
    rcases le_total 0 (inner ℝ x v) with h | h
    · exact ⟨v, hv, h, h₁, h₂⟩
    · refine ⟨-v, (norm_neg v).trans hv, ?_, ?_, ?_⟩
      · rw [inner_neg_right]
        exact neg_nonneg.2 h
      · rw [inner_neg_right, h₁, neg_zero]
      · rw [inner_neg_right, h₂, neg_zero]
  -- the point where the ray from `x` in the direction `w` meets the unit sphere
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
  have hcont : Continuous fun t : ℝ => ‖x + t • w‖ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have h2 : (1 : ℝ) ≤ ‖x + (2 : ℝ) • w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hw]
    norm_num
    nlinarith [sq_nonneg ‖x‖]
  obtain ⟨T, hT, hT1⟩ : ∃ T ∈ Set.Icc (0 : ℝ) 2, ‖x + T • w‖ = 1 := by
    have h := intermediate_value_Icc (zero_le_two (α := ℝ)) hcont.continuousOn
    refine h ⟨?_, h2⟩
    rw [zero_smul, add_zero]
    exact hx1
  have hy : x + T • w ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hT1
  refine ⟨sphere (0 : E) 1 ∪ segment ℝ x (x + T • w), Set.union_subset hS' ?_, Or.inl hvS,
    Or.inr (left_mem_segment ℝ x _),
    IsPreconnected.union (x + T • w) hy (right_mem_segment ℝ x _) hS.isPreconnected
      (convex_segment x _).isPreconnected⟩
  intro z hz
  refine ⟨(convex_closedBall (0 : E) 1).segment_subset hx.1 (sphere_subset_closedBall hy) hz, ?_⟩
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hz' : x + θ • (x + T • w - x) = x + (θ * T) • w := by
    rw [add_sub_cancel_left, smul_smul]
  change x + θ • (x + T • w - x) ∉ _
  rw [hz']
  have ha : 0 ≤ θ * T := mul_nonneg hθ.1 hT.1
  rintro (h | h)
  · exact hx.2 (Or.inl (mem_ball.2 ((dist_le_dist_add_smul ha hxw hw₁).trans_lt (mem_ball.1 h))))
  · exact hx.2 (Or.inr (mem_ball.2 ((dist_le_dist_add_smul ha hxw hw₂).trans_lt (mem_ball.1 h))))

end General

/-- In `ℝ^(m + 1)` with `1 ≤ m`, the closed unit ball with the two open balls of radius `1/4`
around the points `-1/2` and `1/2` of the first axis removed is connected. -/
theorem EuclideanSpace.isConnected_closedBall_diff_two_balls {m : ℕ} (hm : 1 ≤ m) :
    IsConnected (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 \
      (ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))) := by
  have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
    intro h
    simpa using congrArg Fin.val h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hm
  have hin : ∀ a : ℝ, inner ℝ (EuclideanSpace.single (0 : Fin (m + 1)) a)
      (EuclideanSpace.single (⟨1, by omega⟩ : Fin (m + 1)) (1 : ℝ)) = 0 := fun a => by
    rw [EuclideanSpace.inner_single_left]
    simp [h01]
  have hfar : ∀ a : ℝ, |a| = 1 / 2 → ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      z ∉ ball (EuclideanSpace.single (0 : Fin (m + 1)) a) (1 / 4) := by
    intro a ha z hz h
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hc : ‖EuclideanSpace.single (0 : Fin (m + 1)) a‖ = 1 / 2 := by
      rw [PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ), Real.norm_eq_abs, ha]
    have h3 := norm_sub_norm_le z (EuclideanSpace.single (0 : Fin (m + 1)) a)
    rw [mem_ball, dist_eq_norm] at h
    rw [hz1, hc] at h3
    linarith
  refine isConnected_closedBall_diff_of_inner_eq_zero
    (v := EuclideanSpace.single (⟨1, by omega⟩ : Fin (m + 1)) (1 : ℝ)) ?_ (hin _) (hin _)
    (isConnected_sphere hrank 0 zero_le_one) fun z hz => ⟨sphere_subset_closedBall hz, ?_⟩
  · rw [PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ), norm_one]
  · rintro (h | h)
    · exact hfar (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]) z hz h
    · exact hfar (1 / 2) (abs_of_pos (by norm_num)) z hz h
