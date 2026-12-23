/-
Moving the points of a surface upwards in a chart at a boundary point.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Pushing a surface upwards in a chart

Let `φ` be the chart at a point `b` of a surface `S` with boundary, with values in the upper half
plane, and `χ ≥ 0` a function of the plane which is small in the sense of Lipschitz and vanishes
on the chart domain off a compact set `K`.  The map `φ x ↦ φ x + s χ (φ x) e₀`, `0 ≤ s ≤ 1`,
continued by the identity, is an injective map of `S` which keeps interior points interior and
moves into the interior every point that it moves.

The function `χ` need not be smooth at the marked points, the points of a set `M`: near such a
point it is a multiple of the distance.  So the map fixes the marked points, and it opens the
directions at them that are tangent to the boundary.

## Main definitions

* `Export.BoundaryPush.IsProfile M b K χ`: what is asked of the function `χ`.
* `Export.BoundaryPush.push b χ s`: the map.

## Main results

* `Export.BoundaryPush.IsProfile.injective_push`, `IsProfile.push_eq_self`,
  `IsProfile.isInteriorPoint_push`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

/-- The upward unit vector of the plane. -/
abbrev up : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The function `χ` is the profile of a push in the chart at `b`, supported by `K`, for the set
`M` of marked points. -/
structure IsProfile (M : Set S) (b : S) (K : Set (EuclideanSpace ℝ (Fin 2)))
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  isCompact : IsCompact K
  subset_target : K ⊆ (extChartAt (𝓡∂ 2) b).target
  nonneg : ∀ y, 0 ≤ χ y
  lipschitz : ∀ y y', |χ y - χ y'| ≤ 1 / 2 * ‖y - y'‖
  eq_zero : ∀ y ∈ (extChartAt (𝓡∂ 2) b).target, y ∉ K → χ y = 0
  add_mem : ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, y + (s * χ y) • up ∈ K
  sub_mem : ∀ y ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, y - (s * y 0) • up ∈ K
  contDiffAt : ∀ y ∈ (extChartAt (𝓡∂ 2) b).target, (extChartAt (𝓡∂ 2) b).symm y ∉ M →
    ContDiffAt ℝ ∞ χ y
  cone : ∀ y ∈ (extChartAt (𝓡∂ 2) b).target, (extChartAt (𝓡∂ 2) b).symm y ∈ M →
    ∃ κ, 0 ≤ κ ∧ (κ ≠ 0 → (extChartAt (𝓡∂ 2) b).symm y = b) ∧
      ∀ᶠ y' in 𝓝 y, χ y' = κ * ‖y' - y‖

open Classical in
/-- The point `x` moved upwards in the chart at `b` by `s` times the value of `χ`. -/
def push (b : S) (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) (x : S) : S :=
  if x ∈ (extChartAt (𝓡∂ 2) b).source then
    (extChartAt (𝓡∂ 2) b).symm (extChartAt (𝓡∂ 2) b x + (s * χ (extChartAt (𝓡∂ 2) b x)) • up)
  else x

variable {M : Set S} {b : S} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ} {x : S}

theorem push_of_mem (hx : x ∈ (extChartAt (𝓡∂ 2) b).source) :
    push b χ s x = (extChartAt (𝓡∂ 2) b).symm
      (extChartAt (𝓡∂ 2) b x + (s * χ (extChartAt (𝓡∂ 2) b x)) • up) :=
  if_pos hx

theorem push_of_notMem (hx : x ∉ (extChartAt (𝓡∂ 2) b).source) : push b χ s x = x :=
  if_neg hx

theorem push_of_eq_zero (hx : χ (extChartAt (𝓡∂ 2) b x) = 0) : push b χ s x = x := by
  by_cases h : x ∈ (extChartAt (𝓡∂ 2) b).source
  · rw [push_of_mem h, hx, mul_zero, zero_smul, add_zero, (extChartAt (𝓡∂ 2) b).left_inv h]
  · exact push_of_notMem h

theorem push_zero : push b χ 0 x = x := by
  by_cases h : x ∈ (extChartAt (𝓡∂ 2) b).source
  · rw [push_of_mem h, zero_mul, zero_smul, add_zero, (extChartAt (𝓡∂ 2) b).left_inv h]
  · exact push_of_notMem h

namespace IsProfile

variable (h : IsProfile M b K χ)

include h

theorem norm_le (hs : s ∈ Icc (0 : ℝ) 1) (y y' : EuclideanSpace ℝ (Fin 2)) :
    ‖y - y'‖ ≤ 2 * ‖(y + (s * χ y) • up) - (y' + (s * χ y') • up)‖ := by
  have h1 : (y + (s * χ y) • up) - (y' + (s * χ y') • up) =
      (y - y') + (s * (χ y - χ y')) • up := by module
  have h2 : ‖(s * (χ y - χ y')) • up‖ ≤ 1 / 2 * ‖y - y'‖ := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (h.lipschitz y y')
  have h3 := norm_sub_le_norm_add (y - y') ((s * (χ y - χ y')) • up)
  rw [h1]
  linarith

/-- The pushed point stays in the chart. -/
theorem add_mem_target (hs : s ∈ Icc (0 : ℝ) 1) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (extChartAt (𝓡∂ 2) b).target) :
    y + (s * χ y) • up ∈ (extChartAt (𝓡∂ 2) b).target := by
  by_cases hK : y ∈ K
  · exact h.subset_target (h.add_mem y hK s hs)
  · rwa [h.eq_zero y hy hK, mul_zero, zero_smul, add_zero]

theorem push_mem_source (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ (extChartAt (𝓡∂ 2) b).source) :
    push b χ s x ∈ (extChartAt (𝓡∂ 2) b).source := by
  rw [push_of_mem hx]
  exact (extChartAt (𝓡∂ 2) b).map_target
    (h.add_mem_target hs ((extChartAt (𝓡∂ 2) b).map_source hx))

/-- The chart coordinate of the pushed point. -/
theorem extChartAt_push (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ (extChartAt (𝓡∂ 2) b).source) :
    extChartAt (𝓡∂ 2) b (push b χ s x) =
      extChartAt (𝓡∂ 2) b x + (s * χ (extChartAt (𝓡∂ 2) b x)) • up := by
  rw [push_of_mem hx]
  exact (extChartAt (𝓡∂ 2) b).right_inv
    (h.add_mem_target hs ((extChartAt (𝓡∂ 2) b).map_source hx))

/-- The push is injective. -/
theorem injective_push (hs : s ∈ Icc (0 : ℝ) 1) : Function.Injective (push b χ s) := by
  intro x x' e
  by_cases hx : x ∈ (extChartAt (𝓡∂ 2) b).source <;>
    by_cases hx' : x' ∈ (extChartAt (𝓡∂ 2) b).source
  · have h1 := congrArg (extChartAt (𝓡∂ 2) b) e
    rw [h.extChartAt_push hs hx, h.extChartAt_push hs hx'] at h1
    have h2 := h.norm_le hs (extChartAt (𝓡∂ 2) b x) (extChartAt (𝓡∂ 2) b x')
    rw [h1, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h2
    exact (extChartAt (𝓡∂ 2) b).injOn hx hx' h2
  · refine absurd ?_ hx'
    rw [← push_of_notMem (χ := χ) (s := s) hx', ← e]
    exact h.push_mem_source hs hx
  · refine absurd ?_ hx
    rw [← push_of_notMem (χ := χ) (s := s) hx, e]
    exact h.push_mem_source hs hx'
  · rwa [push_of_notMem hx, push_of_notMem hx'] at e

/-- The push fixes the marked points. -/
theorem push_eq_self (hx : x ∈ M) : push b χ s x = x := by
  by_cases hxs : x ∈ (extChartAt (𝓡∂ 2) b).source
  · obtain ⟨κ, -, -, hκ⟩ := h.cone _ ((extChartAt (𝓡∂ 2) b).map_source hxs)
      (by rwa [(extChartAt (𝓡∂ 2) b).left_inv hxs])
    exact push_of_eq_zero (by rw [hκ.self_of_nhds, sub_self, norm_zero, mul_zero])
  · exact push_of_notMem hxs

/-- The other points stay off the marked points. -/
theorem push_mem_iff (hs : s ∈ Icc (0 : ℝ) 1) : push b χ s x ∈ M ↔ x ∈ M := by
  refine ⟨fun hx => ?_, fun hx => by rwa [h.push_eq_self hx]⟩
  rwa [h.injective_push hs (h.push_eq_self hx)] at hx

theorem continuous_profile : Continuous χ :=
  (LipschitzWith.of_dist_le_mul (K := 1 / 2) fun y y' => by
    rw [Real.dist_eq, dist_eq_norm]
    simpa using h.lipschitz y y').continuous

/-- The points of the compact support, a closed set. -/
theorem isClosed_image [T2Space S] : IsClosed ((extChartAt (𝓡∂ 2) b).symm '' K) :=
  (h.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt_symm b).mono h.subset_target)).isClosed

/-- Points off the support do not move. -/
theorem push_of_notMem_image (hx : x ∉ (extChartAt (𝓡∂ 2) b).symm '' K) : push b χ s x = x := by
  by_cases hxs : x ∈ (extChartAt (𝓡∂ 2) b).source
  · refine push_of_eq_zero (h.eq_zero _ ((extChartAt (𝓡∂ 2) b).map_source hxs) fun hK => hx ?_)
    exact ⟨_, hK, (extChartAt (𝓡∂ 2) b).left_inv hxs⟩
  · exact push_of_notMem hxs

/-- A point off the chart is off the support. -/
theorem notMem_image (hx : x ∉ (extChartAt (𝓡∂ 2) b).source) :
    x ∉ (extChartAt (𝓡∂ 2) b).symm '' K := by
  rintro ⟨y, hy, rfl⟩
  exact hx ((extChartAt (𝓡∂ 2) b).map_target (h.subset_target hy))

/-- The push is continuous. -/
theorem continuous_push [T2Space S] (hs : s ∈ Icc (0 : ℝ) 1) : Continuous (push b χ s) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ (extChartAt (𝓡∂ 2) b).source
  · have hmem := (isOpen_extChartAt_source (I := 𝓡∂ 2) b).mem_nhds hx
    have h1 : ContinuousOn (fun x => (extChartAt (𝓡∂ 2) b).symm
        (extChartAt (𝓡∂ 2) b x + (s * χ (extChartAt (𝓡∂ 2) b x)) • up))
        (extChartAt (𝓡∂ 2) b).source := by
      refine (continuousOn_extChartAt_symm b).comp ((continuousOn_extChartAt b).add
        ((continuousOn_const.mul (h.continuous_profile.comp_continuousOn
          (continuousOn_extChartAt b))).smul continuousOn_const)) fun x hx => ?_
      exact h.add_mem_target hs ((extChartAt (𝓡∂ 2) b).map_source hx)
    exact (h1.continuousAt hmem).congr (eventually_of_mem hmem fun y hy => (push_of_mem hy).symm)
  · refine continuousAt_id.congr (eventually_of_mem
      (h.isClosed_image.isOpen_compl.mem_nhds (h.notMem_image hx)) fun y hy => ?_)
    exact (h.push_of_notMem_image hy).symm

/-- A point in the chart where the profile is positive is pushed into the interior. -/
theorem isInteriorPoint_push_of_pos (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ (extChartAt (𝓡∂ 2) b).source) (hpos : 0 < χ (extChartAt (𝓡∂ 2) b x)) :
    (𝓡∂ 2).IsInteriorPoint (push b χ s x) := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have h1 := h.push_mem_source hs' hx
  rw [extChartAt_source] at h1
  rw [Manifold.isInteriorPoint_iff_pos _ h1]
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (h.extChartAt_push hs' hx)
  have h3 : 0 ≤ (extChartAt (𝓡∂ 2) b x) 0 := (chartAt (EuclideanHalfSpace 2) b x).2
  have h4 : (extChartAt (𝓡∂ 2) b (push b χ s x)) 0 =
      (chartAt (EuclideanHalfSpace 2) b (push b χ s x)).1 0 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at h2
  rw [← h4, h2]
  exact add_pos_of_nonneg_of_pos h3 (mul_pos hs.1 hpos)

/-- Every point that is moved is moved into the interior. -/
theorem push_eq_or_isInteriorPoint (hs : s ∈ Icc (0 : ℝ) 1) (x : S) :
    push b χ s x = x ∨ (𝓡∂ 2).IsInteriorPoint (push b χ s x) := by
  by_cases hx : x ∈ (extChartAt (𝓡∂ 2) b).source
  · rcases (h.nonneg (extChartAt (𝓡∂ 2) b x)).eq_or_lt with h0 | hpos
    · exact Or.inl (push_of_eq_zero h0.symm)
    · rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl push_zero
      · exact Or.inr (h.isInteriorPoint_push_of_pos ⟨hs0, hs.2⟩ hx hpos)
  · exact Or.inl (push_of_notMem hx)

/-- Interior points stay in the interior. -/
theorem isInteriorPoint_push (hs : s ∈ Icc (0 : ℝ) 1) (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (𝓡∂ 2).IsInteriorPoint (push b χ s x) := by
  rcases h.push_eq_or_isInteriorPoint hs x with e | e
  · rwa [e]
  · exact e

end IsProfile

end Export.BoundaryPush
