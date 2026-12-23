/-
The solutions near a flow line up to rotations, turned such that they are near it.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.SlowAngle

/-!
# Turning solutions near a flow line

The circle acts on a semilinear equation.  A solution which at each time, after some rotation, is
near a flow line `y` can be turned by angles which depend on the time, such that it is near `y` as a
path and solves the equation with the term `⟪J y, z⟫ J z`.

## Main result

* `SemilinearFlow.IsFlowLine.exists_turned_mem`
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {U : Set H} {x x' : H} {y : ℝ →ᵇ H}

/-- **Solutions near a flow line up to rotations**, turned such that they are near it. -/
theorem IsFlowLine.exists_turned_mem (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) (hU : IsOpen U) (hN : ContinuousOn N U)
    (hUJ : ∀ x ∈ U, J x ≠ 0)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {W : Set (ℝ →ᵇ H)} (hW : W ∈ 𝓝 y) :
    ∃ r > 0, ∀ z : ℝ →ᵇ H, IsSolution b lam (fun t => -N (z t)) z →
      (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ r) →
        (∀ t, z t ∈ U) ∧ ∃ y₁ ∈ W, ∃ φ : ℝ → ℝ,
          ∀ t, y₁ t = rotate J (φ t) (z t) ∧ HasDerivAt φ (-⟪J (y t), y₁ t⟫) t := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨c, hc, hKc⟩ := exists_le_norm_apply hK fun x hx => hUJ x (hKU hx)
  obtain ⟨δ, hδ, h₁⟩ := hJ.exists_forall_exists_angle hc (fun t => hKc _ (hyK t))
    ((continuous_const_add y).tendsto' 0 y (add_zero y) hW)
  obtain ⟨ε, hε, h₂⟩ := hJ.exists_slow_angle hfin hK (hN.mono hKU) (fun x hx => hUJ x (hKU hx))
    (f := 0) (fun t => map_zero J) hyK (by simpa using hy.isSolution) hδ
  obtain ⟨ε₁, hε₁, hKε⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨ε₂, hε₂, hNε⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt N
    (fun x hx => hN.continuousAt (hU.mem_nhds (hKU hx))) (Metric.dist_mem_uniformity hε))
  obtain ⟨r, hr, h₃⟩ := h₂ (min δ (ε₂ / 2)) (by positivity)
  refine ⟨min r (ε₁ / 2), by positivity, fun z hz hzy => ?_⟩
  have hzU (t : ℝ) : z t ∈ U := by
    obtain ⟨α, hα⟩ := hzy t
    rw [← hJ.rotate_neg_rotate α (z t)]
    refine (hNJ _ _ (hKε (Metric.mem_thickening_iff.2 ⟨y t, hyK t, ?_⟩))).1
    rw [dist_eq_norm]
    exact (hα.trans (min_le_right _ _)).trans_lt (half_lt_self hε₁)
  -- slow angles
  obtain ⟨α, β, hβ, hα⟩ := h₃ z (fun t => N (z t)) (hN.comp_continuous z.continuous hzU)
    (fun t => (hzy t).imp fun _ h => h.trans (min_le_left _ _)) (by simpa using hz)
  obtain ⟨y₂, hy₂⟩ := hJ.exists_rotatePath
    (continuous_iff_continuousAt.2 fun t => (hα t).1.continuousAt) z
  have hβδ (t : ℝ) : |β t| ≤ δ := by
    refine (hα t).2.2 ?_
    rw [← (hNJ (α t) (z t) (hzU t)).2, ← dist_eq_norm, dist_comm]
    refine (hNε ?_ (hyK t)).le
    rw [dist_comm, dist_eq_norm]
    exact ((hα t).2.1.trans (min_le_right _ _)).trans_lt (half_lt_self hε₂)
  -- angles which the difference from `y` gives
  obtain ⟨v, hv, θ, hθ, hθ'⟩ := h₁ y₂ (fun t => -β t) hβ.neg fun t =>
    ⟨hy₂ t ▸ (hα t).2.1.trans (min_le_left _ _), (abs_neg _).trans_le (hβδ t)⟩
  refine ⟨hzU, y + v, hv, fun t => θ t + α t, fun t => ⟨?_, ?_⟩⟩
  · rw [← hJ.rotate_rotate, ← hy₂, hθ]
    rfl
  · refine ((hθ' t).add (hα t).1).congr_deriv ?_
    rw [BoundedContinuousFunction.add_apply, inner_add_right, hJ.inner_self]
    ring

end SemilinearFlow
