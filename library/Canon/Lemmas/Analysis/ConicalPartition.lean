/-
Smooth partitions of unity that are constant along the rays of a vector space.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Partitions of unity that are constant along rays

Open cones that cover a finite-dimensional vector space away from the origin have a partition of
unity by functions that are constant along the rays, and smooth away from the origin.  Their
differences at two points are small compared with the angle at the origin.

## Main results

* `ConicalPartition.exists_partition`
-/

open Manifold ContDiff Topology NNReal

noncomputable section

namespace ConicalPartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The point of the ray of `x` with Euclidean norm one. -/
def unitPoint (x : E) : E :=
  ‖toEuclidean x‖⁻¹ • x

theorem norm_smul_unitPoint (x : E) : ‖toEuclidean x‖ • unitPoint x = x := by
  by_cases hx : x = 0
  · simp [hx, unitPoint]
  · rw [unitPoint, smul_smul, mul_inv_cancel₀ (by simpa using hx), one_smul]

theorem unitPoint_smul {r : ℝ} (hr : 0 < r) (x : E) : unitPoint (r • x) = unitPoint x := by
  rw [unitPoint, unitPoint, map_smul, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

theorem norm_toEuclidean_unitPoint {x : E} (hx : x ≠ 0) : ‖toEuclidean (unitPoint x)‖ = 1 := by
  rw [unitPoint, map_smul, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (by simpa using hx)

theorem contDiffAt_unitPoint {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ unitPoint x :=
  (((contDiffAt_norm ℝ (by simpa using hx)).comp x toEuclidean.contDiff.contDiffAt).inv
    (by simpa using hx)).smul contDiffAt_id

/-- The points of norm one in the Euclidean norm are bounded. -/
theorem norm_unitPoint_le (x : E) :
    ‖unitPoint x‖ ≤ ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ := by
  by_cases hx : x = 0
  · simp [hx, unitPoint]
  · have h := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm
      (toEuclidean (unitPoint x))
    rw [norm_toEuclidean_unitPoint hx, mul_one] at h
    simpa using h

/-- The distance of the unit points of two vectors. -/
theorem exists_norm_unitPoint_sub_mul_le : ∃ C : ℝ≥0, ∀ x y : E,
    ‖unitPoint x - unitPoint y‖ * ‖y‖ ≤ C * ‖x - y‖ := by
  let e := (toEuclidean (E := E)).toContinuousLinearMap
  let e' := (toEuclidean (E := E)).symm.toContinuousLinearMap
  refine ⟨‖e'‖₊ * (‖e‖₊ * ‖e'‖₊ + 1), fun x y => ?_⟩
  have h1 : ‖toEuclidean y‖ • (unitPoint x - unitPoint y) =
      (‖toEuclidean y‖ - ‖toEuclidean x‖) • unitPoint x + (x - y) := by
    rw [smul_sub, sub_smul, norm_smul_unitPoint, norm_smul_unitPoint]
    abel
  have h2 : |‖toEuclidean y‖ - ‖toEuclidean x‖| ≤ ‖e‖ * ‖x - y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact e.le_opNorm_of_le (norm_sub_rev _ _).le
  have h3 : ‖y‖ ≤ ‖e'‖ * ‖toEuclidean y‖ := by
    simpa [e'] using e'.le_opNorm (toEuclidean y)
  have h4 : ‖toEuclidean y‖ * ‖unitPoint x - unitPoint y‖ ≤ (‖e‖ * ‖e'‖ + 1) * ‖x - y‖ := by
    rw [← norm_norm (toEuclidean y), ← norm_smul, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul h2 (norm_unitPoint_le x) (norm_nonneg _) (by positivity)]
  calc ‖unitPoint x - unitPoint y‖ * ‖y‖
      ≤ ‖unitPoint x - unitPoint y‖ * (‖e'‖ * ‖toEuclidean y‖) := by gcongr
    _ = ‖e'‖ * (‖toEuclidean y‖ * ‖unitPoint x - unitPoint y‖) := by ring
    _ ≤ ‖e'‖ * ((‖e‖ * ‖e'‖ + 1) * ‖x - y‖) := by gcongr
    _ = _ := by push_cast; ring

/-- **Conical partitions of unity**: open cones `U i` that cover the space away from the origin have
a partition of unity by functions that are constant along rays. -/
theorem exists_partition {ι : Type*} [Fintype ι] {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hr : ∀ i, ∀ r : ℝ, 0 < r → ∀ x ∈ U i, r • x ∈ U i) (hc : ∀ x ≠ 0, ∃ i, x ∈ U i) :
    ∃ (ρ : ι → E → ℝ) (C : ℝ≥0), (∀ i x, 0 ≤ ρ i x) ∧ (∀ x ≠ 0, ∑ i, ρ i x = 1) ∧
      (∀ i, ∀ r : ℝ, 0 < r → ∀ x, ρ i (r • x) = ρ i x) ∧
      (∀ i, ∀ x ≠ 0, ContDiffAt ℝ ∞ (ρ i) x) ∧ (∀ i, ∀ x ≠ 0, x ∉ U i → ρ i =ᶠ[𝓝 x] 0) ∧
      ∀ i x y, |ρ i x - ρ i y| * ‖y‖ ≤ C * ‖x - y‖ := by
  have hS : IsClosed {x : E | ‖toEuclidean x‖ = 1} :=
    isClosed_eq (toEuclidean (E := E)).continuous.norm continuous_const
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hS U hU fun x hx =>
    Set.mem_iUnion.2 (hc x fun h => by simp [h] at hx)
  have h1 (x : E) (hx : x ≠ 0) : ‖toEuclidean (unitPoint x)‖ = 1 := norm_toEuclidean_unitPoint hx
  have h2 (i : ι) (x : E) (hx : x ≠ 0) (h : x ∉ U i) : unitPoint x ∉ tsupport (f i) := fun h' =>
    h (norm_smul_unitPoint x ▸ hr i _ (by simpa using hx) _ (hf i h'))
  have h3 : ∃ C : ℝ≥0, ∀ i (x y : E), |f i (unitPoint x) - f i (unitPoint y)| ≤
      C * ‖unitPoint x - unitPoint y‖ := by
    have hK : IsCompact (Metric.closedBall (0 : E)
      ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖) := isCompact_closedBall _ _
    have hi (i : ι) : ∃ C : ℝ≥0, LipschitzOnWith C (f i) (Metric.closedBall (0 : E)
        ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖) := by
      have hd : ContDiff ℝ ∞ (f i) := (f i).contMDiff.contDiff
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (hd.continuous_fderiv (by simp)).continuousOn
      exact ⟨C.toNNReal, (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => hd.differentiable (by simp) x)
        fun x hx => NNReal.coe_le_coe.1 ((hC x hx).trans (Real.le_coe_toNNReal C))⟩
    choose C hC using hi
    refine ⟨∑ i, C i, fun i x y => ?_⟩
    have h := (hC i).dist_le_mul (unitPoint x) (by simpa using norm_unitPoint_le x)
      (unitPoint y) (by simpa using norm_unitPoint_le y)
    rw [Real.dist_eq, dist_eq_norm] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact_mod_cast Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  obtain ⟨C, hC⟩ := h3
  obtain ⟨C', hC'⟩ := exists_norm_unitPoint_sub_mul_le (E := E)
  refine ⟨fun i x => f i (unitPoint x), C * C', fun i x => f.nonneg i _, fun x hx => ?_,
    fun i r hr x => congrArg (f i) (unitPoint_smul hr x), fun i x hx => ?_, fun i x hx h => ?_,
    fun i x y => ?_⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (h1 x hx)
  · exact (f i).contMDiff.contDiff.contDiffAt.comp x (contDiffAt_unitPoint hx)
  · have h4 : f i =ᶠ[𝓝 (unitPoint x)] 0 := notMem_tsupport_iff_eventuallyEq.1 (h2 i x hx h)
    exact (contDiffAt_unitPoint hx).continuousAt.eventually h4
  · calc |f i (unitPoint x) - f i (unitPoint y)| * ‖y‖
        ≤ C * ‖unitPoint x - unitPoint y‖ * ‖y‖ := by gcongr; exact hC i x y
      _ = C * (‖unitPoint x - unitPoint y‖ * ‖y‖) := by ring
      _ ≤ C * (C' * ‖x - y‖) := mul_le_mul_of_nonneg_left (hC' x y) C.2
      _ = _ := by push_cast; ring

end ConicalPartition
