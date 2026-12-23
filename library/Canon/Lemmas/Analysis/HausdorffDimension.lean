/-
Hausdorff dimension of sets with few small covers and of preimages.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension

## Main results

* `HausdorffDimension.dimH_le_of_forall_exists_finset`: a set that is covered by at most `C / s ^ d`
  balls of radius `s`, for every small `s`, has dimension at most `d`.
* `HausdorffDimension.dimH_inter_preimage_le`: preimages under maps with injective derivatives do
  not have a larger dimension.
-/

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace HausdorffDimension

/-- A set that is covered by at most `C / s ^ d` balls of radius `s`, for every small `s`, has
dimension at most `d`. -/
theorem dimH_le_of_forall_exists_finset {X : Type*} [MetricSpace X] {Z : Set X} {C : ℝ} {d : ℕ}
    (h : ∀ s, 0 < s → s < 1 → ∃ S : Finset X, S.card ≤ C / s ^ d ∧ Z ⊆ ⋃ p ∈ S, ball p s) :
    dimH Z ≤ d := by
  borelize X
  have hs : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n => by
    have h2 : (1 : ℝ) < n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    exact ⟨by positivity, (div_lt_one (by linarith)).2 h2⟩
  choose S hS hZ using fun n : ℕ => h _ (hs n).1 (hs n).2
  have hd : ∀ (n : ℕ) (p : S n), ediam (ball (p : X) (1 / ((n : ℝ) + 2))) ≤
      ENNReal.ofReal (2 * (1 / ((n : ℝ) + 2))) := fun n p =>
    ediam_le_of_forall_dist_le fun x hx y hy => by
      linarith [dist_triangle_right x y (p : X), mem_ball.1 hx, mem_ball.1 hy]
  have h1 : μH[(d : ℝ≥0)] Z ≤ ENNReal.ofReal (C * 2 ^ d) := by
    refine (Measure.hausdorffMeasure_le_liminf_sum (ι := fun n => S n) _ Z (l := atTop)
      (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 2)))) ?_
      (fun n p => ball (p : X) (1 / ((n : ℝ) + 2))) (.of_forall fun n p => ?_)
      (.of_forall fun n => ?_)).trans ?_
    · have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 2))) atTop (𝓝 (2 * 0)) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 2
      simpa using ENNReal.tendsto_ofReal h2
    · exact hd n p
    · rw [iUnion_subtype (fun p => p ∈ S n) fun p => ball (p : X) (1 / ((n : ℝ) + 2))]
      exact hZ n
    · refine (liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const _)
      refine (Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (hd n p) d.cast_nonneg).trans ?_
      have h3 := pow_pos (hs n).1 d
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (by linarith [(hs n).1]), nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm, mul_comm C]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h3).1 (hS n)) (by positivity)
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)

/-- Preimages under maps with injective derivatives do not have a larger dimension. -/
theorem dimH_inter_preimage_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ∃ f' : E →L[ℝ] F, Function.Injective f' ∧ HasStrictFDerivAt f f' x) (Z : Set F) :
    dimH (s ∩ f ⁻¹' Z) ≤ dimH Z := by
  by_contra! h
  obtain ⟨x, hx, h1⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨f', hf', hx'⟩ := hf x hx.1
  obtain ⟨K, hK, hKf⟩ := f'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hf')
  have hK2 : K⁻¹ / 2 < K⁻¹ := half_lt_self (inv_pos.2 hK)
  obtain ⟨U, hU, h2⟩ := hx'.approximates_deriv_on_nhds (c := K⁻¹ / 2) (Or.inr (by positivity))
  have h3 : AntilipschitzWith (K⁻¹ - K⁻¹ / 2)⁻¹ (U.domRestrict f) := by
    convert! (hKf.domRestrict U).add_lipschitzWith h2.lipschitz_sub hK2
    simp [domRestrict]
  refine (h1 _ (inter_mem_nhdsWithin _ hU)).not_ge (le_trans (dimH_mono fun y hy => ?_)
    ((isometry_subtype_coe.dimH_image _).trans_le (h3.dimH_preimage_le Z)))
  exact ⟨⟨y, hy.2⟩, hy.1.2, rfl⟩

end HausdorffDimension
