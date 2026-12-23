/-
Surfaces in the normal discs of a holomorphic curve that nearly solve the equation of the complex
ones.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphRemainder
import Canon.Lemmas.EmbeddedContact.Nearby.MetricBounds
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution

/-!
# Nearly complex surfaces near a holomorphic curve

A surface in the normal discs of a holomorphic curve is the graph of a function.  The distance of
its tangent planes from complex lines is the error in the equation of the function.

## Main results

* `EmbeddedContact.exists_forall_metricLength_normalDeriv_le`: lengths in the coordinates given by
  the curve and its normal discs.
* `EmbeddedContact.exists_norm_graphTerm_sub_sub_le`: the equation to second order.
* `EmbeddedContact.exists_metricLength_sub_le`: **the tangent planes**.
-/

universe u

open Complex FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hE : IsLocalAddition E) (hv : IsFramedCurve α J v σ l e Y T A)
include hα hn hJ hE hv

/-- **Lengths** in the coordinates given by the curve and its normal discs. -/
theorem exists_forall_metricLength_normalDeriv_le : ∃ r > 0, ∀ J', IsCompatibleStructure α J' →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ v.interior, ∀ w : ℂ, ‖w‖ < r → ∀ a : ℂ × ℂ,
      let m := metricLength α J' ((constantMove α J E v e w).map z).2
        (normalDeriv α J E v e Y z w a)
      m ≤ C * ‖a‖ ∧ ‖a‖ ≤ C * m := by
  obtain ⟨n, ι, hι, -, hι'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hv hι
  refine ⟨r, hr, fun J' hJ' => ?_⟩
  obtain ⟨C, hC⟩ := exists_forall_metricLength_le hα hJ' hι hι'
  refine ⟨|C| * |K|, by positivity, fun z hz w hw a => ?_⟩
  obtain ⟨h1, -, h2⟩ := hK z hz w hw
  obtain ⟨h3, h4⟩ := hC ((constantMove α J E v e w).map z).2 (normalDeriv α J E v e Y z w a)
  refine ⟨h3.trans ?_, (h2 hι' a).trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) ((ContinuousLinearMap.le_of_opNorm_le _ h1 a).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg a))) (norm_nonneg _) (abs_nonneg C)
  · rw [mul_comm |C|, mul_assoc]
    exact mul_le_mul (le_abs_self K) (h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.sqrt_nonneg _))) (norm_nonneg _) (abs_nonneg K)

/-- The equation to second order. -/
theorem exists_norm_graphTerm_sub_sub_le : ∃ r > 0, ∀ J', IsCompatibleStructure α J' →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ v.interior, ∀ q q' : ℂ × ℂ × ℂ, ‖q‖ < r → ‖q + q'‖ < r →
      let R := graphTerm α J (complexStructure α J') E v e Y z
      ‖R (q + q') - R q - fderiv ℝ R q q'‖ ≤ K * ‖q'‖ ^ 2 := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  refine ⟨r, hr, fun J' hJ' => ?_⟩
  have hX := (isStableStructure_of_isContactForm hα hJ').contDiffOn_chartStructure
  have h1 (j : Fin n) := ((hbox j).hasUniformDerivBounds_of_contDiffOn (hX _)).exists_bounds_two
    isOpen_ball.uniqueDiffOn isOpen_ball (convex_ball 0 r) subset_rfl
  choose C hC0 hC using h1
  obtain ⟨K, hK⟩ := (finite_range C).bddAbove
  refine ⟨max K 0, le_max_right K 0, fun z hz q q' hq hq' => ?_⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  intro R
  have h2 (p : ℂ × ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ × ℂ) r ∩ closedBall q ‖q'‖) :
      ‖fderiv ℝ R p - fderiv ℝ R q‖ ≤ max K 0 * ‖q'‖ :=
    ((hC j ⟨ζ, hζ⟩ q (mem_ball_zero_iff.2 hq)).2.2.2 p hp.1).2.trans (mul_le_mul
      (le_max_of_le_left (hK (mem_range_self j))) (mem_closedBall_iff_norm.1 hp.2) (norm_nonneg _)
        (le_max_right K 0))
  have h3 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun p hp => (hC j ⟨ζ, hζ⟩ p hp.1).1.hasFDerivAt.hasFDerivWithinAt) h2
    ((convex_ball 0 r).inter (convex_closedBall q ‖q'‖)) (x := q) (y := q + q')
    ⟨mem_ball_zero_iff.2 hq, mem_closedBall_self (norm_nonneg _)⟩ ⟨mem_ball_zero_iff.2 hq', by simp⟩
  rwa [add_sub_cancel_left, mul_assoc, ← sq] at h3

/-- **The tangent planes** of a surface in the normal discs are complex up to the error in the
equation. -/
theorem exists_metricLength_sub_le : ∃ r > 0, ∀ J', IsCompatibleStructure α J' →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
      ∀ z ∈ v.interior, ‖f z‖ < r → let u := moved E v (frameSection α J v e f ())
        ∃ b, metricLength α J' (u.map z).2 (complexStructure α J' (u.map z).2
          (curveDeriv u z (Y z)) - curveDeriv u z b) ≤ C * ‖surfaceOperator v Y 0 f z -
            graphTerm α J (complexStructure α J') E v e Y z (fieldJet Y f z)‖ := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_metricLength_normalDeriv_le hα hn hJ hE hv
  obtain ⟨r₂, hr₂, h2⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hv
  have := hv.isCurve.2.1
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun J' hJ' => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h1 J' hJ'
  refine ⟨C, hC0, fun f hf z hz hfr => ?_⟩
  obtain ⟨hG, hD⟩ := h2 z hz (f z) (hfr.trans_le (min_le_right _ _))
  intro u
  set D := normalDeriv α J E v e Y z (f z)
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h3 (c : ℂ) : curveDeriv u z (Y z * c) = D (c, df (Y z * c)) :=
    curveDeriv_moved (hG.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) c
  set a := normalStructure α J (complexStructure α J') E v e Y z (f z) (1, df (Y z))
  have h4 : complexStructure α J' (u.map z).2 (curveDeriv u z (Y z)) - curveDeriv u z (Y z * a.1) =
      D (0, a.2 - df (Y z * a.1)) := by
    have h4 : D a = complexStructure α J' (u.map z).2 (D (1, df (Y z))) := hD.self_apply_inverse _
    have h5 := h3 1
    rw [mul_one] at h5
    rw [h5, ← h4, h3, ← map_sub]
    exact congrArg D (Prod.ext (sub_self _) rfl)
  refine ⟨Y z * a.1, ?_⟩
  rw [h4]
  refine ((hC z hz (f z) (hfr.trans_le (min_le_left _ _)) _).1).trans
    (mul_le_mul_of_nonneg_left (le_of_eq ?_) hC0)
  obtain ⟨D', hD', h5⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := f) hz
  have h6 : df (Y z * a.1) = a.1.re * df (Y z) + a.1.im * df (I * Y z) := by
    have h6 : Y z * a.1 = a.1.re • Y z + a.1.im • (I * Y z) := by
      rw [real_smul, real_smul]
      linear_combination (-Y z) * re_add_im a.1
    rw [h6, map_add, map_smul, map_smul, real_smul, real_smul]
  have h7 : surfaceOperator v Y 0 f z - graphTerm α J (complexStructure α J') E v e Y z
      (fieldJet Y f z) = -I * (a.2 - df (Y z * a.1)) := by
    have h7 : graphTerm α J (complexStructure α J') E v e Y z (fieldJet Y f z) =
      df (Y z) + I * df (I * Y z) + I * (a.2 - a.1.re * df (Y z) - a.1.im * df (I * Y z)) := rfl
    have h8 : surfaceOperator v Y 0 f z = df (Y z) + I * df (I * Y z) := by
      rw [h5, hD']
      exact add_zero _
    rw [h7, h8, h6]
    ring
  rw [h7, norm_mul, norm_neg, norm_I, one_mul]
  simp [Prod.norm_def]

end EmbeddedContact
