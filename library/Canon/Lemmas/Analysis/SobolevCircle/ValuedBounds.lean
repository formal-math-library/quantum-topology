/-
Estimates and compactness for vector-valued Sobolev functions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Valued

/-!
# Estimates for vector-valued Sobolev functions

An intermediate norm is small against the highest one up to a multiple of the mean-square norm,
which is bounded by the supremum of the values; bounded sequences have subsequences that converge
in every lower order.

## Main definitions

* `SobolevCircle.Vec.const`: the constant functions.

## Main results

* `SobolevCircle.Vec.exists_norm_incl_le`: interpolation.
* `SobolevCircle.Vec.exists_norm_incl_zero_le`: the mean-square norm and the values.
* `SobolevCircle.Vec.exists_tendsto_incl`: compactness.
* `SobolevCircle.Vec.exists_incl_eq`: regularity from the derivative.
-/

open Filter Function Topology Module
open scoped ContDiff ENNReal

noncomputable section

namespace SobolevCircle.Vec

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {r s t : ℝ}

/-- **The inclusion in a lower order is compact.** -/
theorem isCompactOperator_incl (h : t < s) :
    IsCompactOperator (incl h.le : Vec V s → Vec V t) := by
  obtain ⟨K, hK, hsub⟩ :=
    (Space.isCompactOperator_incl h).image_closedBall_subset_compact (𝕜₁ := ℝ) 1
  refine ⟨Set.univ.pi fun _ => K, isCompact_univ_pi fun _ => hK,
    mem_of_superset (Metric.closedBall_mem_nhds (0 : Vec V s) one_pos) fun a ha i _ => hsub ?_⟩
  exact ⟨a i, mem_closedBall_zero_iff.2
    ((norm_le_pi_norm a i).trans (mem_closedBall_zero_iff.1 ha)), rfl⟩

/-- **Interpolation.** An intermediate norm is at most a small multiple of the highest norm and a
multiple of the norm of order zero. -/
theorem exists_norm_incl_le (hr : r < s) (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ a : Vec V s, ‖incl hr.le a‖ ≤ ε * ‖a‖ + C * ‖incl hs a‖ := by
  have h1 : Tendsto (fun N : ℕ => √(weight (r - s) N)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.tendsto 0).comp ?_
    have h1 : Tendsto (fun N : ℕ => 1 + (((N : ℤ) : ℝ)) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (by
        simpa [Function.comp_def] using
          (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine ((tendsto_rpow_neg_atTop (sub_pos.2 hr)).comp h1).congr fun N => ?_
    show _ = weight (r - s) N
    simp [weight, neg_sub]
  obtain ⟨N, hN⟩ := (h1.eventually (ge_mem_nhds hε)).exists
  let L : Space (0 : ℝ) →L[ℝ] Space r := Space.truncate N
  refine ⟨‖L‖, norm_nonneg _, fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  have hsplit : Space.incl hr.le (a i) =
      (Space.incl hr.le (a i) - Space.truncate N (a i)) + L (Space.incl hs (a i)) := by
    refine Space.coeff_injective (funext fun n => ?_)
    simp [L]
  rw [incl_apply, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Space.norm_incl_sub_truncate_le hr.le N (a i)).trans
      (mul_le_mul hN (norm_le_pi_norm a i) (norm_nonneg _) hε.le)
  · exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (incl hs a) i) (norm_nonneg _))

/-- **Compactness.** A bounded sequence has a subsequence that converges in a lower order. -/
theorem exists_tendsto_incl (h : t < s) {a : ℕ → Vec V s} {R : ℝ} (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ b : Vec V t, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => incl h.le (a (φ n))) atTop (𝓝 b) := by
  obtain ⟨K, hK, hsub⟩ :=
    (Space.isCompactOperator_incl h).image_closedBall_subset_compact (𝕜₁ := ℝ) R
  obtain ⟨b, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : Fin (finrank ℝ V) => hK).tendsto_subseq
      (x := fun n => incl h.le (a n)) fun n i _ => hsub ⟨a n i,
        mem_closedBall_zero_iff.2 ((norm_le_pi_norm (a n) i).trans (ha n)), rfl⟩
  exact ⟨b, φ, hφ, hlim⟩

/-- **Regularity.** A function whose derivative is of a higher order is of a higher order. -/
theorem exists_incl_eq (T : ℝ) [hT : Fact (0 < T)] (h : t ≤ s) (a : Vec V t) (c : Vec V (s - 1))
    (hac : deriv T a = incl (sub_le_sub_right h 1) c) : ∃ b : Vec V s, incl h b = a := by
  refine ⟨fun i => Space.primitive T (c i) + Space.truncate 0 (a i), funext fun i => ?_⟩
  refine Space.coeff_injective (funext fun n => ?_)
  have hn := congrArg (fun b : Space (t - 1) => Space.coeff b n) (congrFun hac i)
  simp only [deriv_apply, incl_apply, Space.coeff_deriv, Space.coeff_incl] at hn
  rw [incl_apply, Space.coeff_incl, Space.coeff_add, Space.coeff_primitive, Space.coeff_truncate]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rw [if_neg h0, if_neg (by omega), add_zero, ← hn]
    have : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 h0
    field_simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

section Values

variable {T : ℝ} [hT : Fact (0 < T)]

omit [FiniteDimensional ℝ W] in
/-- The mean-square norm is bounded by the supremum of the values. -/
theorem exists_norm_incl_zero_le (hs : 1 / 2 < s) :
    ∃ C, 0 ≤ C ∧ ∀ a : Vec V s, ‖incl (by linarith : (0 : ℝ) ≤ s) a‖ ≤
      C * ‖vals (T := T) hs a‖ := by
  refine ⟨‖(coordEquiv V).toContinuousLinearMap‖, norm_nonneg _,
    fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  set b := Space.incl (by linarith : (0 : ℝ) ≤ s) (a i)
  refine le_trans ?_ (show ‖Space.toFun (T := T) hs (a i)‖ ≤ _ from
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_)
  · have h := Space.tsum_weight_mul_enorm_sq_coeff b
    have h' : ‖b‖ₑ ^ 2 = energy 0 (Space.toComplexFun (T := T) hs (a i)) := by
      rw [← h, energy]
      simp [b, Space.fourierCoeff_toComplexFun]
    have h'' := h'.trans_le (energy_zero_le _)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h''
    refine h''.trans ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_)
    rw [← Space.ofReal_toFun, Complex.norm_real]
    exact (Space.toFun hs (a i)).norm_coe_le_norm x
  · rw [← coord_vals]
    exact (norm_le_pi_norm _ i).trans (((coordEquiv V).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((vals hs a).norm_coe_le_norm x) (norm_nonneg _)))

end Values

section Const

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The constant functions. -/
def const : V →L[ℝ] Vec V s :=
  (ContinuousLinearMap.pi fun i => (Space.constCLM T s).comp (ContinuousLinearMap.proj i)).comp
    (coordEquiv V).toContinuousLinearMap

omit [FiniteDimensional ℝ W] in
/-- The values of a constant. -/
@[simp] theorem vals_const (hs : 1 / 2 < s) (v : V) (x : AddCircle T) :
    vals hs (const T v : Vec V s) x = v :=
  (coordEquiv V).injective (funext fun i => by
    rw [coord_vals]
    simp [const])

omit [FiniteDimensional ℝ W] in
/-- Constants in a lower order. -/
theorem incl_const (h : s ≤ r) (v : V) : incl h (const T v : Vec V r) = const T v :=
  funext fun i => Space.coeff_injective (funext fun n => by
    simp [const, Space.coeff_constCLM])

omit [FiniteDimensional ℝ W] in
/-- The derivative of a constant vanishes. -/
theorem deriv_const (hs : 1 / 2 < s) (h1 : |s - 1| ≤ s) (v : V) :
    deriv T (const T v : Vec V s) = 0 := by
  have hc : compMap (T := T) hs (contDiff_const (c := v) : ContDiff ℝ ∞ fun _ : V => v)
      (0 : Vec V s) = const T v :=
    ext_vals (T := T) hs fun x => by simp
  rw [← hc, deriv_compMap (T := T) hs h1]
  simp

omit [FiniteDimensional ℝ W] in
/-- A function with derivative zero is constant. -/
theorem eq_const_of_deriv_eq_zero (hs : 1 / 2 < s) (a : Vec V s) (ha : deriv T a = 0) :
    a = const T (vals (T := T) hs a 0) := by
  refine ext_vals (T := T) hs fun x => ?_
  rw [vals_const]
  refine (coordEquiv V).injective (funext fun i => ?_)
  rw [coord_vals, coord_vals]
  refine Complex.ofReal_injective ?_
  have hc : ∀ y : AddCircle T, Space.toComplexFun hs (a i) y = Space.coeff (a i) 0 := fun y => by
    refine ((ContinuousMap.evalCLM ℂ y).hasSum (Space.hasSum_toComplexFun hs (a i))).unique ?_
    convert hasSum_single (0 : ℤ) (fun n hn => ?_) using 1
    · simp
    · simp [Space.eq_of_deriv_eq_zero T (a i) (congrFun ha i) n hn]
  rw [Space.ofReal_toFun, Space.ofReal_toFun, hc, hc]

end Const

end SobolevCircle.Vec
