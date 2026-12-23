/-
Solutions of semilinear equations which are near a given one up to rotations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Slow angles

The circle acts on semilinear equations.  Let the values of a solution, at each time after some
rotation, be near those of a given solution.  Then the angles can be chosen such that they depend
smoothly on the time, and they change slowly if the equations are near each other.

## Main results

* `SemilinearFlow.exists_hasDerivAt_angle`: the angle of a path in the plane off the origin.
* `SemilinearFlow.IsCircleAction.exists_slow_angle`: slow angles.
-/

open Complex Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ComplexConjugate RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- **The angle of a path** in the plane off the origin. -/
theorem exists_hasDerivAt_angle {w w' : ℝ → ℂ} (hw : ∀ t, HasDerivAt w (w' t) t)
    (hw' : Continuous w') (h0 : ∀ t, w t ≠ 0) :
    ∃ α : ℝ → ℝ, ∀ t, HasDerivAt α (w' t / w t).im t ∧ w t = ‖w t‖ * exp (α t * I) := by
  have hc : Continuous fun t => w' t / w t :=
    hw'.div (continuous_iff_continuousAt.2 fun t => (hw t).continuousAt) h0
  set L : ℝ → ℂ := fun t => log (w 0) + ∫ s in (0 : ℝ)..t, w' s / w s
  have hL (t : ℝ) : HasDerivAt L (w' t / w t) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have h1 (t : ℝ) : HasDerivAt (fun t => w t * exp (-L t)) 0 t :=
    ((hw t).mul (hL t).fun_neg.cexp).congr_deriv (by field_simp [h0 t]; ring)
  have h2 (t : ℝ) : w t = exp (L t) := by
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
      t 0
    simp only [L, intervalIntegral.integral_same, add_zero, exp_neg, exp_log (h0 0),
      mul_inv_cancel₀ (h0 0)] at h3
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).1 h3
  refine ⟨fun t => (L t).im, fun t => ⟨(imCLM.hasFDerivAt.comp_hasDerivAt t (hL t)), ?_⟩⟩
  rw [h2, norm_exp, ofReal_exp, ← exp_add, re_add_im]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {K : Set H} {N : H → H}

/-- **Slow angles.**  If a solution is near `y` at each time after a rotation, then the angles can
be chosen such that they depend smoothly on the time.  They change slowly when the terms of the two
equations are near each other. -/
theorem IsCircleAction.exists_slow_angle (hJ : IsCircleAction b lam J)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hK : IsCompact K)
    (hN : ContinuousOn N K) (hKJ : ∀ x ∈ K, J x ≠ 0) {f y : ℝ →ᵇ H} (hf : ∀ t, J (f t) = 0)
    (hyK : ∀ t, y t ∈ K) (hy : IsSolution b lam (fun t => f t - N (y t)) y) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r > 0, ∃ δ' > 0, ∀ (z : ℝ →ᵇ H) (g : ℝ → H), Continuous g →
      (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ δ') → IsSolution b lam (fun t => f t - g t) z →
        ∃ α β : ℝ → ℝ, Continuous β ∧ ∀ t, HasDerivAt α (β t) t ∧
          ‖rotate J (α t) (z t) - y t‖ ≤ r ∧
            (‖rotate J (α t) (g t) - N (y t)‖ ≤ δ → |β t| ≤ η) := by
  -- complex coefficients
  let a (k : ι) : H →L[ℝ] ℂ := ofRealCLM ∘L innerSL ℝ (b k) ∘L J -
    I • ofRealCLM ∘L innerSL ℝ (b k) ∘L J ∘L J
  have ha (k : ι) (x : H) : a k x = (⟪b k, J x⟫ : ℝ) - I * (⟪b k, J (J x)⟫ : ℝ) := rfl
  clear_value a
  have haJ (k : ι) (θ : ℝ) (x : H) : a k (rotate J θ x) = exp (θ * I) * a k x := by
    rw [ha, ha, hJ.apply_rotate, map_add, map_smul, map_smul, hJ.apply_apply_apply, exp_mul_I,
      inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, inner_neg_right]
    push_cast
    linear_combination sin θ * ⟪b k, J (J x)⟫ * I_sq
  have hav {g v : ℝ → H} (h : IsSolution b lam (fun t => f t - g t) v) (k : ι) (t : ℝ) :
      HasDerivAt (fun s => a k (v s)) (-a k (g t) - lam k * a k (v t)) t := by
    have h1 := hJ.isSolution_apply hfin h
    simp only [ha]
    refine ((h1 k t).ofReal_comp.fun_sub
      ((hJ.isSolution_apply hfin h1 k t).ofReal_comp.const_mul I)).congr_deriv ?_
    simp only [map_sub, hf, inner_sub_right, map_zero, inner_zero_right]
    push_cast
    ring
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, ∀ x ∈ K, ∃ k ∈ F, a k x ≠ 0 := by
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun k => {x | a k x ≠ 0})
      (fun k => isOpen_ne_fun (a k).continuous continuous_const) fun x hx => by
        by_contra h
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at h
        refine hKJ x hx (b.repr.injective ?_)
        ext k
        simpa [ha, b.repr_apply_apply] using congrArg re (h k)
    exact ⟨F, fun x hx => by simpa using hF hx⟩
  -- the path in the plane and its velocity
  let E (q : H × H) : ℂ := ∑ k ∈ F, conj (a k q.1) * a k q.2
  let E' (q : (H × H) × H × H) : ℂ := ∑ k ∈ F,
    (conj (-a k q.2.1 - lam k * a k q.1.1) * a k q.1.2 +
      conj (a k q.1.1) * (-a k q.2.2 - lam k * a k q.1.2))
  have hE : Continuous E := by fun_prop
  have hE' : Continuous E' := by fun_prop
  have hEx (x : H) (hx : x ∈ K) : ∃ r : ℝ, 0 < r ∧ E (x, x) = r := by
    refine ⟨∑ k ∈ F, normSq (a k x), ?_, ?_⟩
    · obtain ⟨k, hk, h⟩ := hF x hx
      exact Finset.sum_pos' (fun k _ => normSq_nonneg _) ⟨k, hk, normSq_pos.2 h⟩
    · push_cast
      exact Finset.sum_congr rfl fun k _ => (normSq_eq_conj_mul_self).symm
  have hEx' (x p : H) : (E' ((x, x), p, p)).im = 0 := by
    rw [im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [add_im, mul_im, sub_re, sub_im, neg_re, neg_im, conj_re, conj_im, ofReal_re,
      ofReal_im]
    ring
  have hE0 (x : H) (hx : x ∈ K) : E (x, x) ≠ 0 := by
    obtain ⟨r, hr, h⟩ := hEx x hx
    rw [h]
    exact ofReal_ne_zero.2 hr.ne'
  obtain ⟨δ₁, hδ₁, h₁⟩ := mem_uniformity_dist.1 ((hK.image_of_continuousOn
    (f := fun x => ((x, x), N x, N x)) (by fun_prop)).uniformContinuousAt_of_continuousAt
      (fun q => (E' q / E q.1).im) (by
        rintro _ ⟨x, hx, rfl⟩
        exact continuous_im.continuousAt.comp (hE'.continuousAt.div
          (hE.comp continuous_fst).continuousAt (hE0 x hx))) (dist_mem_uniformity hη))
  refine ⟨δ₁ / 2, half_pos hδ₁, fun r hr => ?_⟩
  set M := ‖J‖ + ‖J‖ * ‖J‖
  set s := min r (δ₁ / 2)
  set η' := min 1 (s / 2 / (M * (‖y‖ + 1) + 1))
  have hs : 0 < s := by positivity
  have hη' : 0 < η' := by positivity
  have hM : η' * (M * (‖y‖ + 1)) ≤ s / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1
      (min_le_right 1 (s / 2 / (M * (‖y‖ + 1) + 1)))
    linarith
  obtain ⟨δ₂, hδ₂, h₂⟩ := mem_uniformity_dist.1 ((hK.image_of_continuousOn
    (f := fun x => (x, x)) (by fun_prop)).uniformContinuousAt_of_continuousAt
      (fun q => E q / ‖E q‖) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hE.continuousAt.div (by fun_prop) (by simpa using hE0 x hx))
      (dist_mem_uniformity hη'))
  set δ := min (δ₂ / 2) (min (s / 2) 1)
  have hδ : 0 < δ := by positivity
  have hδ' : δ < δ₂ ∧ δ ≤ s / 2 ∧ δ ≤ 1 := by
    have h1 : δ ≤ min (s / 2) 1 := min_le_right _ _
    exact ⟨(min_le_left _ _).trans_lt (half_lt_self hδ₂), le_min_iff.1 h1⟩
  refine ⟨δ, hδ, fun z g hg hz hsol => ?_⟩
  choose α₀ hα₀ using hz
  have hq (t : ℝ) : E (y t, rotate J (α₀ t) (z t)) ≠ 0 ∧ ‖E (y t, rotate J (α₀ t) (z t)) /
      ‖E (y t, rotate J (α₀ t) (z t))‖ - 1‖ < η' := by
    have h1 := h₂ (a := (y t, y t)) (b := (y t, rotate J (α₀ t) (z t))) (by
      rw [Prod.dist_eq, dist_self, dist_comm, dist_eq_norm]
      exact max_lt hδ₂ ((hα₀ t).trans_lt hδ'.1)) ⟨y t, hyK t, rfl⟩
    obtain ⟨r, hr, h2⟩ := hEx (y t) (hyK t)
    simp only [mem_ofPred_eq, h2, norm_real, Real.norm_of_nonneg hr.le,
      div_self (ofReal_ne_zero.2 hr.ne')] at h1
    rw [dist_comm, dist_eq_norm] at h1
    refine ⟨fun h => h1.not_ge ?_, h1⟩
    rw [h, zero_div, zero_sub, norm_neg, norm_one]
    exact min_le_left _ _
  -- the angle of the path in the plane
  let W (t : ℝ) : ℂ := E (y t, z t)
  let W' (t : ℝ) : ℂ := E' ((y t, z t), N (y t), g t)
  have hW (t : ℝ) : HasDerivAt W (W' t) t := HasDerivAt.fun_sum fun k _ =>
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hav hy k t)).mul (hav hsol k t)
  have hEJ (α t : ℝ) : E (y t, rotate J α (z t)) = exp (α * I) * W t := by
    simp only [W, E, haJ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  have hW0 (t : ℝ) : W t ≠ 0 := right_ne_zero_of_mul (hEJ (α₀ t) t ▸ (hq t).1)
  have hW' : Continuous W' := by
    have h1 : Continuous fun t => N (y t) := hN.comp_continuous y.continuous hyK
    exact hE'.comp ((y.continuous.prodMk z.continuous).prodMk (h1.prodMk hg))
  obtain ⟨α, hα⟩ := exists_hasDerivAt_angle hW hW' hW0
  have hz (t : ℝ) : ‖rotate J (-α t) (z t) - y t‖ ≤ s := by
    set x := rotate J (α₀ t) (z t)
    have h1 := (hq t).2
    have h2 : E (y t, x) / ‖E (y t, x)‖ = exp ((α₀ t + α t : ℝ) * I) := by
      have h3 : (‖W t‖ : ℂ) ≠ 0 := by simpa using hW0 t
      rw [hEJ, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      nth_rw 1 [(hα t).2]
      rw [ofReal_add, add_mul, exp_add]
      field_simp
    rw [h2] at h1
    have h3 : rotate J (-α t) (z t) = rotate J (-(α₀ t + α t)) x := by
      rw [hJ.rotate_rotate, neg_add_rev, neg_add_cancel_right]
    have h4 : ‖x‖ ≤ ‖y‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' x (y t), hα₀ t, hδ'.2.2, y.norm_coe_le_norm t]
    have h5 (θ : ℝ) : ‖rotate J (-θ) x - x‖ ≤ ‖exp (θ * I) - 1‖ * (M * (‖y‖ + 1)) := by
      have h6 := abs_re_le_norm (exp (θ * I) - 1)
      have h7 := abs_im_le_norm (exp (θ * I) - 1)
      rw [sub_re, exp_ofReal_mul_I_re, one_re, abs_sub_comm] at h6
      rw [sub_im, exp_ofReal_mul_I_im, one_im, sub_zero] at h7
      rw [rotate_apply, add_assoc, add_sub_cancel_left, Real.sin_neg, Real.cos_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul h7 (J.le_opNorm_of_le h4) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul h6 (J.le_opNorm_of_le (J.le_opNorm_of_le h4)) (norm_nonneg _)
          (norm_nonneg _))).trans_eq ?_
      ring
    rw [h3]
    have h6 := norm_sub_le_norm_sub_add_norm_sub (rotate J (-(α₀ t + α t)) x) x (y t)
    have h7 := mul_le_mul_of_nonneg_right h1.le (by positivity : 0 ≤ M * (‖y‖ + 1))
    linarith [h5 (α₀ t + α t), hα₀ t, hδ'.2.1]
  refine ⟨fun t => -α t, fun t => -(W' t / W t).im, ?_, fun t => ⟨(hα t).1.neg,
    (hz t).trans (min_le_left _ _), fun h => ?_⟩⟩
  · exact (continuous_im.comp (hW'.div (by fun_prop) hW0)).neg
  · have h1 := h₁ (a := ((y t, y t), N (y t), N (y t)))
      (b := ((y t, rotate J (-α t) (z t)), N (y t), rotate J (-α t) (g t))) (by
        simp only [Prod.dist_eq, dist_self]
        rw [dist_comm, dist_comm (N (y t)), dist_eq_norm, dist_eq_norm]
        have h2 := (hz t).trans (min_le_right _ _)
        exact max_lt (max_lt hδ₁ (h2.trans_lt (half_lt_self hδ₁)))
            (max_lt hδ₁ (h.trans_lt (half_lt_self hδ₁))))
            ⟨y t, hyK t, rfl⟩
    have h2 : E' ((y t, rotate J (-α t) (z t)), N (y t), rotate J (-α t) (g t)) =
        exp ((-α t : ℝ) * I) * W' t := by
      simp only [W', E', haJ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨r, hr, h3⟩ := hEx (y t) (hyK t)
    have h4 : (E' ((y t, y t), N (y t), N (y t)) / E (y t, y t)).im = 0 := by
      rw [h3, div_ofReal_im, hEx', zero_div]
    simp only [mem_ofPred_eq, h2, hEJ, h4, mul_div_mul_left _ _ (exp_ne_zero _)] at h1
    rw [dist_comm, Real.dist_0_eq_abs] at h1
    rw [abs_neg]
    exact h1.le
end SemilinearFlow
