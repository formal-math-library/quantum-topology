/-
The edges and ends of the triangle under the coordinate at the puncture.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTransition
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices

/-!
# The coordinate at the puncture as a permutation of edges and ends

The coordinate at the puncture maps the strip without the origin to itself, the right edge to the
upper left one, the upper left one to the lower left one and that one to the right edge.  It
carries the lower end to the upper one and, applied twice, the upper end to the lower one, where
the abscissa has derivatives bounded by the density of the cylindrical measure.

## Main results

* `FloerAnalysis.cornerCoord_mem_triangleStrip`, `FloerAnalysis.cornerCoord_right`,
  `FloerAnalysis.cornerCoord_upper`: the edges.
* `FloerAnalysis.exists_cornerCoord_ends`: the ends.
* `FloerAnalysis.scale_mul_norm_fderiv_cornerCoord_two_fst`: the abscissa of two turns.
-/

open Complex Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The height exponential of a point. -/
theorem norm_cornerExp_zero (x : ℝ × ℝ) :
    ‖cornerExp 0 (equivRealProdCLM.symm x)‖ = Real.exp (-(π * x.2)) := by
  rw [cornerExp_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg
    (Real.exp_pos _).le]
  simp [equivRealProdCLM_symm_apply]

/-- At a point of the strip without the origin the exponential is not one. -/
theorem cornerExp_ne_one {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    cornerExp 0 (equivRealProdCLM.symm x) ≠ 1 := fun h =>
  (equivRealProd_symm_mem hx).2 (by simp [cornerSize, h])

/-- The point in the coordinate at the puncture. -/
theorem symm_cornerCoord (x : ℝ × ℝ) :
    equivRealProdCLM.symm (cornerCoord x) = cornerMap 0 (equivRealProdCLM.symm x) := by
  simp only [cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply]

/-- The exponential in the coordinate at the puncture. -/
theorem cornerExp_cornerCoord {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    cornerExp 0 (equivRealProdCLM.symm (cornerCoord x)) =
      (1 - cornerExp 0 (equivRealProdCLM.symm x))⁻¹ := by
  rw [symm_cornerCoord]
  simpa [cornerExp] using exp_pi_I_mul_cornerMap (cornerExp_ne_one hx)

/-- The coordinate carries the strip without the origin into itself. -/
theorem cornerCoord_mem_triangleStrip {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    cornerCoord x ∈ triangleStrip := by
  refine ⟨⟨cornerCoord_fst_mem hx, trivial⟩, fun h => ?_⟩
  have h1 := cornerExp_cornerCoord hx
  rw [mem_singleton_iff.1 h] at h1
  simp [cornerExp, sub_eq_self] at h1

/-- The two coordinates at a point of the left or right edge. -/
theorem cornerCoord_of_real {x : ℝ × ℝ} {r : ℝ}
    (h : cornerExp 0 (equivRealProdCLM.symm x) = r) :
    (cornerCoord x).2 = Real.log |r - 1| / π ∧
      (r < 1 → (cornerCoord x).1 = 0) ∧ (1 < r → (cornerCoord x).1 = 1) := by
  have hc : (cornerCoord x).1 = (cornerMap 0 (equivRealProdCLM.symm x)).re ∧
      (cornerCoord x).2 = (cornerMap 0 (equivRealProdCLM.symm x)).im := ⟨rfl, rfl⟩
  rw [hc.1, hc.2, im_cornerMap, re_cornerMap, h, ← ofReal_one, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, log_im]
  refine ⟨rfl, fun hr => ?_, fun hr => ?_⟩
  · rw [arg_ofReal_of_neg (sub_neg.2 hr), div_self Real.pi_ne_zero, sub_self]
  · rw [arg_ofReal_of_nonneg (sub_nonneg.2 hr.le), zero_div, sub_zero]

/-- The right edge goes to the upper left one. -/
theorem cornerCoord_right (t : ℝ) :
    (cornerCoord (1, t)).1 = 0 ∧ 0 < (cornerCoord (1, t)).2 := by
  obtain ⟨h2, h0, -⟩ := cornerCoord_of_real (x := (1, t)) (r := -Real.exp (-(π * t))) (by
    rw [cornerExp_eq]
    simp [equivRealProdCLM_symm_apply])
  have hp := Real.exp_pos (-(π * t))
  refine ⟨h0 (by linarith), ?_⟩
  rw [h2, abs_of_neg (by linarith)]
  exact div_pos (Real.log_pos (by linarith)) Real.pi_pos

/-- The upper left edge goes to the lower left one. -/
theorem cornerCoord_upper {t : ℝ} (ht : 0 < t) :
    (cornerCoord (0, t)).1 = 0 ∧ (cornerCoord (0, t)).2 < 0 := by
  obtain ⟨h2, h0, -⟩ := cornerCoord_of_real (x := (0, t)) (r := Real.exp (-(π * t))) (by
    rw [cornerExp_eq]
    simp [equivRealProdCLM_symm_apply])
  have hp := Real.exp_pos (-(π * t))
  have h1 : Real.exp (-(π * t)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  refine ⟨h0 h1, ?_⟩
  rw [h2, abs_of_neg (by linarith)]
  exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) Real.pi_pos

/-- The lower end goes to the upper one, and in two turns the upper end to the lower one. -/
theorem exists_cornerCoord_ends (T : ℝ) :
    ∃ S, ∀ x ∈ triangleStrip, (x.2 < -S → T < (cornerCoord x).2) ∧
      (S < x.2 → (cornerCoord (cornerCoord x)).2 < -T) := by
  set N := Real.exp (π * |T|) with hN
  have hN1 : 1 ≤ N := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg T))
  refine ⟨Real.log (2 * N + 2) / π, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals
    set e := cornerExp 0 (equivRealProdCLM.symm x) with he
    have hne : e ≠ 1 := cornerExp_ne_one hx
  · have hbig : 2 * N + 2 < ‖e‖ := by
      rw [he, norm_cornerExp_zero, ← Real.log_lt_iff_lt_exp (by linarith)]
      rw [lt_neg, div_lt_iff₀ Real.pi_pos] at h
      linarith
    have h1 : N < ‖e - 1‖ := by
      have := norm_sub_norm_le e 1
      rw [norm_one] at this
      linarith
    show T < (cornerMap 0 (equivRealProdCLM.symm x)).im
    rw [im_cornerMap, ← he, lt_div_iff₀ Real.pi_pos, Real.lt_log_iff_exp_lt (by linarith)]
    refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) h1
    nlinarith [le_abs_self T, Real.pi_pos]
  · have hsmall : ‖e‖ < (2 * N + 2)⁻¹ := by
      rw [he, norm_cornerExp_zero, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by linarith),
        ← Real.log_lt_iff_lt_exp (by linarith)]
      rw [div_lt_iff₀ Real.pi_pos] at h
      linarith
    have hhalf : (2 * N + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by linarith)
    have hden : (1 : ℝ) / 2 ≤ ‖1 - e‖ := by
      have := norm_sub_norm_le (1 : ℂ) e
      rw [norm_one] at this
      linarith
    show (cornerMap 0 (equivRealProdCLM.symm (cornerCoord x))).im < -T
    rw [im_cornerMap, cornerExp_cornerCoord hx, ← he, div_lt_iff₀ Real.pi_pos]
    have hq : (1 - e)⁻¹ - 1 = e / (1 - e) := by
      field_simp [sub_ne_zero.2 (Ne.symm hne)]
      ring
    have hpos : 0 < ‖e / (1 - e)‖ := norm_pos_iff.2
      (div_ne_zero (exp_ne_zero _) (sub_ne_zero.2 (Ne.symm hne)))
    rw [hq, Real.log_lt_iff_lt_exp hpos, norm_div, div_lt_iff₀ (by linarith)]
    refine lt_of_lt_of_le (hsmall.trans_le ?_)
      (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
    calc (2 * N + 2)⁻¹ ≤ (2 * N)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = Real.exp (-(π * |T|)) * (1 / 2) := by
          rw [Real.exp_neg, ← hN, mul_inv]
          ring
      _ ≤ Real.exp (-T * π) * (1 / 2) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
          nlinarith [le_abs_self T, Real.pi_pos]

/-- The scale times the derivative of the abscissa of two turns is bounded. -/
theorem scale_mul_norm_fderiv_cornerCoord_two_fst {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    DifferentiableAt ℝ (fun p => (cornerCoord (cornerCoord p)).1) x ∧
      Punctured.scale {0} x * ‖fderiv ℝ (fun p => (cornerCoord (cornerCoord p)).1) x‖ ≤ 4 := by
  set z := equivRealProdCLM.symm x
  have hz : z ∈ complexStrip := mem_interior_strip_iff.1 hx
  set κ := cornerDeriv 0 z with hκ
  set k := cornerDeriv 0 (cornerMap 0 z) * κ with hk
  have h : HasFDerivAt (fun p => (cornerCoord (cornerCoord p)).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (planeMul k)) x := by
    have h2 : HasFDerivAt (holoMap (fun w => cornerMap 0 (cornerMap 0 w))) (planeMul k) x :=
      hasFDerivAt_holoMap ((hasDerivAt_cornerMap (mapsTo_cornerMap hz)).comp z
        (hasDerivAt_cornerMap hz))
    refine (h2.fst).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp only [cornerCoord, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have hle : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (planeMul k)‖ ≤ 2 * ‖k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
    simp only [ContinuousLinearMap.comp_apply, planeMul_apply, ContinuousLinearMap.coe_fst',
      Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul, mul_comm ‖k‖]
    exact add_le_add (mul_le_mul (norm_fst_le e) (abs_re_le_norm k) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le e) (abs_im_le_norm k) (abs_nonneg _) (norm_nonneg _))
  have hne : (1 : ℂ) - cornerExp 0 z ≠ 0 :=
    sub_ne_zero.2 fun h0 => by simpa [← h0] using im_cornerExp_pos (c := 0) hz
  have hkn : ‖k‖ = 1 / ‖1 - cornerExp 0 z‖ := by
    have he : Complex.exp (-(π * I * z)) = (cornerExp 0 z)⁻¹ := by
      rw [cornerExp, Complex.exp_neg]
      simp
    have hq0 : cornerExp 0 z ≠ 0 := exp_ne_zero _
    rw [hk, hκ, cornerDeriv_cornerMap_mul hz, he,
      show (1 : ℂ) - (cornerExp 0 z)⁻¹ = -(1 - cornerExp 0 z) * (cornerExp 0 z)⁻¹ by
        field_simp
        ring,
      norm_div, norm_mul, norm_neg]
    field_simp [norm_ne_zero_iff.2 (inv_ne_zero hq0)]
    exact div_self (norm_ne_zero_iff.2 (one_div_ne_zero hq0))
  have hk2 : ‖k‖ ≤ 1 + ‖κ‖ := by
    rw [hkn, hκ, cornerDeriv, norm_div, div_le_iff₀ (norm_pos_iff.2 hne), add_mul, one_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
    simpa using norm_add_le (1 - cornerExp 0 z) (cornerExp 0 z)
  have hu : ‖κ‖ ≤ Punctured.unscale {0} x ∧ 1 ≤ Punctured.unscale {0} x := by
    rw [Punctured.unscale, puncturedDensity, Finset.sum_singleton]
    exact ⟨(Real.sqrt_sq (norm_nonneg κ)).symm.trans_le (Real.sqrt_le_sqrt
      (le_add_of_nonneg_left zero_le_one)),
      Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))⟩
  obtain ⟨h0, -, h1⟩ := Punctured.scale_spec {0} x
  calc Punctured.scale {0} x * _ ≤ Punctured.scale {0} x * (4 * Punctured.unscale {0} x) :=
        mul_le_mul_of_nonneg_left (hle.trans (by linarith [hu.1, hu.2])) h0.le
    _ = 4 := by linear_combination 4 * h1

end FloerAnalysis
