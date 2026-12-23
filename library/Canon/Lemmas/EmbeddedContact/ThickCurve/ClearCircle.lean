/-
Small circles that do not meet a thick curve.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circles that do not meet a thick curve

The points on complex lines through `p` whose circles about `p` meet a thick curve of width `ε` have
small volume, because the curve has little volume near `p`. So there are such circles that do not
meet the curve, and their radii are bounded in terms of `ε`.

## Main results

* `EmbeddedContact.IsThickCurve.thickening`: a neighbourhood of a thick curve is a thick curve.
* `EmbeddedContact.exists_forall_notMem`: the circles.
-/

open Complex MeasureTheory Metric Set
open scoped Real

namespace EmbeddedContact

/-- A neighbourhood of a thick curve is a thick curve. -/
theorem IsThickCurve.thickening {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε : ℝ} {U Z : Set (ℂ × ℂ)}
    {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsThickCurve J K ε U Z τ) (hε : 0 < ε)
    (hK : 0 ≤ K) : IsThickCurve J (K + 1) ε U (thickening ε Z) τ :=
  { h.of_le hε (by linarith : K ≤ K + 1) with
    eq_zero := fun p hp hpZ => h.eq_zero p hp fun hZ => hpZ (self_subset_thickening hε Z hZ)
    le_integral := fun p hp hpU => by
      obtain ⟨q, hq, hpq⟩ := mem_thickening_iff.1 hp
      have h1 : closedBall q (K * ε) ⊆ closedBall p ((K + 1) * ε) :=
        closedBall_subset_closedBall' (by rw [dist_comm]; linarith)
      have h2 : ball q (K * ε) ⊆ ball p ((K + 1) * ε) :=
        ball_subset_ball' (by rw [dist_comm]; linarith)
      refine (h.le_integral q hq (h1.trans hpU)).trans (mul_le_mul (by linarith)
        (setIntegral_mono_set (((h.contDiffOn.continuousOn.mono hpU).norm.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
          (.of_forall fun _ => norm_nonneg _) h2.eventuallyLE)
        (integral_nonneg fun _ => norm_nonneg _) (by linarith))
    exists_integral_eq := fun p L hU hZ => h.exists_integral_eq p L hU fun z hz hz' =>
      hZ z hz (self_subset_thickening hε Z hz') }

/-- Points of the circle near a root of unity. -/
private theorem exists_norm_sub_exp_le {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ j ∈ Finset.range (n + 1), ‖z - exp ((2 * π * j / n - π : ℝ) * I)‖ ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < arg z + π := by linarith [neg_pi_lt_arg z]
  set x := (arg z + π) * n / (2 * π)
  have hx : 0 ≤ x := by positivity
  have hxn : x ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [arg_le_pi z]
  refine ⟨⌊x⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le hxn)), ?_⟩
  set a := 2 * π * ⌊x⌋₊ / n - π
  have h1 : z = exp (arg z * I) := by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul, eq_comm] at this
  have h2 : z - exp (a * I) = exp (a * I) * (exp (I * (arg z - a : ℝ)) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    conv_lhs => rw [h1]
    congr 2
    push_cast
    ring
  rw [h2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have h3 : arg z - a = (x - ⌊x⌋₊) * (2 * π / n) := by
    simp only [x, a]
    field_simp
    ring
  rw [h3, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (Nat.floor_le hx)),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (by linarith [Nat.lt_floor_add_one x])

/-- **Circles that do not meet a thick curve**: their radii are at most `R` times its width. -/
theorem exists_forall_notMem (K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ R, 0 < R ∧ ∀ J ε U Z τ p, 0 < ε →
    R * ε ≤ 1 → IsNearlyStandard J K U → IsThickCurve J K ε U Z τ → ball p t ⊆ U →
      ∫ q in ball p t, ‖τ q‖ ≤ K → ∃ L : ℂ →L[ℝ] ℂ × ℂ, (∀ z, ‖L z‖ ≤ R * ε * ‖z‖) ∧
        L I = J p (L 1) ∧ ∀ z, ‖z‖ = 1 → p + L z ∉ Z := by
  obtain ⟨C, hC, hm⟩ := exists_integral_norm_le K
  obtain ⟨C₂, hv⟩ := exists_volume_le (K + 1)
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set V := volume.real (ball (0 : ℂ × ℂ) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨b, hb, hbt, hbC⟩ : ∃ b > 0, 2 * b < t ∧ b ≤ C⁻¹ :=
    ⟨min (t / 4) C⁻¹, by positivity, by linarith [min_le_left (t / 4) C⁻¹], min_le_right _ _⟩
  set D := 144 * |C₂| * C * |K| / b ^ 2
  have hD : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C + |C₂| + 18 * D / V + 1)
  have hDV : 0 ≤ 18 * D / V := by positivity
  have hN1 : 1 < (N : ℝ) := by linarith [abs_nonneg C₂]
  have hN0 : 0 < N := by exact_mod_cast one_pos.trans hN1
  refine ⟨2 * N + 3 * N / b, by positivity, fun J ε U Z τ p hε hR hJ h hp hK => ?_⟩
  by_contra! hL
  have hpU : p ∈ U := hp (mem_ball_self ht)
  have hK0 : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans hK
  set s := N * ε
  have hs : 0 < s := by positivity
  have hsb : 3 * s ≤ b := by
    have h1 : 3 * N / b * ε ≤ 1 := le_trans (by gcongr; linarith) hR
    rwa [div_mul_eq_mul_div, div_le_one hb, mul_assoc] at h1
  have hC₂ : C₂ * ε ≤ s :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂, abs_nonneg C₂]) hε.le
  obtain ⟨T, hT0, hT1⟩ := exists_equiv_apply_smul (hJ.apply_apply p hpU) (θ := 1 / 16)
    (by norm_num) (fun x => (hJ.norm_sub_smul_le p hpU x).trans_eq (by ring)) one_pos
  have hT (y : ℂ × ℂ) : ‖(1 : ℝ) • T y - y‖ ≤ ‖y‖ / 2 :=
    (hT1 y).trans (by linarith [norm_nonneg y])
  have hT' (y : ℂ × ℂ) : ‖T y‖ ≤ 2 * ‖y‖ := by
    simpa using T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div one_pos hT) y
  -- the volume of the curve near the point
  set S := thickening ε Z ∩ ball p (2 * s)
  have hS : volume.real S ≤ D / 16 * ε ^ 2 * s ^ 2 := by
    have hi : IntegrableOn (fun q => ‖τ q‖) (ball p t) :=
      Integrable.norm <| IntegrableOn.of_bound measure_ball_lt_top
        ((h.contDiffOn.continuousOn.mono hp).aestronglyMeasurable measurableSet_ball) _
        (ae_restrict_of_forall_mem measurableSet_ball fun q hq => h.norm_le q (hp hq))
    have hI {c c' : ℝ} (hc : c ≤ c') (hc' : c' ≤ t) :
        ∫ q in ball p c, ‖τ q‖ ≤ ∫ q in ball p c', ‖τ q‖ :=
      setIntegral_mono_set (hi.mono_set (ball_subset_ball hc'))
        (.of_forall fun _ => norm_nonneg _) (ball_subset_ball hc).eventuallyLE
    have hbU : closedBall p (2 * b) ⊆ U := (closedBall_subset_ball hbt).trans hp
    have h1 := hv J ε U _ τ hε (h.thickening hε hK0) p (2 * s) (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans hbU)
    have h2 := hm J ε U Z τ hε hJ h p (3 * s) b (by
      have : C * ε ≤ s := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₂]) hε.le
      linarith) hsb hbC hbU
    rw [div_le_iff₀ (by positivity)] at h2
    calc volume.real S ≤ |C₂| * ε ^ 2 * (C * K / b ^ 2 * (3 * s) ^ 2) := by
          refine h1.trans (mul_le_mul (by gcongr; exact le_abs_self C₂) ?_
            (integral_nonneg fun _ => norm_nonneg _) (by positivity))
          refine (hI (by linarith) (by linarith)).trans (h2.trans ?_)
          gcongr
          exact (hI hbt.le le_rfl).trans hK
      _ = _ := by
        simp only [D, abs_of_nonneg hK0]
        ring
  -- the rotated copies of the curve
  set n := 17 * N with hn
  have hnN : (n : ℝ) = 17 * N := by
    rw [hn]
    push_cast
    rfl
  let ζ (j : ℕ) : ℂ := exp ((2 * π * j / n - π : ℝ) * I)
  have hζ (j : ℕ) : ‖ζ j‖ = 1 := norm_exp_ofReal_mul_I _
  let f (j : ℕ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ζ j)⁻¹ • T.symm.toContinuousLinearMap
  have hsub : ball 0 s ⊆ ⋃ j ∈ Finset.range (n + 1), f j '' ((p + ·) ⁻¹' S) := fun u hu => by
    rw [mem_ball_zero_iff] at hu
    obtain ⟨z, hz, hzZ⟩ := hL (T.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ ℂ).smulRight u)) (fun z => (hT' (z • u)).trans (by
        have h1 : 0 ≤ 3 * N / b * ε * ‖z‖ := by positivity
        have h2 := mul_le_mul_of_nonneg_left hu.le (norm_nonneg z)
        rw [norm_smul]
        linarith)) (by
        change T (I • u) = J p (T ((1 : ℂ) • u))
        rw [one_smul, hT0])
    obtain ⟨j, hj, hzj⟩ := exists_norm_sub_exp_le (n := n) (by positivity) hz
    refine mem_biUnion hj ⟨T (ζ j • u), ⟨mem_thickening_iff.2 ⟨_, hzZ, ?_⟩, ?_⟩, ?_⟩
    · rw [dist_add_left, dist_comm, dist_eq_norm]
      change ‖T (z • u) - T (ζ j • u)‖ < ε
      rw [← map_sub, ← sub_smul]
      refine (hT' _).trans_lt ?_
      rw [norm_smul]
      have h1 : 2 * π / n * s < ε / 2 := by
        rw [hnN, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_le_four, mul_pos (one_pos.trans hN1) hε]
      linarith [mul_le_mul hzj hu.le (norm_nonneg u) (by positivity)]
    · rw [mem_ball_iff_norm, add_sub_cancel_left]
      refine (hT' _).trans_lt ?_
      rw [norm_smul, hζ, one_mul]
      linarith
    · change (ζ j)⁻¹ • T.symm (T (ζ j • u)) = u
      rw [T.symm_apply_apply, inv_smul_smul₀ (exp_ne_zero _)]
  have h1 (j : ℕ) : volume (f j '' ((p + ·) ⁻¹' S)) = ENNReal.ofReal |(f j).det| * volume S := by
    rw [Measure.addHaar_image_continuousLinearMap, measure_preimage_add]
  have hSt : volume S < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have h2 (j : ℕ) : volume.real (f j '' ((p + ·) ⁻¹' S)) ≤ D * ε ^ 2 * s ^ 2 := by
    have h3 (y : ℂ × ℂ) : ‖f j y‖ ≤ 2 * ‖y‖ := by
      change ‖(ζ j)⁻¹ • T.symm y‖ ≤ _
      rw [norm_smul, norm_inv, hζ, inv_one, one_mul]
      simpa using T.symm.toContinuousLinearMap.le_of_opNorm_le (norm_symm_le one_pos hT) y
    have h4 := abs_det_le_pow (f j) zero_le_two h3
    rw [Module.finrank_prod, finrank_real_complex] at h4
    rw [Measure.real, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    refine (mul_le_mul h4 hS measureReal_nonneg (by norm_num)).trans_eq ?_
    ring
  have h3 := (measureReal_mono hsub ((measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun j _ => by
      rw [h1]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSt)).ne).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j))
  have h4 : volume.real (ball (0 : ℂ × ℂ) s) = s ^ 4 * V := by
    rw [Measure.real, Measure.addHaar_ball _ _ hs.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_prod, finrank_real_complex]
    rfl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h4] at h3
  push_cast at h3
  rw [hnN] at h3
  have h5 : 18 * D < N * V := by
    rw [← div_lt_iff₀ hV]
    linarith [abs_nonneg C₂]
  have h6 : s ^ 4 * V = N * V * (N * ε ^ 2 * s ^ 2) := by
    simp only [s]
    ring
  have h7 : (17 * N + 1) * (D * ε ^ 2 * s ^ 2) ≤ 18 * D * (N * ε ^ 2 * s ^ 2) := by
    have : 0 ≤ (N - 1) * (D * ε ^ 2 * s ^ 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h8 := mul_lt_mul_of_pos_right h5 (by positivity : 0 < N * ε ^ 2 * s ^ 2)
  linarith

end EmbeddedContact
