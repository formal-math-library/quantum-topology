/-
Graphs over coverings of punctured discs are holomorphic discs.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.IsothermalParameter
import Canon.Lemmas.EmbeddedContact.Regularity.RemovablePoint
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Holomorphic parameters

The graph of a function on a covering of a punctured disc has complex tangent planes. Then it is a
disc with a holomorphic parameter, smooth at the centre.

## Main results

* `EmbeddedContact.exists_holomorphic_parameter`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology Function
open FloerAnalysis
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {K ρ : ℝ} {W : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {x₀ : ℂ} {d : ℕ} {f : ℂ → ℂ}

/-- The complex structure of the covering for which the graph is holomorphic. -/
private theorem exists_structure (hJ : ContDiffOn ℝ ∞ J W) (hK : IsNearlyStandard J K W)
    (hv : ∀ p ∈ W, ∀ z, J p (0, z) = (0, I * z)) (hd : 0 < d)
    (hf' : ContDiffOn ℝ ∞ f (ball 0 ρ \ {0})) (hFW : ∀ t ∈ ball (0 : ℂ) ρ, (x₀ + t ^ d, f t) ∈ W)
    (h : ∀ t ∈ ball (0 : ℂ) ρ \ {0}, ∀ v, ∃ w,
      J (x₀ + t ^ d, f t) (d * t ^ (d - 1) * v, fderiv ℝ f t v) =
        (d * t ^ (d - 1) * w, fderiv ℝ f t w)) :
    ∃ A : ℂ → ℂ →L[ℝ] ℂ, (∀ v, Measurable fun t => A t v) ∧ (∀ t v, A t (A t v) = -v) ∧
      (∀ t v, ‖A t v - I * v‖ ≤ ‖v‖ / 8) ∧ ContDiffOn ℝ ∞ A (ball 0 ρ \ {0}) ∧
      ∀ t ∈ ball (0 : ℂ) ρ \ {0}, ∀ v,
        J (x₀ + t ^ d, f t) (d * t ^ (d - 1) * v, fderiv ℝ f t v) =
          (d * t ^ (d - 1) * A t v, fderiv ℝ f t (A t v)) := by
  classical
  set D := ball (0 : ℂ) ρ \ {0}
  set p : ℂ → ℂ := fun t => d * t ^ (d - 1)
  have hp : ∀ t ∈ D, p t ≠ 0 := fun t ht =>
    mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') (pow_ne_zero _ ht.2)
  have hD : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  set B : ℂ → ℂ →L[ℝ] ℂ := fun t => (p t)⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    ((J (x₀ + t ^ d, f t)).comp ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp (p t • .id ℝ ℂ)))
  have hB : ∀ t v, B t v = (p t)⁻¹ * (J (x₀ + t ^ d, f t) (p t * v, 0)).1 := fun t v => by
    simp [B]
  have hF : ∀ t ∈ D, (x₀ + t ^ d, f t) ∈ W := fun t ht => hFW t ht.1
  have hBs : ContDiffOn ℝ ∞ B D := contDiffOn_clm_apply.2 fun v => by
    have h1 : ContDiff ℝ ∞ p := contDiff_const.mul (contDiff_id.pow _)
    simp only [hB]
    exact (h1.contDiffOn.inv hp).mul (contDiff_fst.comp_contDiffOn ((hJ.comp
      ((contDiff_const.add (contDiff_id.pow d)).contDiffOn.prodMk hf') hF).clm_apply
        ((h1.mul contDiff_const).prodMk contDiff_const).contDiffOn))
  have hBp : ∀ t ∈ D, ∀ v, p t * B t v = (J (x₀ + t ^ d, f t) (p t * v, 0)).1 := fun t ht v => by
    rw [hB, mul_inv_cancel_left₀ (hp t ht)]
  have hBe : ∀ t ∈ D, ∀ v, J (x₀ + t ^ d, f t) (p t * v, fderiv ℝ f t v) =
      (p t * B t v, fderiv ℝ f t (B t v)) := fun t ht v => by
    obtain ⟨w, hw⟩ := h t ht v
    have h1 : B t v = w := mul_left_cancel₀ (hp t ht) <| by
      have h2 : (p t * v, fderiv ℝ f t v) = (p t * v, 0) + (0, fderiv ℝ f t v) := by simp
      rw [h2, map_add, hv _ (hF t ht)] at hw
      simpa [hBp t ht] using congrArg Prod.fst hw
    rw [h1, hw]
  set A := D.piecewise B fun _ => I • .id ℝ ℂ
  have hA : ∀ t ∈ D, A t = B t := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hA' : ∀ t ∉ D, A t = I • .id ℝ ℂ := fun t ht => piecewise_eq_of_notMem _ _ _ ht
  refine ⟨A, fun v => (hBs.continuousOn.measurable_piecewise continuousOn_const
    hD.measurableSet).apply_continuousLinearMap v, fun t v => ?_, fun t v => ?_, hBs.congr hA,
    fun t ht v => by rw [hA t ht, hBe t ht]⟩
  · by_cases ht : t ∈ D
    · have h1 := hK.apply_apply _ (hF t ht) (p t * v, fderiv ℝ f t v)
      rw [hBe t ht, hBe t ht] at h1
      rw [hA t ht]
      exact mul_left_cancel₀ (hp t ht) (by simpa using congrArg Prod.fst h1)
    · simp [hA' t ht, ← mul_assoc]
  · by_cases ht : t ∈ D
    · have h1 := (norm_fst_le _).trans (hK.norm_sub_smul_le _ (hF t ht) (p t * v, 0))
      refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 (hp t ht))
      rw [hA t ht, ← norm_mul, mul_sub, hBp t ht]
      simpa [mul_left_comm, mul_div_assoc,
        max_eq_left (mul_nonneg (norm_nonneg (p t)) (norm_nonneg v))] using h1
    · simp [hA' t ht, div_nonneg]

/-- The area spanned by two vectors when the second is nearly `i` times the first. -/
private theorem sq_norm_le_im {u w : ℂ} (h : ‖w - I * u‖ ≤ ‖u‖ / 8) :
    7 / 8 * ‖u‖ ^ 2 ≤ (conj u * w).im := by
  have h1 := (abs_im_le_norm (conj u * (w - I * u))).trans_eq (norm_mul _ _)
  rw [RCLike.norm_conj, mul_sub, mul_left_comm, conj_mul', sub_im, ← ofReal_pow, I_mul_im,
    ofReal_re] at h1
  nlinarith [abs_le.1 h1, norm_nonneg u]

/-- The norm of a nearly holomorphic linear map. -/
private theorem sq_norm_le_det {L : ℂ →L[ℝ] ℂ} (h : ‖L I - I * L 1‖ ≤ ‖L 1‖ / 8) :
    ‖L‖ ^ 2 ≤ 2 * |L.det| := by
  have h1 : ‖L‖ ≤ 9 / 8 * ‖L 1‖ := L.opNorm_le_bound (by positivity) fun v => by
    have h2 : L v = v * L 1 + v.im * (L I - I * L 1) := by
      rw [apply_eq_re_im L v]
      linear_combination (re_add_im v) * L 1
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    nlinarith [abs_im_le_norm v, norm_nonneg v, mul_le_mul (abs_im_le_norm v) h (norm_nonneg _)
      (norm_nonneg v)]
  have h3 : (conj (L 1) * L I).im = L.det := by
    rw [det_eq_re_im]
    simp
    ring
  have h4 := h3 ▸ sq_norm_le_im h
  nlinarith [le_abs_self L.det, norm_nonneg L, norm_nonneg (L 1)]

/-- **Branches are holomorphic discs**: the graph over a covering of a punctured disc has a
holomorphic parameter. -/
theorem exists_holomorphic_parameter (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W)
    (hK : IsNearlyStandard J K W) (hv : ∀ p ∈ W, ∀ z, J p (0, z) = (0, I * z)) (hρ : 0 < ρ)
    (hd : 0 < d) (hf : ContinuousOn f (ball 0 ρ)) (hf' : ContDiffOn ℝ ∞ f (ball 0 ρ \ {0}))
    (hE : IntegrableOn (fun t => ‖fderiv ℝ f t‖ ^ 2) (ball 0 ρ))
    (hFW : ∀ t ∈ ball (0 : ℂ) ρ, (x₀ + t ^ d, f t) ∈ W) (h : ∀ t ∈ ball (0 : ℂ) ρ \ {0}, ∀ v, ∃ w,
      J (x₀ + t ^ d, f t) (d * t ^ (d - 1) * v, fderiv ℝ f t v) =
        (d * t ^ (d - 1) * w, fderiv ℝ f t w)) :
    ∃ χ : ℂ → ℂ, ContinuousOn χ (ball 0 1) ∧ InjOn χ (ball 0 1) ∧ χ 0 = 0 ∧
      MapsTo χ (ball 0 1) (ball 0 ρ) ∧ (∀ U ∈ 𝓝 (0 : ℂ), χ '' U ∈ 𝓝 0) ∧
      ContDiffOn ℝ ∞ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) (ball 0 1) ∧ ∀ ζ ∈ ball (0 : ℂ) 1,
        (ζ ≠ 0 → fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ 1 ≠ 0) ∧
        fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ I =
          J (x₀ + χ ζ ^ d, f (χ ζ)) (fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ 1) := by
  obtain ⟨A, hAm, hA2, hAI, hAs, hAJ⟩ := exists_structure hJ hK hv hd hf' hFW h
  have hD : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨χ, hχ0, hχρ, hχs, hχd⟩ := exists_parameter (K := 2) hAm hA2
    (fun t v hv => (mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hv) 2)).trans_le
      (sq_norm_le_im (hAI t v))) (fun t => (A t).opNorm_le_bound two_pos.le fun v => by
        have h1 := norm_le_norm_add_norm_sub' (A t v) (I * v)
        rw [norm_mul, norm_I, one_mul] at h1
        linarith [hAI t v, norm_nonneg v]) hD hAs hρ
  have hB : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hχD : MapsTo χ (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) ρ \ {0}) := fun ζ hζ =>
    ⟨hχρ hζ.1, fun h => hζ.2 (χ.injective (h.trans hχ0.symm))⟩
  have hχ' : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, HasFDerivAt χ (fderiv ℝ χ ζ) ζ := fun ζ hζ =>
    ((hχs.contDiffAt ((hD.preimage χ.continuous).mem_nhds (hχD hζ))).differentiableAt
      (by simp)).hasFDerivAt
  have hd' : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ∀ v, fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ v =
      (d * χ ζ ^ (d - 1) * fderiv ℝ χ ζ v, fderiv ℝ f (χ ζ) (fderiv ℝ χ ζ v)) := fun ζ hζ v => by
    have h1 : HasFDerivAt (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) _ ζ :=
      ((HasFDerivAt.pow (hχ' ζ hζ) d).const_add x₀).prodMk (((hf'.contDiffAt (hD.mem_nhds
        (hχD hζ))).differentiableAt (by simp)).hasFDerivAt.comp ζ (hχ' ζ hζ))
    rw [h1.fderiv]
    simp
  have hc : ContinuousOn (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) (ball 0 1) :=
    (continuous_const.add (χ.continuous.pow d)).continuousOn.prodMk
      (hf.comp χ.continuous.continuousOn hχρ)
  have hs : ContDiffOn ℝ ∞ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) (ball 0 1 \ {0}) :=
    (contDiffOn_const.add ((hχs.mono hχD).pow d)).prodMk (hf'.comp (hχs.mono hχD) hχD)
  have hi : IntegrableOn (fun ζ => ‖fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ‖ ^ 2)
      (ball 0 1) := by
    set M := d * ρ ^ (d - 1)
    have h1 : IntegrableOn (fun t => M ^ 2 + ‖fderiv ℝ f t‖ ^ 2) (χ '' (ball 0 1 \ {0})) :=
      ((integrableOn_const measure_ball_lt_top.ne).add hE).mono_set
        ((mapsTo_iff_image_subset.1 hχD).trans sdiff_subset)
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hB.measurableSet
      (fun ζ hζ => (hχ' ζ hζ).hasFDerivWithinAt) χ.injective.injOn] at h1
    rw [← integrableOn_congr_set_ae (sdiff_null_ae_eq_self (measure_singleton 0))]
    refine (h1.const_mul 4).mono' ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with ζ hζ
    have h2 := sq_norm_le_det ((hχd ζ (hχD hζ)).2 ▸ hAI (χ ζ) (fderiv ℝ χ ζ 1))
    set L := fderiv ℝ χ ζ
    have hM : 0 ≤ M := by positivity
    have h3 : ‖fderiv ℝ (fun ζ => (x₀ + χ ζ ^ d, f (χ ζ))) ζ‖ ≤
        (M + ‖fderiv ℝ f (χ ζ)‖) * ‖L‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [hd' ζ hζ, mul_assoc (M + _), add_mul]
      refine (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        simp only [M]
        gcongr
        · exact (mem_ball_zero_iff.1 (hχD hζ).1).le
        · exact L.le_opNorm v
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact L.le_opNorm v)
    rw [Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
    calc _ ≤ ((M + ‖fderiv ℝ f (χ ζ)‖) * ‖L‖) ^ 2 := by gcongr
      _ ≤ 2 * (M ^ 2 + ‖fderiv ℝ f (χ ζ)‖ ^ 2) * (2 * |L.det|) := by
        rw [mul_pow]
        gcongr
        exact add_sq_le
      _ = _ := by ring
  obtain ⟨h1, h2⟩ := contDiffOn_of_diff_zero hW hJ hK.apply_apply isOpen_ball hc
    (fun ζ hζ => hFW _ (hχρ hζ)) hs
    (fun ζ hζ => by rw [hd' ζ hζ, hd' ζ hζ, hAJ _ (hχD hζ), (hχd ζ (hχD hζ)).2]) hi
  refine ⟨χ, χ.continuous.continuousOn, χ.injective.injOn, hχ0, hχρ, fun U hU =>
    hχ0 ▸ χ.isOpenMap.image_mem_nhds hU, h1, fun ζ hζ => ⟨fun h0 h3 => ?_, h2 ζ hζ⟩⟩
  rw [hd' ζ ⟨hζ, h0⟩] at h3
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') (pow_ne_zero _ (hχD ⟨hζ, h0⟩).2))
    (hχd ζ (hχD ⟨hζ, h0⟩)).1 (congrArg Prod.fst h3)

end EmbeddedContact
