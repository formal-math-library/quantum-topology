import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Decaying
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.Modular

/-!
# Coordinates on the standard fundamental domain of the modular group

The standard fundamental domain of `SL(2, ℤ)` lies above the unit circle over the abscissas
`-1/2 ≤ x ≤ 1/2`.  In the coordinates `(x, t)`, `t` the height above the circle, it is a half strip
with straight sides, and the integral of a function for the invariant measure is an iterated
integral.

## Main results

* `ComplementaryLemmas.Haberland.setIntegral_fd_eq`
* `ComplementaryLemmas.Haberland.integrableOn_strip`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate NNReal

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The point at height `t` above the unit circle over the abscissa `x`. -/
def arcPoint (x t : ℝ) : ℂ := x + ((√(1 - x ^ 2) + t : ℝ) : ℂ) * I

/-- The real part of `arcPoint x t` is `x`. -/
@[simp]
theorem arcPoint_re (x t : ℝ) : (arcPoint x t).re = x := by
  simp [arcPoint]

/-- The imaginary part of `arcPoint x t` is the height of the circle plus `t`. -/
@[simp]
theorem arcPoint_im (x t : ℝ) : (arcPoint x t).im = √(1 - x ^ 2) + t := by
  simp [arcPoint]

/-- Over `-1/2 ≤ x ≤ 1/2` the unit circle has height at least `1/2`. -/
theorem half_le_sqrt {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : 1 / 2 ≤ √(1 - x ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [hx.1, hx.2]

/-- Over `-1/2 ≤ x ≤ 1/2` the point at height `t` has imaginary part at least `1/2 + t`. -/
theorem half_add_le_arcPoint_im {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    1 / 2 + t ≤ (arcPoint x t).im := by
  rw [arcPoint_im]
  linarith [half_le_sqrt hx]

/-- The points of the half strip lie in the upper half plane. -/
theorem arcPoint_im_pos {x t : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (ht : 0 ≤ t) :
    0 < (arcPoint x t).im := by
  linarith [half_add_le_arcPoint_im hx t]

/-- The coordinates depend continuously on both variables. -/
theorem continuous_arcPoint : Continuous fun p : ℝ × ℝ ↦ arcPoint p.1 p.2 := by
  unfold arcPoint
  fun_prop

/-- The map from the coordinates to the plane preserves the area. -/
theorem measurePreserving_arcPoint :
    MeasurePreserving (fun p : ℝ × ℝ ↦ arcPoint p.1 p.2) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, √(1 - p.1 ^ 2) + p.2)) volume volume := by
    refine MeasurePreserving.skew_product (g := fun x y ↦ √(1 - x ^ 2) + y)
      (MeasurePreserving.id volume) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    exact (measurePreserving_add_left volume (√(1 - x ^ 2))).map_eq
  have h2 : (fun p : ℝ × ℝ ↦ arcPoint p.1 p.2) =
      measurableEquivRealProd.symm ∘ fun p : ℝ × ℝ ↦ (p.1, √(1 - p.1 ^ 2) + p.2) := by
    ext1 p
    apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  rw [h2]
  exact (volume_preserving_equiv_real_prod.symm _).comp h

/-- The map from the coordinates to the plane is a measurable embedding. -/
theorem measurableEmbedding_arcPoint :
    MeasurableEmbedding fun p : ℝ × ℝ ↦ arcPoint p.1 p.2 := by
  refine continuous_arcPoint.measurableEmbedding fun p q h ↦ ?_
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [arcPoint_re, arcPoint_im] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (add_left_cancel h2)

/-- In the coordinates the standard fundamental domain is the half strip. -/
theorem arcPoint_preimage_fd :
    (fun p : ℝ × ℝ ↦ arcPoint p.1 p.2) ⁻¹' (UpperHalfPlane.coe '' ModularGroup.fd) =
      Icc (-(1 / 2)) (1 / 2) ×ˢ Ici 0 := by
  ext ⟨x, t⟩
  simp only [mem_preimage, mem_image, mem_prod, mem_Ici]
  constructor
  · rintro ⟨τ, ⟨h1, h2⟩, h3⟩
    have hre : τ.re = x := by rw [← coe_re, h3, arcPoint_re]
    have him : τ.im = √(1 - x ^ 2) + t := by rw [← coe_im, h3, arcPoint_im]
    have hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by rw [← hre]; exact abs_le.1 h2
    refine ⟨hx, ?_⟩
    rw [normSq_apply, coe_re, coe_im, hre] at h1
    have h4 : √(1 - x ^ 2) ≤ τ.im := Real.sqrt_le_iff.2 ⟨τ.im_pos.le, by nlinarith⟩
    linarith
  · rintro ⟨hx, ht⟩
    refine ⟨⟨arcPoint x t, arcPoint_im_pos hx ht⟩, ⟨?_, ?_⟩, rfl⟩
    · change 1 ≤ normSq (arcPoint x t)
      have h1 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      rw [normSq_apply, arcPoint_re, arcPoint_im]
      nlinarith [half_le_sqrt hx]
    · change |(arcPoint x t).re| ≤ 1 / 2
      rw [arcPoint_re]
      exact abs_le.2 hx

/-- **The invariant measure on the fundamental domain.**  The integral over the standard fundamental
domain of a function of the form `u(τ) (im τ)²` for the invariant measure is the integral of `u`
over the half strip. -/
theorem setIntegral_fd_eq (u : ℂ → ℂ) :
    ∫ τ in ModularGroup.fd, u τ * (τ.im : ℂ) ^ 2 =
      ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ), u (arcPoint p.1 p.2) := by
  have hmeas : MeasurableSet ModularGroup.fd := ModularGroup.isClosed_fd.measurableSet
  have hρ : Measurable fun z : ℍ ↦ ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) := by
    have h1 : Measurable fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le :=
      continuous_im.measurable.subtype_mk
    exact (h1.const_div 1).pow_const 2
  rw [volume_def, setIntegral_withDensity_eq_setIntegral_smul hρ _ hmeas]
  have h2 : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have h3 : ∀ τ : ℍ, ((1 / NNReal.mk τ.im τ.im_pos.le : ℝ≥0) ^ 2) • (u τ * (τ.im : ℂ) ^ 2) =
      u τ := by
    intro τ
    have h4 : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.2 τ.im_ne_zero
    rw [NNReal.smul_def, real_smul]
    push_cast
    field_simp
  simp_rw [h3]
  rw [← h2.setIntegral_image_emb measurableEmbedding_coe u,
    Measure.restrict_restrict_of_subset (image_subset_range _ _),
    ← measurePreserving_arcPoint.setIntegral_preimage_emb measurableEmbedding_arcPoint,
    arcPoint_preimage_fd]

/-- The product of a decaying function and the conjugate of a decaying function decays exponentially
in the height `t`, uniformly in the abscissa. -/
theorem exists_norm_mul_conj_le {A B : ℂ → ℂ} (hA : IsDecaying A) (hB : IsDecaying B) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ t : ℝ, 0 ≤ t →
      ‖A (arcPoint x t) * conj (B (arcPoint x t))‖ ≤ K * Real.exp (-c * t) := by
  obtain ⟨c, hc, C, hC, h1⟩ := hA.exists_bound (1 / 2) (by norm_num)
  obtain ⟨d, hd, D, hD, h2⟩ := hB.exists_bound (1 / 2) (by norm_num)
  refine ⟨c, hc, C * D, by positivity, fun x hx t ht ↦ ?_⟩
  have h3 := half_add_le_arcPoint_im hx t
  have h4 : ‖A (arcPoint x t)‖ ≤ C * Real.exp (-c * t) :=
    (h1 _ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC)
  have h5 : ‖B (arcPoint x t)‖ ≤ D := by
    refine (h2 _ (by linarith)).trans (mul_le_of_le_one_right hD ?_)
    exact Real.exp_le_one_iff.2 (by nlinarith)
  rw [norm_mul, norm_conj]
  calc ‖A (arcPoint x t)‖ * ‖B (arcPoint x t)‖ ≤ C * Real.exp (-c * t) * D := by gcongr
    _ = _ := by ring

/-- The product of a decaying function and the conjugate of a decaying function is continuous on the
half strip. -/
theorem continuousOn_mul_conj {A B : ℂ → ℂ} (hA : IsDecaying A) (hB : IsDecaying B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ A (arcPoint p.1 p.2) * conj (B (arcPoint p.1 p.2)))
      (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici 0) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ arcPoint p.1 p.2)
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ)) {z | 0 < z.im} := fun p hp ↦
    arcPoint_im_pos hp.1 hp.2
  exact (hA.differentiableOn.continuousOn.comp continuous_arcPoint.continuousOn hmaps).mul
    (continuous_conj.comp_continuousOn
      (hB.differentiableOn.continuousOn.comp continuous_arcPoint.continuousOn hmaps))

/-- A product of a decaying function, the conjugate of a decaying function and a continuous function
of the abscissa is integrable over the half strip. -/
theorem integrableOn_strip {A B : ℂ → ℂ} (hA : IsDecaying A) (hB : IsDecaying B) {m : ℝ → ℂ}
    (hm : ContinuousOn m (Icc (-(1 / 2)) (1 / 2))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ m p.1 * (A (arcPoint p.1 p.2) * conj (B (arcPoint p.1 p.2))))
      (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici 0) := by
  obtain ⟨c, hc, K, hK, h1⟩ := exists_norm_mul_conj_le hA hB
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hmeas : MeasurableSet (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ)) :=
    measurableSet_Icc.prod measurableSet_Ici
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ (M * K) * Real.exp (-c * p.2))
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mul_prod (f := fun _ ↦ M * K) (g := fun t ↦ Real.exp (-c * t)) ?_ ?_
    · exact integrable_const _
    · exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (exp_neg_integrableOn_Ioi 0 hc)
  refine hint.mono' ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable
      ((hm.comp continuous_fst.continuousOn fun p hp ↦ hp.1).mul (continuousOn_mul_conj hA hB))
      hmeas
  · refine (ae_restrict_iff' hmeas).2 (ae_of_all _ fun p hp ↦ ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hM _ hp.1) (h1 _ hp.1 _ hp.2) (norm_nonneg _) hM0

/-- Along each vertical side of the half strip the product of a decaying function and the conjugate
of a decaying function is integrable. -/
theorem integrableOn_vertical {A B : ℂ → ℂ} (hA : IsDecaying A) (hB : IsDecaying B) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    IntegrableOn (fun t : ℝ ↦ A (arcPoint x t) * conj (B (arcPoint x t))) (Ioi 0) := by
  obtain ⟨c, hc, K, hK, h1⟩ := exists_norm_mul_conj_le hA hB
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul K).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_mul_conj hA hB).comp (f := fun t : ℝ ↦ (x, t)) (by fun_prop)
      fun t ht ↦ ⟨hx, mem_Ici.2 (mem_Ioi.1 ht).le⟩
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht ↦ h1 x hx t (le_of_lt ht))

/-- Along each vertical line of the half strip the product of a decaying function and the conjugate
of a decaying function tends to zero. -/
theorem tendsto_mul_conj {A B : ℂ → ℂ} (hA : IsDecaying A) (hB : IsDecaying B) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    Tendsto (fun t : ℝ ↦ A (arcPoint x t) * conj (B (arcPoint x t))) atTop (𝓝 0) := by
  obtain ⟨c, hc, K, hK, h1⟩ := exists_norm_mul_conj_le hA hB
  have h2 : Tendsto (fun t : ℝ ↦ K * Real.exp (-c * t)) atTop (𝓝 0) := by
    rw [← mul_zero K]
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul K
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 0] with t ht using h1 x hx t ht

end ComplementaryLemmas.Haberland
