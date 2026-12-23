import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Haberland

/-!
# The Petersson product of cusp forms of weight two is positive definite

## Main results

* `ComplementaryLemmas.Haberland.peterssonProduct_self_pos`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped Topology Real ComplexConjugate MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- A decaying function that vanishes in the open half strip vanishes on the upper half plane. -/
theorem IsDecaying.eq_zero_of_strip {F : ℂ → ℂ} (hF : IsDecaying F)
    (h : ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∀ t : ℝ, 0 < t → F (arcPoint x t) = 0) {z : ℂ}
    (hz : 0 < z.im) : F z = 0 := by
  have ha : AnalyticOnNhd ℂ F {z | 0 < z.im} := hF.differentiableOn.analyticOnNhd isOpen_im_pos
  refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_im_pos
    (z₀ := 2 * I) (by simp) ?_ hz
  have h1 : ∀ᶠ w : ℂ in 𝓝 (2 * I), w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ 1 < w.im :=
    ((Complex.continuous_re.continuousAt.eventually_mem (Ioo_mem_nhds (by simp) (by simp))).and
      (Complex.continuous_im.continuousAt.eventually_const_lt (by simp)))
  filter_upwards [h1] with w hw
  have h2 : √(1 - w.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg w.re])
  have h3 : arcPoint w.re (w.im - √(1 - w.re ^ 2)) = w := Complex.ext (by simp) (by simp)
  rw [← h3]
  exact h _ hw.1 _ (by linarith [hw.2])

/-- The integral of the square of the absolute value of a decaying function over the half strip is
positive, unless the function is zero. -/
theorem IsDecaying.integral_pos {F : ℂ → ℂ} (hF : IsDecaying F) (h : ∃ z : ℂ, 0 < z.im ∧ F z ≠ 0) :
    0 < ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ), normSq (F (arcPoint p.1 p.2)) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ normSq (F (arcPoint p.1 p.2)))
      (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici 0) := by
    have h1 := (integrableOn_strip hF hF (m := fun _ ↦ 1) continuousOn_const).re
    refine h1.congr (ae_of_all _ fun p ↦ ?_)
    simp [mul_conj]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p ↦ normSq_nonneg _) hint]
  obtain ⟨x, hx, t, ht, hxt⟩ : ∃ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∃ t : ℝ, 0 < t ∧
      F (arcPoint x t) ≠ 0 := by
    by_contra! hc
    obtain ⟨z, hz, hz'⟩ := h
    exact hz' (hF.eq_zero_of_strip hc hz)
  have hopen : IsOpen (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ F (arcPoint p.1 p.2))
      (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioi (0 : ℝ)) :=
    hF.differentiableOn.continuousOn.comp continuous_arcPoint.continuousOn fun p hp ↦
      arcPoint_im_pos (Ioo_subset_Icc_self hp.1) (le_of_lt hp.2)
  have hU := hcont.isOpen_inter_preimage hopen isOpen_compl_singleton (t := {0}ᶜ)
  refine (hU.measure_pos volume ⟨(x, t), ⟨hx, ht⟩, hxt⟩).trans_le (measure_mono ?_)
  rintro p ⟨hp, hp'⟩
  exact ⟨fun h0 ↦ hp' (normSq_eq_zero.1 h0), Ioo_subset_Icc_self hp.1, mem_Ici.2 hp.2.le⟩

/-- **The Petersson product is positive definite** on the cusp forms of weight two. -/
theorem peterssonProduct_self_pos {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    {f : CuspForm Γ 2} (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ CuspForm.peterssonProduct Γ 2 f f = r := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ))
  refine ⟨∑ q : SL(2, ℤ) ⧸ Γ.comap (mapGL ℝ), ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
    normSq (deriv (verticalIntegral (⇑f ∣[(2 : ℤ)] q.out⁻¹)) (arcPoint p.1 p.2)),
    Finset.sum_pos (fun q _ ↦ ?_) Finset.univ_nonempty, ?_⟩
  · have h1 := hasDecayingPrimitive_slash f q.out⁻¹
    refine h1.isDecaying.deriv.integral_pos ?_
    by_contra! hc
    have h2 : ⇑f ∣[(2 : ℤ)] q.out⁻¹ = 0 := funext fun τ ↦ by
      have h3 := hc τ τ.im_pos
      rwa [(h1.hasDerivAt τ.im_pos).deriv, ofComplex_apply] at h3
    exact hf (DFunLike.coe_injective ((SlashAction.slash_eq_zero_iff _ _ _).1 h2))
  · rw [peterssonProduct_eq_finsum_integral, finsum_eq_sum_of_fintype, ofReal_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← integral_complex_ofReal]
    simp only [mul_conj]

end ComplementaryLemmas.Haberland
