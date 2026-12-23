/-
Lower bounds of tamed Cauchy-Riemann operators on sections of class `W^{1,p}`.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.CR.StripBound

/-!
# Tamed operators are bounded below

The bound in frames and the estimate of the strip bound the jets of smooth compactly supported
maps, real on both edges, by the operator, and so, by density, those of all sections.  Hence the
operator `u_s + i u_t + S u` of the constant strip at a transverse intersection point is bounded
below on the space of sections with real boundary values, also when the structures vary along the
strip; the translation invariant case is the one of the ends.

## Main results

* `FloerAnalysis.CR.exists_norm_le_crOperator_of_tamed`: the lower bound.
* `FloerAnalysis.CR.exists_norm_le_crOperator_of_frames`: the translation invariant case.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ω : E →L[ℝ] E →L[ℝ] ℝ} {E₀ E₁ : Submodule ℝ E} {M a b m c : ℝ}

/-- **Tamed operators are bounded below.** Under the hypotheses of the bound in frames the operator
`u ↦ u_s + i u_t + S u` on sections with real boundary values is bounded below, for `2 < p < ∞`. -/
theorem exists_norm_le_crOperator_of_tamed {J : ℝ × ℝ → E →L[ℝ] E}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] E} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hp : 2 < p) (hp' : p ≠ ∞) (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ E₀, ∀ w ∈ E₀, ω v w = 0) (h₁ : ∀ v ∈ E₁, ∀ w ∈ E₁, ω v w = 0) (hF : E₀ ⊓ E₁ = ⊥)
    (hJ : Continuous J) (hM : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖J x‖ ≤ M) (hc : 0 < c)
    (htame : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J x v))
    (hG : ContDiff ℝ 1 G)
    (hGb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖G x‖ ≤ a ∧ ‖fderiv ℝ G x‖ ≤ a)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, ‖v‖ ≤ m * ‖G x v‖) (hm0 : 0 ≤ m)
    (hJG : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, J x (G x v) = G x (Complex.I • v))
    (hG₀ : ∀ t, ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G (0, t) v ∈ E₀)
    (hG₁ : ∀ t, ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G (1, t) v ∈ E₁) (hS : Continuous S)
    (hSb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S x‖ ≤ b)
    (hGS : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      G x (S x v) = fderiv ℝ G x (1, 0) v + J x (fderiv ℝ G x (0, 1) v)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p,
        ‖ξ‖ ≤ C * ‖crOperator S ξ‖ := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 2 < q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, by simpa using (ENNReal.toReal_lt_toReal (by simp) hp').2 hp,
      (ENNReal.ofReal_toReal hp').symm⟩
  have hq0 : 0 < q := by linarith
  have ha0 : 0 ≤ b := (norm_nonneg _).trans (hSb 0 ⟨by simp, trivial⟩)
  obtain ⟨L, hL, hstrip⟩ := exists_integral_rpow_fderiv_le_strip d hq.le ha0
  obtain ⟨C, hC, hmain⟩ := exists_integral_rpow_le_frames hω h₀ h₁ hF hJ hM hc htame hG hGb hm hm0 hJG
    hG₀ hG₁ hS hGS hq (show 0 < 1 / (2 * (1 + L)) by positivity)
  set K : ℝ := (1 + L) * (2 * C + 1) + L
  refine ⟨_, NNReal.coe_nonneg ((2 ^ q * K) ^ q⁻¹).toNNReal, norm_le_crOperator_of_smooth hp' (A := S)
    hS.continuousOn ⟨b, hSb⟩ fun u hu huc hb => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hd : Continuous (fderiv ℝ u) := hu1.continuous_fderiv one_ne_zero
  set Du : ℝ × ℝ → Fin d → ℂ :=
    fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) + S x (u x)
  have hDc : Continuous Du :=
    (show Continuous fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) by fun_prop).add
      (hS.clm_apply hu.continuous)
  have hDs : HasCompactSupport Du := by
    refine HasCompactSupport.of_support_subset_isCompact
      (huc.isCompact.union (huc.fderiv ℝ).isCompact) fun x hx => ?_
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact hx (by simp [Du, image_eq_zero_of_notMem_tsupport hn.1,
      image_eq_zero_of_notMem_tsupport hn.2])
  set j : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
    fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))
  have hjc : Continuous j :=
    hu.continuous.prodMk ((hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const))
  have hjs : HasCompactSupport j := by
    refine HasCompactSupport.of_support_subset_isCompact
      (huc.isCompact.union (huc.fderiv ℝ).isCompact) fun x hx => ?_
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact hx (by simp [j, image_eq_zero_of_notMem_tsupport hn.1,
      image_eq_zero_of_notMem_tsupport hn.2])
  set Ω : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set U := ∫ x in Ω, ‖u x‖ ^ q
  set U' := ∫ x in Ω, ‖fderiv ℝ u x‖ ^ q
  set D := ∫ x in Ω, ‖Du x‖ ^ q
  have hU' : U' ≤ L * (D + U) :=
    hstrip S u hS hSb hu1 huc hb
  have hUD : U ≤ 1 / (2 * (1 + L)) * (U + U') + C * D := hmain u hu1 huc hb
  have hD0 : 0 ≤ D := integral_nonneg fun x => by positivity
  have h5 : U + U' ≤ K * D := by
    have h6 : U ≤ (U + D) / 2 + C * D := by
      refine hUD.trans (add_le_add ?_ le_rfl)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith
  have h7 : ∫ x in Ω, ‖j x‖ ^ q ≤ 2 ^ q * ((1 : ℝ) ^ q * U + (1 : ℝ) ^ q * U') :=
    integral_rpow_le_of_norm_le hjc hjs hu.continuous huc hd (huc.fderiv ℝ) zero_le_one zero_le_one
      hq0 fun x _ => by
        have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ u x v‖ ≤ ‖fderiv ℝ u x‖ := fun v hv =>
          ((fderiv ℝ u x).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
        simp only [j, Prod.norm_def, one_mul]
        refine max_le (le_add_of_nonneg_right (norm_nonneg _))
          (max_le ((hv _ ?_).trans (le_add_of_nonneg_left (norm_nonneg _)))
            ((hv _ ?_).trans (le_add_of_nonneg_left (norm_nonneg _)))) <;> simp [Prod.norm_def]
  simp only [Real.one_rpow, one_mul] at h7
  have hj0 : 0 ≤ ∫ x in Ω, ‖j x‖ ^ q := integral_nonneg fun x => by positivity
  have hK0 : 0 ≤ K := by positivity
  rw [eLpNorm_window_eq hjc hjs hq0, eLpNorm_window_eq hDc hDs hq0, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.mul_rpow (by positivity) hD0]
  refine Real.rpow_le_rpow hj0 (h7.trans ?_) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- **Translation invariant operators are bounded below.** The case of structures and frames that
do not depend on the time. -/
theorem exists_norm_le_crOperator_of_frames {J : ℝ → E →L[ℝ] E}
    {G : ℝ → (Fin d → ℂ) →L[ℝ] E} {S : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hp : 2 < p) (hp' : p ≠ ∞)
    (hω : ∀ v w, ω v w = -ω w v) (h₀ : ∀ v ∈ E₀, ∀ w ∈ E₀, ω v w = 0)
    (h₁ : ∀ v ∈ E₁, ∀ w ∈ E₁, ω v w = 0) (hF : E₀ ⊓ E₁ = ⊥) (hJ : Continuous J) (hc : 0 < c)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J s v)) (hG : ContDiff ℝ 1 G)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (G s))
    (hJG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, J s (G s v) = G s (Complex.I • v))
    (hG₀ : ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G 0 v ∈ E₀)
    (hG₁ : ∀ v : Fin d → ℂ, (∀ k, (v k).im = 0) → G 1 v ∈ E₁) (hS : Continuous S)
    (hGS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, G s (S s v) = deriv G s v) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p,
        ‖ξ‖ ≤ C * ‖crOperator (fun x => S x.1) ξ‖ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJ.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨a', ha'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨m, hm0, hm⟩ := exists_norm_le_frames hG.continuous hinj
  have hd : ∀ x, fderiv ℝ (fun y : ℝ × ℝ => G y.1) x =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv G x.1) := fun x =>
    (((hG.differentiable one_ne_zero x.1).hasDerivAt.hasFDerivAt.comp x
      hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun w => by simp)).fderiv
  exact exists_norm_le_crOperator_of_tamed hp hp' hω h₀ h₁ hF (J := fun x => J x.1)
    (G := fun x => G x.1) (S := fun x => S x.1) (hJ.comp continuous_fst)
    (fun x hx => hM x.1 hx.1) hc (fun x hx => htame x.1 hx.1) (hG.comp contDiff_fst)
    (a := max a a') (fun x hx => ⟨(ha x.1 hx.1).trans (le_max_left _ _), by
      rw [hd, ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans
        ((ha' x.1 hx.1).trans (le_max_right _ _))⟩)
    (fun x hx => hm x.1 hx.1) hm0 (fun x hx => hJG x.1 hx.1) (fun _ => hG₀) (fun _ => hG₁)
    (hS.comp continuous_fst) (fun x hx => hb x.1 hx.1) fun x hx v => by
      simpa [hd] using hGS x.1 hx.1 v

end FloerAnalysis.CR
