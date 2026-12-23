/-
Weak limits of thick curves over a disc.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.FibreSums

/-!
# Weak limits of thick curves

A subsequence of thick curves over a disc converges weakly to a closed positive current. Its fibres
over the disc are sums of point masses, and its mixed components are given by a slope at these
points. So the limit is the graph of a function with several values that has square integrable
derivatives, up to a part that only sees horizontal vectors.

## Main results

* `EmbeddedContact.IsFibre.integral_sum_le`: Stokes' theorem.
* `EmbeddedContact.IsThickSequence.exists_isWeakCurve`: the weak limits.
-/

open Complex MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {ρ : Measure (ℂ × ℂ)}
  {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {κ : Kernel ℂ ℂ} {y : ℂ → Fin N → ℂ}

namespace IsWeakLimit

/-- The mixed components of the limit are given by the slope. -/
theorem ae_apply_eq (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ) :
    ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → ∀ v w, T p ![(v, 0), (0, w)] =
      T p ![(0, 1), (0, I)] * (conj w * slope (T p) v).im := by
  filter_upwards [hw.ae_apply_apply h, hw.ae_nonneg h] with p h₁ h₀ hp
  exact apply_horizontal_vertical' (h.isNearlyStandard.apply_apply p hp) (h.apply_vertical p hp)
    (h₁ hp) (h₀ hp)

/-- Functions of the slope that grow at most quadratically are integrable. -/
theorem integrableOn_smul (hw : IsWeakLimit R τ ρ T) (h : IsThickSequence J K R N ε Z τ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × ℂ → F} (hf : StronglyMeasurable f)
    {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C * (1 + ‖slope (T p)‖ ^ 2)) :
    IntegrableOn (fun p => T p ![(0, 1), (0, I)] • f p) (ball 0 2 ×ˢ ball 0 R) ρ := by
  have hC₀ : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine (hw.integrable.integrableOn.norm.const_mul (C * (17 / 8))).mono'
    ((hw.integrable_apply _ _).integrableOn.1.smul hf.aestronglyMeasurable)
    ((ae_restrict_iff' isOpen_bidisc.measurableSet).2 ?_)
  filter_upwards [hw.ae_apply_apply h, hw.ae_nonneg h] with p h₁ h₀ hp
  have h₂ := mul_sq_norm_slope_le (h.isNearlyStandard.apply_apply p hp) (h.apply_vertical p hp)
    (h.isNearlyStandard.norm_apply_le hp) (h₁ hp) (h₀ hp)
  have h₃ : 0 ≤ T p ![(0, 1), (0, I)] := by simpa [h.apply_vertical p hp] using h₀ hp (0, 1)
  have h₄ : T p ![(0, 1), (0, I)] ≤ ‖T p‖ := by
    refine (le_abs_self _).trans ?_
    simpa using abs_apply_le (T p) (0, 1) (0, I)
  rw [norm_smul, Real.norm_of_nonneg h₃]
  refine (mul_le_mul_of_nonneg_left (hC p) h₃).trans ?_
  nlinarith

end IsWeakLimit

/-- The norm of a vector in a graph. -/
theorem norm_graph_le (Y : ℂ →L[ℝ] ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖((v, Y v) : ℂ × ℂ)‖ ≤ max 1 ‖Y‖ := by
  rw [Prod.norm_def, hv]
  exact max_le_max le_rfl (by simpa [hv] using Y.le_opNorm v)

/-- The values of a bilinear form at a graph. -/
theorem norm_apply_graph_sub_le (B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) (Y : ℂ →L[ℝ] ℂ) :
    ‖B (1, Y 1) (I, Y I) - B (I, Y I) (1, Y 1)‖ ≤ 2 * ‖B‖ * (1 + ‖Y‖ ^ 2) := by
  have h₂ : max 1 ‖Y‖ * max 1 ‖Y‖ ≤ 1 + ‖Y‖ ^ 2 := by
    rcases max_choice 1 ‖Y‖ with h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖Y‖]
  have h₃ (v w : ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖B (v, Y v) (w, Y w)‖ ≤ ‖B‖ * (1 + ‖Y‖ ^ 2) := by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (norm_graph_le Y hv) (norm_graph_le Y hw)
      (norm_nonneg _)
      (by positivity)).trans h₂) (norm_nonneg B)
  refine (norm_sub_le _ _).trans ?_
  linarith [h₃ 1 I (by simp) (by simp), h₃ I 1 (by simp) (by simp)]

/-- **Stokes' theorem** for the fibres, as an inequality. -/
theorem IsFibre.integral_sum_le (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) {β : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hβ : ContDiff ℝ 1 β)
    (hc : HasCompactSupport β) (hs : tsupport β ⊆ ball 0 2 ×ˢ ball 0 R)
    (h₀ : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ‖p.2‖ ≤ 1 →
      0 ≤ fderiv ℝ β p (0, 1) (0, I) - fderiv ℝ β p (0, I) (0, 1)) :
    IntegrableOn (fun x => ∑ i, (fderiv ℝ β (x, y x i) (1, slope (T (x, y x i)) 1)
        (I, slope (T (x, y x i)) I) - fderiv ℝ β (x, y x i) (I, slope (T (x, y x i)) I)
          (1, slope (T (x, y x i)) 1))) (ball 0 2) ∧
      ∫ x in ball 0 2, ∑ i, (fderiv ℝ β (x, y x i) (1, slope (T (x, y x i)) 1)
        (I, slope (T (x, y x i)) I) - fderiv ℝ β (x, y x i) (I, slope (T (x, y x i)) I)
          (1, slope (T (x, y x i)) 1)) ≤ 0 := by
  have hUm : MeasurableSet (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :=
    isOpen_bidisc.measurableSet
  have hβ' := hβ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hβ'.bounded_above_of_compact_support (hc.fderiv ℝ)
  let f (p : ℂ × ℂ) : ℝ := fderiv ℝ β p (1, slope (T p) 1) (I, slope (T p) I) -
    fderiv ℝ β p (I, slope (T p) I) (1, slope (T p) 1)
  have hf : StronglyMeasurable f := by
    have h₁ : Continuous fun q : (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ) =>
      q.1 (1, q.2 1) (I, q.2 I) - q.1 (I, q.2 I) (1, q.2 1) := by fun_prop
    exact h₁.comp_stronglyMeasurable (hβ'.stronglyMeasurable.prodMk
      (stronglyMeasurable_slope hw.stronglyMeasurable))
  have hfM (p) : ‖f p‖ ≤ 2 * M * (1 + ‖slope (T p)‖ ^ 2) :=
    (norm_apply_graph_sub_le _ _).trans (by gcongr; exact hM p)
  obtain ⟨h₁, h₂⟩ := hκ.integral_sum hw h hf (hw.integrableOn_smul h hf hfM)
  refine ⟨h₁, h₂.trans_le ?_⟩
  obtain ⟨h₃, h₄⟩ := hw.integral_wedge h hβ hc hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R)] at h₄
  · rw [← h₄]
    refine integral_mono_ae (hw.integrableOn_smul h hf hfM) h₃.integrableOn
      ((ae_restrict_iff' hUm).2 ?_)
    filter_upwards [hw.ae_apply_eq h, hw.ae_nonneg h, hw.ae_eq_zero h] with p h₅ h₆ h₇ hp
    rcases le_or_gt ‖p.2‖ 1 with hp₁ | hp₁
    · have h₈ : ‖J p (1, 0) - I • (1, 0)‖ ≤ 1 / 8 := by
        simpa using h.isNearlyStandard.norm_sub_smul_le p hp (1, 0)
      have h₉ := mul_det_slope_le (h.apply_vertical p hp) h₈ (h₆ hp) (h₅ hp)
      rw [wedge_eq (h₅ hp)]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h₉) (h₀ p hp hp₁))
    · simp [h₇ hp hp₁, wedge]
  · intro p hp
    have h₅ : fderiv ℝ β p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hp (hs (tsupport_fderiv_subset ℝ h))
    simp [h₅, wedge]

/-- The slopes are weak derivatives, for real functions and as an inequality. -/
theorem IsFibre.integral_fderiv_le (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ ball 0 2 ×ˢ univ) (v : ℂ) :
    IntegrableOn (fun x => ∑ i, fderiv ℝ g (x, y x i) (v, slope (T (x, y x i)) v)) (ball 0 2) ∧
      ∫ x in ball 0 2, ∑ i, fderiv ℝ g (x, y x i) (v, slope (T (x, y x i)) v) ≤ 0 := by
  obtain ⟨χ, hχ, hχc, hχs, hχ₁⟩ := exists_cutoff h.one_lt
  let c : ℂ × ℂ →L[ℝ] ℝ :=
    imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (conj v) ∘L ContinuousLinearMap.fst ℝ ℂ ℂ
  have hcv (u : ℂ × ℂ) : c u = (conj v * u.1).im := rfl
  let β (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ := (g p * χ p.2) • c
  have hgχ : ContDiff ℝ ∞ fun p : ℂ × ℂ => g p * χ p.2 := hg.mul (hχ.comp contDiff_snd)
  have hβ (p u w : ℂ × ℂ) :
      fderiv ℝ β p u w = fderiv ℝ (fun p : ℂ × ℂ => g p * χ p.2) p u * c w := by
    have h₁ := ((hgχ.differentiable (by simp) p).hasFDerivAt.smul_const c).fderiv
    rw [h₁]
    rfl
  have hβs : tsupport β ⊆ ball 0 2 ×ˢ ball 0 R := by
    have h₁ : tsupport β ⊆ tsupport g ∩ Prod.snd ⁻¹' tsupport χ :=
      closure_minimal (fun p hp => by
        by_contra hp'
        rcases not_and_or.1 hp' with h₁ | h₁
        · exact hp (by simp [β, image_eq_zero_of_notMem_tsupport h₁])
        · exact hp (by simp [β, image_eq_zero_of_notMem_tsupport (x := p.2) h₁]))
        ((isClosed_tsupport g).inter ((isClosed_tsupport χ).preimage continuous_snd))
    exact fun p hp => ⟨(hs (h₁ hp).1).1, hχs (h₁ hp).2⟩
  have key := hκ.integral_sum_le hw h (β := β) ((hgχ.of_le (by simp)).smul contDiff_const)
    hc.mul_right.smul_right hβs fun p _ _ => by simp [hβ, hcv]
  have e (x : ℂ) (i : Fin N) (L : ℂ →L[ℝ] ℂ) :
      fderiv ℝ β (x, y x i) (1, L 1) (I, L I) - fderiv ℝ β (x, y x i) (I, L I) (1, L 1) =
        fderiv ℝ g (x, y x i) (v, L v) := by
    have h₁ : (fun p : ℂ × ℂ => g p * χ p.2) =ᶠ[𝓝 (x, y x i)] g := by
      filter_upwards [continuous_snd.continuousAt.eventually (hχ₁ _ (hκ.norm_le_one x i))] with p hp
      simp [hp]
    have h₂ : ((v, L v) : ℂ × ℂ) = v.re • (1, L 1) + v.im • (I, L I) := by
      have h₃ : L v = v.re • L 1 + v.im • L I := by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [h₃]
      ext <;> simp
    rw [hβ, hβ, h₁.fderiv_eq, h₂, map_add, map_smul, map_smul, hcv, hcv]
    simp
    ring
  simpa only [e] using key

/-- The slopes are weak derivatives. -/
theorem IsFibre.integral_fderiv_eq_zero (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 2 ×ˢ univ) (v : ℂ) :
    ∫ x in ball 0 2, ∑ i, fderiv ℝ f (x, y x i) (v, slope (T (x, y x i)) v) = 0 := by
  have key (A : ℂ →L[ℝ] ℝ) :
      IntegrableOn (fun x => A (∑ i, fderiv ℝ f (x, y x i) (v, slope (T (x, y x i)) v)))
          (ball 0 2) ∧
        ∫ x in ball 0 2, A (∑ i, fderiv ℝ f (x, y x i) (v, slope (T (x, y x i)) v)) = 0 := by
    have h₁ (A : ℂ →L[ℝ] ℝ) := hκ.integral_fderiv_le hw h (g := fun p => A (f p))
      (A.contDiff.comp hf) (hc.comp_left (map_zero A))
        ((tsupport_comp_subset (map_zero A) f).trans hs) v
    have h₂ (A : ℂ →L[ℝ] ℝ) (p u : ℂ × ℂ) :
        fderiv ℝ (fun p => A (f p)) p u = A (fderiv ℝ f p u) := by
      have := (A.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt).fderiv
      exact congrArg (fun L => L u) this
    simp only [h₂, ← map_sum] at h₁
    refine ⟨(h₁ A).1, (h₁ A).2.antisymm ?_⟩
    have := (h₁ (-A)).2
    simp only [neg_apply, integral_neg] at this
    linarith
  have hi : Integrable (fun x => ∑ i, fderiv ℝ f (x, y x i) (v, slope (T (x, y x i)) v))
      (volume.restrict (ball 0 2)) := Integrable.re_im_iff.1 ⟨(key reCLM).1, (key imCLM).1⟩
  have h₁ := (key reCLM).2
  have h₂ := (key imCLM).2
  rw [← integral_re_add_im hi]
  change ((∫ x in ball 0 2, reCLM _ : ℝ) : ℂ) + ((∫ x in ball 0 2, imCLM _ : ℝ) : ℂ) * I = 0
  rw [h₁, h₂]
  simp

/-- **Stokes' theorem** for the fibres and a cut-off function, as an inequality. -/
theorem IsFibre.integral_mul_le (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) {Θ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hΘ : ContDiffOn ℝ ∞ Θ (ball 0 2 ×ˢ ball 0 R)) {ζ : ℂ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ ball 0 2) (h₀ : ∀ x, 0 ≤ ζ x)
    (hp : ∀ p ∈ tsupport ζ ×ˢ ball 0 R, ∀ u,
      0 ≤ fderiv ℝ Θ p u (J p u) - fderiv ℝ Θ p (J p u) u) :
    ∫ x in ball 0 2, ζ x * ∑ i, (fderiv ℝ Θ (x, y x i) (1, slope (T (x, y x i)) 1)
        (I, slope (T (x, y x i)) I) - fderiv ℝ Θ (x, y x i) (I, slope (T (x, y x i)) I)
          (1, slope (T (x, y x i)) 1)) ≤
      ∫ x in ball 0 2, ∑ i, (fderiv ℝ ζ x I * Θ (x, y x i) (1, slope (T (x, y x i)) 1) -
        fderiv ℝ ζ x 1 * Θ (x, y x i) (I, slope (T (x, y x i)) I)) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ₁⟩ := exists_cutoff h.one_lt
  have hU : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) := isOpen_bidisc
  -- products with the cut-off function
  have hprod (g : ℂ → ℝ) (hg : tsupport g ⊆ tsupport ζ) :
      tsupport (fun p : ℂ × ℂ => (g p.1 * χ p.2) • Θ p) ⊆ tsupport ζ ×ˢ tsupport χ :=
    closure_minimal (fun p hp => by
      by_contra hp'
      rcases not_and_or.1 hp' with h₁ | h₁
      · exact hp (by simp [image_eq_zero_of_notMem_tsupport fun h => h₁ (hg h)])
      · exact hp (by simp [image_eq_zero_of_notMem_tsupport h₁]))
      ((isClosed_tsupport ζ).prod (isClosed_tsupport χ))
  have hsU : tsupport ζ ×ˢ tsupport χ ⊆ ball 0 2 ×ˢ ball 0 R := prod_mono hs hχs
  let β (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ := (ζ p.1 * χ p.2) • Θ p
  have hβ : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport β
    · exact ((hζ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).contDiffAt.smul
        (hΘ.contDiffAt (hU.mem_nhds (hsU (hprod ζ le_rfl hp))))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hp)
  have hβc : HasCompactSupport β := (hc.isCompact.prod hχc.isCompact).of_isClosed_subset
    (isClosed_tsupport β) (hprod ζ le_rfl)
  have hd (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) (hp₁ : ‖p.2‖ ≤ 1) (u w : ℂ × ℂ) :
      fderiv ℝ β p u w = ζ p.1 * fderiv ℝ Θ p u w + fderiv ℝ ζ p.1 u.1 * Θ p w := by
    have h₁ : β =ᶠ[𝓝 p] fun p => ζ p.1 • Θ p := by
      filter_upwards [continuous_snd.continuousAt.eventually (hχ₁ _ hp₁)] with q hq
      simp [β, hq]
    have h₂ : HasFDerivAt Θ (fderiv ℝ Θ p) p :=
      ((hΘ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h₃ : HasFDerivAt (fun p : ℂ × ℂ => ζ p.1) _ p :=
      (hζ.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
    rw [h₁.fderiv_eq, (h₃.fun_smul h₂).fderiv]
    simp
  have key := hκ.integral_sum_le hw h (hβ.of_le (by simp)) hβc ((hprod ζ le_rfl).trans hsU)
    fun p hpU hp₁ => by
      rw [hd p hpU hp₁, hd p hpU hp₁]
      simp only [map_zero, zero_mul, add_zero, ← mul_sub]
      by_cases hpζ : p.1 ∈ tsupport ζ
      · refine mul_nonneg (h₀ _) ?_
        simpa [h.apply_vertical p hpU] using hp p ⟨hpζ, hpU.2⟩ (0, 1)
      · rw [image_eq_zero_of_notMem_tsupport hpζ, zero_mul]
  -- the terms with a derivative of the cut-off function
  let γ (v : ℂ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ := (fderiv ℝ ζ p.1 v * χ p.2) • Θ p
  have hγs (v : ℂ) : tsupport (γ v) ⊆ tsupport ζ ×ˢ tsupport χ :=
    hprod (fun x => fderiv ℝ ζ x v) (tsupport_fderiv_apply_subset ℝ v)
  have hγ (v : ℂ) : Continuous (γ v) := continuous_of_tsupport fun p hp =>
    ((((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_fst).mul
      (hχ.continuous.comp continuous_snd)).continuousAt.smul
        (hΘ.continuousOn.continuousAt (hU.mem_nhds (hsU (hγs v hp))))
  have hγb (v : ℂ) : ∃ M, ∀ p, ‖γ v p‖ ≤ M := (hγ v).bounded_above_of_compact_support
    ((hc.isCompact.prod hχc.isCompact).of_isClosed_subset (isClosed_tsupport _) (hγs v))
  let E (p : ℂ × ℂ) : ℝ := γ 1 p (I, slope (T p) I) - γ I p (1, slope (T p) 1)
  have hE : StronglyMeasurable E := by
    have h₁ : Continuous fun q : ((ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℝ)) × (ℂ →L[ℝ] ℂ) =>
      q.1.1 (I, q.2 I) - q.1.2 (1, q.2 1) := by fun_prop
    exact h₁.comp_stronglyMeasurable (((hγ 1).stronglyMeasurable.prodMk
      (hγ I).stronglyMeasurable).prodMk (stronglyMeasurable_slope hw.stronglyMeasurable))
  obtain ⟨M₁, hM₁⟩ := hγb 1
  obtain ⟨M₂, hM₂⟩ := hγb I
  have hEb (p) : ‖E p‖ ≤ (M₁ + M₂) * (1 + ‖slope (T p)‖ ^ 2) := by
    have h₁ : max 1 ‖slope (T p)‖ ≤ 1 + ‖slope (T p)‖ ^ 2 :=
      max_le (by nlinarith [sq_nonneg ‖slope (T p)‖]) (by nlinarith [sq_nonneg (‖slope (T p)‖ - 1)])
    have h₂ {A : ℂ × ℂ →L[ℝ] ℝ} {M : ℝ} (hA : ‖A‖ ≤ M) {v : ℂ} (hv : ‖v‖ = 1) :
        ‖A (v, slope (T p) v)‖ ≤ M * (1 + ‖slope (T p)‖ ^ 2) :=
      (A.le_opNorm _).trans (mul_le_mul hA ((norm_graph_le _ hv).trans h₁) (norm_nonneg _)
        ((norm_nonneg _).trans hA))
    refine (norm_sub_le _ _).trans ?_
    linarith [h₂ (hM₁ p) (v := I) (by simp), h₂ (hM₂ p) (v := 1) (by simp)]
  obtain ⟨hEi, -⟩ := hκ.integral_sum hw h hE (hw.integrableOn_smul h hE hEb)
  have hEx {x : ℂ} (i : Fin N) : E (x, y x i) = fderiv ℝ ζ x 1 * Θ (x, y x i)
      (I, slope (T (x, y x i)) I) - fderiv ℝ ζ x I * Θ (x, y x i) (1, slope (T (x, y x i)) 1) := by
    have := (hχ₁ _ (hκ.norm_le_one x i)).eq_of_nhds
    simp [E, γ, this]
  have e₁ : ∫ x in ball 0 2, ∑ i, (fderiv ℝ ζ x I * Θ (x, y x i) (1, slope (T (x, y x i)) 1) -
      fderiv ℝ ζ x 1 * Θ (x, y x i) (I, slope (T (x, y x i)) I)) =
        -∫ x in ball 0 2, ∑ i, E (x, y x i) := by
    rw [← integral_neg]
    simp [hEx]
  have e₂ : ∫ x in ball 0 2, ζ x * ∑ i, (fderiv ℝ Θ (x, y x i) (1, slope (T (x, y x i)) 1)
      (I, slope (T (x, y x i)) I) - fderiv ℝ Θ (x, y x i) (I, slope (T (x, y x i)) I)
        (1, slope (T (x, y x i)) 1)) = _ :=
    (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans (integral_sub key.1 hEi)
  · rw [e₁, e₂]
    linarith [key.2]
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy := hκ.norm_le_one x i
    have hxU : (x, y x i) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
      ⟨hx, mem_ball_zero_iff.2 (hy.trans_lt h.one_lt)⟩
    rw [hEx, hd _ hxU hy, hd _ hxU hy]
    ring

/-- The fibres are a weak curve. -/
theorem IsFibre.isWeakCurve (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) : IsWeakCurve J R y fun x i => slope (T (x, y x i)) where
  measurable k hk := hκ.aestronglyMeasurable_sum (f := fun p => k p.2 (slope (T p)))
    (hk.comp_stronglyMeasurable (measurable_snd.stronglyMeasurable.prodMk
      (stronglyMeasurable_slope hw.stronglyMeasurable)))
  norm_le_one := hκ.norm_le_one
  integrableOn := by
    have hm : StronglyMeasurable fun p => ‖slope (T p)‖ ^ 2 :=
      (stronglyMeasurable_slope hw.stronglyMeasurable).norm.pow 2
    exact (hκ.integral_sum hw h hm (hw.integrableOn_smul h hm (C := 1) fun p => by simp)).1
  integral_eq_zero f hf hc hs v := hκ.integral_fderiv_eq_zero hw h hf hc hs v
  apply_eq := by
    refine hκ.ae_of_ae hw (P := fun p => ∀ v, (J p (v, slope (T p) v)).2 =
      slope (T p) (J p (v, slope (T p) v)).1) ?_
    filter_upwards [hw.ae_apply_apply h] with p hp hpU hp0 v
    exact snd_apply_slope (h.apply_vertical p hpU) (hp hpU) hp0 v
  integral_le Θ hΘ ζ hζ hc hs h₀ hp := hκ.integral_mul_le hw h hΘ hζ hc hs h₀ hp

/-- **Weak limits** of thick curves. -/
theorem IsThickSequence.exists_isWeakCurve (h : IsThickSequence J K R N ε Z τ) :
    ∃ (φ : ℕ → ℕ) (y : ℂ → Fin N → ℂ) (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ), StrictMono φ ∧
      IsWeakCurve J R y y' ∧ (∀ x i j, y x i = y x j → y' x i = y' x j) ∧
      ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f →
        tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
          Tendsto (fun n => ∫ p, f p * τ (φ n) p ![(0, 1), (0, I)]) atTop
            (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))) ∧
          ∀ v w, Tendsto (fun n => ∫ p, f p * τ (φ n) p ![(v, 0), (0, w)]) atTop
            (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * (conj w * y' x i v).im)) := by
  obtain ⟨φ, ρ, T, hφ, hw⟩ := h.exists_isWeakLimit
  have h' := h.comp hφ
  obtain ⟨κ, y, hκ⟩ := hw.exists_isFibre h'
  refine ⟨φ, y, _, hφ, hκ.isWeakCurve hw h', fun x i j hij => by rw [hij], fun f hf hc hs => ?_⟩
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have key (a b : ℂ × ℂ) (g : ℂ × ℂ → ℝ) (hg : StronglyMeasurable g) {C : ℝ}
      (hC : ∀ p, ‖g p‖ ≤ C * (1 + ‖slope (T p)‖ ^ 2)) (hT : ∀ᵐ p ∂ρ, p ∈ ball 0 2 ×ˢ ball 0 R →
        T p ![a, b] = T p ![(0, 1), (0, I)] * g p) :
      Tendsto (fun n => ∫ p, f p * τ (φ n) p ![a, b]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * g (x, y x i))) := by
    have hF : StronglyMeasurable fun p => f p * g p := hf.stronglyMeasurable.mul hg
    rw [(hκ.integral_sum hw h' hF (hw.integrableOn_smul h' hF (C := M * C) fun p => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hM p) (hC p) (norm_nonneg _) hM₀)).2]
    have e : ∫ p, f p * T p ![a, b] ∂ρ =
        ∫ p in ball 0 2 ×ˢ ball 0 R, T p ![(0, 1), (0, I)] • (f p * g p) ∂ρ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R)
        fun p hp => by rw [image_eq_zero_of_notMem_tsupport fun h => hp (hs h), zero_mul]]
      refine integral_congr_ae ((ae_restrict_iff' isOpen_bidisc.measurableSet).2 ?_)
      filter_upwards [hT] with p hp hpU
      rw [hp hpU, smul_eq_mul]
      ring
    rw [← e]
    exact hw.tendsto_mul (G := fun _ => ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]) hf hc hs
      continuousOn_const
  refine ⟨?_, fun v w => key _ _ (fun p => (conj w * slope (T p) v).im) ?_ (C := ‖v‖ * ‖w‖)
    (fun p => ?_) ((hw.ae_apply_eq h').mono fun p hp hpU => hp hpU v w)⟩
  · simpa using key (0, 1) (0, I) (fun _ => 1) stronglyMeasurable_const (C := 1) (fun p => by simp)
      (.of_forall fun p _ => by simp)
  · have h₁ : Continuous fun L : ℂ →L[ℝ] ℂ => (conj w * L v).im := by fun_prop
    exact h₁.comp_stronglyMeasurable (stronglyMeasurable_slope hw.stronglyMeasurable)
  · refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, mul_comm ‖v‖, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    refine ((slope (T p)).le_opNorm v).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖slope (T p)‖ - 1)]) (norm_nonneg v)

end EmbeddedContact
