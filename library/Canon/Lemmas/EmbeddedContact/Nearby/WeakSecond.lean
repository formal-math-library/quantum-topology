/-
Second derivatives of weak solutions of equations in the plane that are nearly holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Elliptic
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity

/-!
# Second derivatives of weak solutions

Let `F` be a function on the plane with weak derivatives in `L⁴` that solves the equation
`∂F / ∂s + i ∂F / ∂t = H (z, F, dF)` on a disc, where `H` is smooth and has a small slope in the
derivatives.  Then the derivatives of `F` have weak derivatives in `L⁴` on a smaller disc, and these
solve the linearised equation.

The difference quotients of `F` are bounded in `L⁴`, because the slope is small.  The error of the
linearised equation is small against them at almost every point, so it tends to zero in `L²`, and
the derivatives of the difference quotients converge in `L²`.

## Main results

* `FloerAnalysis.IsDiscSolution.exists_second`: second derivatives.
-/

open Complex MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis

open GLUA

/-- Absorption of a half. -/
theorem le_two_mul_of_le_add_half {x y : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ y + x / 2) : x ≤ 2 * y := by
  have h1 : x / 2 + x / 2 ≤ y + x / 2 := by rwa [ENNReal.add_halves]
  have h2 : x / 2 ≤ y := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hx two_ne_zero)).1 h1
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * y := by gcongr

/-- The norm of a real multiple. -/
theorem eLpNorm_const_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {k : ℝ}
    (hk : 0 ≤ k) (f : X → ℝ) : eLpNorm (fun z => k * f z) p μ ≤ ENNReal.ofReal k * eLpNorm f p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => by
    rw [norm_mul, Real.norm_of_nonneg hk]) p

/-- The plane estimate for complex functions. -/
theorem exists_eLpNorm_add_le_dbar {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u a b : ℝ × ℝ → ℂ, MemLp u p volume → MemLp a p volume → MemLp b p volume →
      HasWeakPartial univ (1, 0) u a → HasWeakPartial univ (0, 1) u b →
      eLpNorm a p volume + eLpNorm b p volume ≤ C * eLpNorm (fun x => a x + I * b x) p volume := by
  obtain ⟨C, -, hC⟩ := LP.exists_weak_dbar_regularity hp hp' 1
  refine ⟨C + C, fun u a b hu ha hb h₁ h₂ => ?_⟩
  let L : ℂ →L[ℝ] Fin 1 → ℂ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ
  have hL : ∀ f : ℝ × ℝ → ℂ, eLpNorm (fun x => L (f x)) p volume = eLpNorm f p volume := fun f =>
    eLpNorm_congr_norm_ae (.of_forall fun x => by simp [L])
  obtain ⟨l₁, l₂⟩ := hC (fun x => L (u x)) (fun x => L (a x)) (fun x => L (b x)) (L.comp_memLp' hu)
    (L.comp_memLp' ha) (L.comp_memLp' hb) (h₁.clm_comp L) (h₂.clm_comp L)
  have e : (fun x => L (a x) + I • L (b x)) = fun x => L (a x + I * b x) := by
    funext x i
    simp [L]
  rw [hL, e, hL] at l₁ l₂
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add l₁ l₂

/-- Constants in **the estimate of a function that is cut off**, for equations that are nearly
holomorphic on the support of the cut-off. -/
def IsCutConstant (p : ℝ≥0∞) (ε : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (χ : ℝ × ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ z, |χ z| ≤ 1) →
    (∀ z, ‖fderiv ℝ χ z‖ ≤ c) → ∀ (u us ut : ℝ × ℝ → ℂ) (g : ℝ × ℝ → ℝ), MemLp u p volume →
      MemLp us p volume → MemLp ut p volume → HasWeakPartial univ (1, 0) u us →
      HasWeakPartial univ (0, 1) u ut → MemLp g p volume →
      (∀ᵐ z, z ∈ tsupport χ → ‖us z + I * ut z‖ ≤ |g z| + ε * (‖us z‖ + ‖ut z‖)) →
      eLpNorm (fun z => χ z • us z) p volume + eLpNorm (fun z => χ z • ut z) p volume ≤
        C * (eLpNorm g p volume + ENNReal.ofReal c * eLpNorm u p volume)

/-- Functions that are cut off can be estimated, if the slope is small. -/
theorem exists_isCutConstant {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ (ε : ℝ) (C : ℝ≥0), 0 < ε ∧ IsCutConstant p ε C := by
  have hp1 : 1 ≤ p := one_le_two.trans hp
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_le_dbar hp hp'
  set ε : ℝ := (2 * (C + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [C.coe_nonneg])
  refine ⟨ε, 2 * (C * 4) + 2, hε0, fun χ c hχ hχc hχ1 hc u us ut g hu hus hut hs ht hg h => ?_⟩
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  set χd : ℝ × ℝ → ℝ × ℝ → ℝ := fun v z => fderiv ℝ χ z v with hχd
  have hd : ∀ v, Continuous (χd v) := fun v =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ∀ z, |χd v z| ≤ c := fun v hv z =>
    ((fderiv ℝ χ z).le_of_opNorm_le (hc z) v).trans (mul_le_of_le_one_right hc0 hv)
  have hdu : ∀ v : ℝ × ℝ, MemLp (fun z => χd v z • u z) p volume := fun v =>
    memLp_smul_of_restrict (hd v) (hχc.fderiv_apply (𝕜 := ℝ) v) (hu.restrict _)
  have hdu' : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      eLpNorm (fun z => χd v z • u z) p volume ≤ ENNReal.ofReal c * eLpNorm u p volume :=
    fun v hv =>
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hdc v hv z) (norm_nonneg _)) p
  have hm : ∀ {g : ℝ × ℝ → ℂ}, MemLp g p volume → MemLp (fun z => χ z • g z) p volume := fun hg =>
    memLp_smul_of_restrict hχ.continuous hχc (hg.restrict _)
  have hw : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → ℂ}, HasWeakPartial univ v u g →
      HasWeakPartial univ v (fun z => χ z • u z) fun z => χ z • g z + χd v z • u z := fun hg =>
    LP.hasWeakPartial_smul (K := tsupport χ) MeasurableSet.univ subset_rfl (isClosed_tsupport χ)
      inter_subset_right hχ (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      (by simpa using hu.locallyIntegrable hp1) hg
  set a := fun z => χ z • us z + χd (1, 0) z • u z with ha
  set b := fun z => χ z • ut z + χd (0, 1) z • u z with hb
  have ham : MemLp a p volume := (hm hus).add (hdu _)
  have hbm : MemLp b p volume := (hm hut).add (hdu _)
  have key := hC _ a b (hm hu) ham hbm (hw hs) (hw ht)
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hpt : ∀ᵐ z, ‖a z + I * b z‖ ≤ ‖|g z| + 4 * c * ‖u z‖ + ε * (‖a z‖ + ‖b z‖)‖ := by
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hzt : z ∈ tsupport χ
    · have e : a z + I * b z = χ z • (us z + I * ut z) + (χd (1, 0) z • u z +
          I * (χd (0, 1) z • u z)) := by
        simp only [ha, hb, Complex.real_smul]
        ring
      have h1 : ∀ {k : ℂ} {v : ℝ × ℝ}, ‖v‖ ≤ 1 →
          |χ z| * ‖k‖ ≤ ‖χ z • k + χd v z • u z‖ + c * ‖u z‖ := fun {k v} hv => by
        have := norm_sub_le (χ z • k + χd v z • u z) (χd v z • u z)
        rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
        exact this.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hdc v hv z)
          (norm_nonneg _)) _)
      have h2 : ‖χd (1, 0) z • u z + I * (χd (0, 1) z • u z)‖ ≤ 2 * c * ‖u z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_I, one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [mul_le_mul_of_nonneg_right (hdc _ n1 z) (norm_nonneg (u z)),
          mul_le_mul_of_nonneg_right (hdc _ n2 z) (norm_nonneg (u z))]
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h3 := mul_le_mul_of_nonneg_left (hz hzt) (abs_nonneg (χ z))
      have h4 := mul_le_mul_of_nonneg_left (add_le_add (h1 (k := us z) n1) (h1 (k := ut z) n2))
        hε0.le
      have h5 := mul_le_mul_of_nonneg_right (hχ1 z) (abs_nonneg (g z))
      have h6 := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hc0 (norm_nonneg (u z)))
      simp only [ha, hb]
      nlinarith
    · have h0 : ∀ v, χd v z = 0 := fun v => by
        simp only [hχd, fderiv_of_notMem_tsupport ℝ hzt, zero_apply]
      simp only [ha, hb, h0, image_eq_zero_of_notMem_tsupport hzt, zero_smul, add_zero, mul_zero,
        norm_zero]
      positivity
  set N := eLpNorm a p volume + eLpNorm b p volume with hN
  set G := eLpNorm g p volume + ENNReal.ofReal c * eLpNorm u p volume with hG
  have hNt : N ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ham.2.ne, hbm.2.ne⟩
  have h1 : eLpNorm (fun z => a z + I * b z) p volume ≤ 4 * G + ENNReal.ofReal ε * N := by
    refine (eLpNorm_mono_ae hpt).trans ((eLpNorm_add_le (hg.1.norm.add (hu.1.norm.const_mul _))
      ((ham.1.norm.add hbm.1.norm).const_mul _) hp1).trans (add_le_add ?_ ?_))
    · refine (eLpNorm_add_le hg.1.norm (hu.1.norm.const_mul _) hp1).trans ?_
      refine (add_le_add (eLpNorm_norm g).le (eLpNorm_const_mul_le (by positivity) _)).trans ?_
      rw [eLpNorm_norm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hG, mul_add,
        mul_assoc]
      gcongr
      exact le_mul_of_one_le_left' (by norm_num)
    · refine (eLpNorm_const_mul_le hε0.le _).trans (mul_le_mul_right ?_ _)
      refine (eLpNorm_add_le ham.1.norm hbm.1.norm hp1).trans_eq ?_
      rw [eLpNorm_norm, eLpNorm_norm]
  have h2 : N ≤ 2 * (C * (4 * G)) := by
    refine le_two_mul_of_le_add_half hNt (key.trans ((mul_le_mul_right h1 _).trans ?_))
    rw [mul_add, ← mul_assoc (C : ℝ≥0∞) (ENNReal.ofReal ε), ENNReal.div_eq_inv_mul]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_iff_le_toReal (by simp), hε, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      mul_inv, mul_left_comm]
    exact mul_le_of_le_one_right (by norm_num) (mul_inv_le_one_of_le₀ (by linarith) (by positivity))
  have h3 : ∀ {k : ℝ × ℝ → ℂ} {v : ℝ × ℝ}, ‖v‖ ≤ 1 → MemLp k p volume →
      eLpNorm (fun z => χ z • k z) p volume ≤
        eLpNorm (fun z => χ z • k z + χd v z • u z) p volume + G := fun {k v} hv hk => by
    have h := eLpNorm_sub_le ((hm hk).add (hdu v)).1 (hdu v).1 hp1
    rw [add_sub_cancel_right] at h
    exact h.trans (add_le_add le_rfl ((hdu' v hv).trans le_add_self))
  refine (add_le_add (h3 n1 hus) (h3 n2 hut)).trans ?_
  calc _ = N + 2 * G := by rw [hN]; ring
    _ ≤ 2 * (C * (4 * G)) + 2 * G := by gcongr
    _ = _ := by push_cast; ring

/-- A smooth term `H (z, w, P)` of an equation `∂f / ∂s + i ∂f / ∂t = H (z, f, df)`, with slope at
most `ε` in the derivatives. -/
structure IsSmallTerm (U : Set (ℝ × ℝ)) (K ε : ℝ) (H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ) : Prop where
  bound_nonneg : 0 ≤ K
  slope_nonneg : 0 ≤ ε
  contDiffOn : ContDiffOn ℝ ∞ H (U ×ˢ univ)
  slope_le : ∀ x : (ℝ × ℝ) × ℂ × ℂ × ℂ, x.1 ∈ U → ∀ P, ‖fderiv ℝ H x (0, 0, P)‖ ≤ ε * ‖P‖
  fderiv_le : ∀ x : (ℝ × ℝ) × ℂ × ℂ × ℂ, x.1 ∈ U → ∀ y,
    ‖fderiv ℝ H x y‖ ≤ K * ((1 + ‖x.2‖) * ‖y.1‖ + ‖y.2‖)

namespace IsSmallTerm

variable {U : Set (ℝ × ℝ)} {K ε : ℝ} {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ}

/-- The derivative of the term in a direction. -/
theorem fderiv_le_add (h : IsSmallTerm U K ε H) {x : (ℝ × ℝ) × ℂ × ℂ × ℂ} (hx : x.1 ∈ U)
    (y : (ℝ × ℝ) × ℂ × ℂ × ℂ) :
    ‖fderiv ℝ H x y‖ ≤ K * ((1 + ‖x.2‖) * ‖y.1‖ + ‖y.2.1‖) + ε * ‖y.2.2‖ := by
  have e : y = (y.1, y.2.1, 0) + (0, 0, y.2.2) := by simp
  conv_lhs => rw [e, map_add]
  refine (norm_add_le _ _).trans (add_le_add ((h.fderiv_le x hx _).trans_eq ?_)
    (h.slope_le x hx _))
  simp [Prod.norm_def]

/-- **The mean value inequality for the term.** -/
theorem norm_sub_le (h : IsSmallTerm U K ε H) (hU : IsOpen U) {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    (hSU : S ⊆ U) {x y : (ℝ × ℝ) × ℂ × ℂ × ℂ} (hx : x.1 ∈ S) (hy : y.1 ∈ S) :
    ‖H y - H x‖ ≤ K * ((1 + (‖x.2‖ + ‖y.2‖)) * ‖y.1 - x.1‖ + ‖y.2.1 - x.2.1‖) +
      ε * ‖y.2.2 - x.2.2‖ := by
  set c : ℝ → (ℝ × ℝ) × ℂ × ℂ × ℂ := fun θ => x + θ • (y - x) with hc
  have hcd : ∀ θ, HasDerivAt c (y - x) θ := fun θ => by
    have h1 := (hasDerivAt_id' θ).smul_const (y - x)
    rw [one_smul] at h1
    exact h1.const_add x
  have hcm : ∀ θ ∈ Icc (0 : ℝ) 1, (c θ).1 ∈ S := fun θ hθ =>
    hS.add_smul_sub_mem hx hy hθ
  have hcn : ∀ θ ∈ Icc (0 : ℝ) 1, ‖(c θ).2‖ ≤ ‖x.2‖ + ‖y.2‖ := fun θ hθ => by
    have e : (c θ).2 = (1 - θ) • x.2 + θ • y.2 := by
      simp only [hc, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
      module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [hθ.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])
    · rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hO : IsOpen (U ×ˢ (univ : Set (ℂ × ℂ × ℂ))) := hU.prod isOpen_univ
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun θ => H (c θ))
    (f' := fun θ => fderiv ℝ H (c θ) (y - x))
    (C := K * ((1 + (‖x.2‖ + ‖y.2‖)) * ‖y.1 - x.1‖ + ‖y.2.1 - x.2.1‖) + ε * ‖y.2.2 - x.2.2‖)
    (fun θ hθ => ((((h.contDiffOn.contDiffAt (hO.mem_nhds
      ⟨hSU (hcm θ hθ), mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt θ
        (hcd θ)).hasDerivWithinAt) fun θ hθ => by
      have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.le⟩
      refine (h.fderiv_le_add (hSU (hcm θ hθ')) _).trans ?_
      have h1 := hcn θ hθ'
      have h2 := h.bound_nonneg
      simp only [Prod.fst_sub, Prod.snd_sub]
      gcongr
  simpa [hc] using key

end IsSmallTerm

/-- The derivative of any map, applied to measurable maps, is measurable. -/
theorem aestronglyMeasurable_fderiv_apply {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (H : E → F)
    {x y : X → E} (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) :
    AEStronglyMeasurable (fun z => fderiv ℝ H (x z) (y z)) μ := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper_real _
  have h1 : AEStronglyMeasurable (fun z => fderiv ℝ H (x z)) μ :=
    ((measurable_fderiv ℝ H).comp_aemeasurable hx.aemeasurable).aestronglyMeasurable
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (h1.prodMk hy)

section Quotients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- Difference quotients of `L^p` maps are in `L^p`. -/
theorem memLp_diffQuotient {g : ℝ × ℝ → V} (hg : MemLp g p volume) (v : ℝ × ℝ) (h : ℝ) :
    MemLp (diffQuotient v h g) p volume :=
  have := isAddHaarMeasure_plane
  ((hg.comp_measurePreserving (measurePreserving_add_right volume _)).sub hg).const_smul h⁻¹

/-- Weak derivatives of difference quotients. -/
theorem HasWeakPartial.diffQuotient [CompleteSpace V] {f g : ℝ × ℝ → V} {w : ℝ × ℝ}
    (hg : HasWeakPartial univ w f g) (v : ℝ × ℝ) (h : ℝ) :
    HasWeakPartial univ w (diffQuotient v h f) (diffQuotient v h g) := by
  have := ((HasWeakPartial.comp_add hg (h • v)).add (hg.const_smul (-1))).const_smul h⁻¹
  refine this.congr (.of_forall fun z => ?_) (.of_forall fun z => ?_) <;>
    simp [GLUA.diffQuotient, sub_eq_add_neg]

end Quotients

/-- A continuous function `F` of compact support on the plane, with weak derivatives `Fs` and `Ft`
in `L⁴`, that solves the equation `Fs + i Ft = H (z, F, Fs, Ft)` on a disc. -/
structure IsDiscSolution (H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ) (z₀ : ℝ × ℝ) (R : ℝ)
    (F Fs Ft : ℝ × ℝ → ℂ) : Prop where
  continuous : Continuous F
  hasCompactSupport : HasCompactSupport F
  memLp_s : MemLp Fs 2 volume ∧ MemLp Fs 4 volume
  memLp_t : MemLp Ft 2 volume ∧ MemLp Ft 4 volume
  weak_s : HasWeakPartial univ (1, 0) F Fs
  weak_t : HasWeakPartial univ (0, 1) F Ft
  equation : ∀ᵐ z, z ∈ ball z₀ R → Fs z + I * Ft z = H (z, F z, Fs z, Ft z)

namespace IsDiscSolution

variable {U : Set (ℝ × ℝ)} {K ε : ℝ} {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ} {z₀ : ℝ × ℝ} {R : ℝ}
  {F Fs Ft : ℝ × ℝ → ℂ}

/-- The equation of the difference quotients. -/
theorem quotient_equation (hF : IsDiscSolution H z₀ R F Fs Ft) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) {r h : ℝ}
    (hrh : r + |h| < R) : ∀ᵐ z, z ∈ closedBall z₀ r →
      z ∈ ball z₀ R ∧ z + h • v ∈ ball z₀ R ∧
      diffQuotient v h Fs z + I * diffQuotient v h Ft z =
        h⁻¹ • (H (z + h • v, F (z + h • v), Fs (z + h • v), Ft (z + h • v)) -
          H (z, F z, Fs z, Ft z)) := by
  have := isAddHaarMeasure_plane
  have he := (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
    (h • v)).quasiMeasurePreserving.ae hF.equation
  filter_upwards [hF.equation, he] with z h₀ h₁ hz
  have hb : z ∈ ball z₀ R := (mem_closedBall.1 hz).trans_lt (by linarith [abs_nonneg h])
  have hb' : z + h • v ∈ ball z₀ R := by
    refine (dist_triangle _ z _).trans_lt ?_
    have h2 : dist (z + h • v) z ≤ |h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg h) hv
    linarith [mem_closedBall.1 hz]
  refine ⟨hb, hb', ?_⟩
  rw [← h₀ hb, ← h₁ hb']
  simp only [diffQuotient, Complex.real_smul]
  ring

/-- The solution and its derivatives, as one map. -/
abbrev jet (F Fs Ft : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ × ℂ × ℂ := (F z, Fs z, Ft z)

/-- The bound of the equation of the difference quotients. -/
theorem norm_quotient_le (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hRU : ball z₀ R ⊆ U) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) {r h : ℝ} (hh : h ≠ 0)
    (hrh : r + |h| < R) : ∀ᵐ z, z ∈ closedBall z₀ r →
      ‖diffQuotient v h Fs z + I * diffQuotient v h Ft z‖ ≤
        K * (1 + ‖jet F Fs Ft z‖ + ‖jet F Fs Ft (z + h • v)‖ + ‖diffQuotient v h F z‖) +
          ε * (‖diffQuotient v h Fs z‖ + ‖diffQuotient v h Ft z‖) := by
  filter_upwards [hF.quotient_equation hv hrh] with z hz hzr
  obtain ⟨hb, hb', he⟩ := hz hzr
  have h1 := hH.norm_sub_le hU (convex_ball z₀ R) hRU (x := (z, jet F Fs Ft z))
    (y := (z + h • v, jet F Fs Ft (z + h • v))) hb hb'
  have hK := hH.bound_nonneg
  have hε := hH.slope_nonneg
  have hn : ∀ k : ℝ × ℝ → ℂ, ‖k (z + h • v) - k z‖ = |h| * ‖diffQuotient v h k z‖ := fun k => by
    rw [diffQuotient, norm_smul, norm_inv, Real.norm_eq_abs,
      mul_inv_cancel_left₀ (abs_ne_zero.2 hh)]
  rw [he, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hh)]
  refine h1.trans ?_
  change K * ((1 + (‖jet F Fs Ft z‖ + ‖jet F Fs Ft (z + h • v)‖)) * ‖z + h • v - z‖ +
    ‖F (z + h • v) - F z‖) + ε * ‖(Fs (z + h • v) - Fs z, Ft (z + h • v) - Ft z)‖ ≤ _
  have h2 : ‖(Fs (z + h • v) - Fs z, Ft (z + h • v) - Ft z)‖ ≤
      |h| * (‖diffQuotient v h Fs z‖ + ‖diffQuotient v h Ft z‖) := by
    rw [mul_add, ← hn, ← hn]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left h2 hε
  have h4 : ‖z + h • v - z‖ ≤ |h| := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg h) hv
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
    (by positivity : 0 ≤ 1 + (‖jet F Fs Ft z‖ + ‖jet F Fs Ft (z + h • v)‖))) hK
  rw [hn]
  linarith

/-- The function itself is in `L²` and `L⁴`, and so is the map of all derivatives. -/
theorem memLp_jet (hF : IsDiscSolution H z₀ R F Fs Ft) :
    MemLp (jet F Fs Ft) 4 volume := by
  have := isAddHaarMeasure_plane
  exact memLp_prodMk (hF.continuous.memLp_of_hasCompactSupport hF.hasCompactSupport)
    (memLp_prodMk hF.memLp_s.2 hF.memLp_t.2)

/-- The weak derivative of the function along a vector. -/
theorem weak_combination (hF : IsDiscSolution H z₀ R F Fs Ft) (v : ℝ × ℝ) :
    HasWeakPartial univ v F fun z => v.1 • Fs z + v.2 • Ft z := by
  have := HasWeakPartial.combination hF.weak_s hF.weak_t v.1 v.2
  simpa using this

/-- **Uniform bounds of the difference quotients in `L⁴`.** -/
theorem exists_quotient_bound (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hRU : ball z₀ R ⊆ U) {C : ℝ≥0} (hC : IsCutConstant 4 ε C) {v : ℝ × ℝ}
    (hv : ‖v‖ ≤ 1) {r : ℝ} {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχr : tsupport χ ⊆ closedBall z₀ r) (hχ1 : ∀ z, |χ z| ≤ 1) :
    ∃ N : ℝ≥0∞, N ≠ ⊤ ∧ ∀ h : ℝ, h ≠ 0 → r + |h| < R →
      eLpNorm (fun z => χ z • diffQuotient v h Fs z) 4 volume +
        eLpNorm (fun z => χ z • diffQuotient v h Ft z) 4 volume ≤ N := by
  have := isAddHaarMeasure_plane
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport χ) hχr
  obtain ⟨c, hc⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  set q := jet F Fs Ft
  set Fv : ℝ × ℝ → ℂ := fun z => v.1 • Fs z + v.2 • Ft z
  set k : ℝ × ℝ → ℝ := (closedBall z₀ r).indicator fun _ => (1 : ℝ)
  have hFv : MemLp Fv 4 volume := (hF.memLp_s.2.const_smul v.1).add (hF.memLp_t.2.const_smul v.2)
  have hk : MemLp k 4 volume := memLp_indicator_const 4 measurableSet_closedBall 1
    (Or.inr (isCompact_closedBall z₀ r).measure_lt_top.ne)
  have hq := hF.memLp_jet
  have hFm : MemLp F 4 volume := hF.continuous.memLp_of_hasCompactSupport hF.hasCompactSupport
  have hD : ∀ h, eLpNorm (diffQuotient v h F) 4 volume ≤ eLpNorm Fv 4 volume := fun h =>
    eLpNorm_diffQuotient_le h4 h4' hF.continuous hF.hasCompactSupport hFv (hF.weak_combination v) h
  refine ⟨C * (ENNReal.ofReal K * (eLpNorm k 4 volume + eLpNorm q 4 volume + eLpNorm q 4 volume +
    eLpNorm Fv 4 volume) + ENNReal.ofReal c * eLpNorm Fv 4 volume), ?_, fun h hh hrh => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨hk.2.ne, hq.2.ne⟩, hq.2.ne⟩, hFv.2.ne⟩),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFv.2.ne⟩)
  have hqh : MemLp (fun z => q (z + h • v)) 4 volume :=
    hq.comp_measurePreserving (measurePreserving_add_right volume _)
  have hDm := memLp_diffQuotient hFm v h
  refine (hC χ c hχ hχc hχ1 hc (diffQuotient v h F) _ _
    (fun z => K * (k z + ‖q z‖ + ‖q (z + h • v)‖ + ‖diffQuotient v h F z‖)) hDm
    (memLp_diffQuotient hF.memLp_s.2 v h) (memLp_diffQuotient hF.memLp_t.2 v h)
    (HasWeakPartial.diffQuotient hF.weak_s v h) (HasWeakPartial.diffQuotient hF.weak_t v h)
    ((((hk.add hq.norm).add hqh.norm).add hDm.norm).const_mul K) ?_).trans ?_
  · filter_upwards [hF.norm_quotient_le hH hU hRU hv hh hrh] with z hz hzt
    have h1 : k z = 1 := indicator_of_mem (hχr hzt) _
    exact (hz (hχr hzt)).trans (add_le_add (le_trans (by rw [h1]) (le_abs_self _)) le_rfl)
  · gcongr
    · refine (eLpNorm_const_mul_le hH.bound_nonneg _).trans ?_
      gcongr
      refine (eLpNorm_add_le ((hk.1.add hq.1.norm).add hqh.1.norm) hDm.1.norm h4).trans ?_
      rw [eLpNorm_norm]
      refine add_le_add ((eLpNorm_add_le (hk.1.add hq.1.norm) hqh.1.norm h4).trans ?_) (hD h)
      rw [eLpNorm_norm, eLpNorm_comp_add hq.1]
      refine add_le_add ((eLpNorm_add_le hk.1 hq.1.norm h4).trans_eq ?_) le_rfl
      rw [eLpNorm_norm]
    · exact hD h

/-- The error of the linearised equation of the difference quotients. -/
abbrev quotientError (H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ) (F Fs Ft : ℝ × ℝ → ℂ) (v : ℝ × ℝ) (h : ℝ)
    (z : ℝ × ℝ) : ℂ :=
  diffQuotient v h Fs z + I * diffQuotient v h Ft z -
    fderiv ℝ H (z, jet F Fs Ft z) (v, diffQuotient v h (jet F Fs Ft) z)

/-- The error is bounded. -/
theorem norm_quotientError_le (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hRU : ball z₀ R ⊆ U) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) {r h : ℝ} (hh : h ≠ 0)
    (hrh : r + |h| < R) : ∀ᵐ z, z ∈ closedBall z₀ r → ‖quotientError H F Fs Ft v h z‖ ≤
      2 * (K + ε) * (1 + ‖jet F Fs Ft z‖ + ‖jet F Fs Ft (z + h • v)‖) *
        (1 + ‖diffQuotient v h (jet F Fs Ft) z‖) := by
  filter_upwards [hF.norm_quotient_le hH hU hRU hv hh hrh] with z hz hzr
  have hrR : r < R := by linarith [abs_nonneg h]
  have h1 := hH.fderiv_le (z, jet F Fs Ft z) (hRU (closedBall_subset_ball hrR hzr))
    (v, diffQuotient v h (jet F Fs Ft) z)
  have hK := hH.bound_nonneg
  have hε := hH.slope_nonneg
  set q := diffQuotient v h (jet F Fs Ft) z with hq
  have n1 : ‖diffQuotient v h F z‖ ≤ ‖q‖ := norm_fst_le q
  have n2 : ‖diffQuotient v h Fs z‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have n3 : ‖diffQuotient v h Ft z‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  refine (norm_sub_le _ _).trans ((add_le_add (hz hzr) h1).trans ?_)
  set a := ‖jet F Fs Ft z‖
  set b := ‖jet F Fs Ft (z + h • v)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg _
  have h2 : K * (1 + a + b + ‖diffQuotient v h F z‖) ≤ K * (1 + a + b + ‖q‖) := by gcongr
  have h3 : ε * (‖diffQuotient v h Fs z‖ + ‖diffQuotient v h Ft z‖) ≤ ε * (‖q‖ + ‖q‖) := by gcongr
  have h4 : K * ((1 + a) * ‖v‖ + ‖q‖) ≤ K * ((1 + a) * 1 + ‖q‖) := by gcongr
  have h5 : 0 ≤ K * b := by positivity
  have h6 : 0 ≤ K * (a + b) * ‖q‖ := by positivity
  have h7 : 0 ≤ ε * (1 + a + b) := by positivity
  have h8 : 0 ≤ ε * (a + b) * ‖q‖ := by positivity
  calc _ ≤ K * (1 + a + b + ‖q‖) + ε * (‖q‖ + ‖q‖) + K * ((1 + a) * 1 + ‖q‖) :=
        add_le_add (add_le_add h2 h3) h4
    _ ≤ _ := by nlinarith

/-- At almost every point the error is small against the difference quotients. -/
theorem tendsto_quotientError_div (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hRU : ball z₀ R ⊆ U) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) {r : ℝ} {h : ℕ → ℝ}
    (hh : ∀ n, h n ≠ 0) (hr : ∀ n, r + |h n| < R) (h0 : Tendsto h atTop (𝓝 0))
    (hae : ∀ᵐ z, Tendsto (fun n => jet F Fs Ft (z + h n • v)) atTop (𝓝 (jet F Fs Ft z))) :
    ∀ᵐ z, z ∈ closedBall z₀ r → Tendsto (fun n => ‖quotientError H F Fs Ft v (h n) z‖ /
      (1 + ‖diffQuotient v (h n) (jet F Fs Ft) z‖)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.2 fun n => hF.quotient_equation hv (hr n), hae] with z hz hlim hzr
  set q := jet F Fs Ft
  set x : ℕ → (ℝ × ℝ) × ℂ × ℂ × ℂ := fun n => (z + h n • v, q (z + h n • v)) with hx
  have hxl : Tendsto x atTop (𝓝 (z, q z)) := by
    refine Tendsto.prodMk_nhds ?_ hlim
    simpa using (h0.smul_const v).const_add z
  have hd : HasFDerivAt H (fderiv ℝ H (z, q z)) (z, q z) :=
    ((hH.contDiffOn.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hRU (hz 0 hzr).1, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  have ho := hd.isLittleO.comp_tendsto hxl
  have hxd : ∀ n, x n - (z, q z) = h n • (v, diffQuotient v (h n) q z) := fun n => by
    refine Prod.ext ?_ ?_
    · simp [hx]
    · simp only [hx, Prod.snd_sub, Prod.smul_snd, diffQuotient]
      rw [smul_inv_smul₀ (hh n)]
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [ho.def (half_pos hη)] with n hn
  have hX : 0 < 1 + ‖diffQuotient v (h n) q z‖ := by positivity
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_of_nonneg hX.le]
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  rw [div_le_iff₀ hX]
  have e : quotientError H F Fs Ft v (h n) z =
      (h n)⁻¹ • (H (x n) - H (z, q z) - fderiv ℝ H (z, q z) (x n - (z, q z))) := by
    rw [hxd, map_smul, smul_sub, inv_smul_smul₀ (hh n), quotientError, (hz n hzr).2.2]
  rw [e, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hh n))]
  refine hn.trans ?_
  rw [Function.comp_apply, hxd, norm_smul (h n)]
  have h1 : ‖(v, diffQuotient v (h n) q z)‖ ≤ 1 + ‖diffQuotient v (h n) q z‖ :=
    max_le (hv.trans (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left zero_le_one)
  calc _ ≤ η / 2 * (‖h n‖ * (1 + ‖diffQuotient v (h n) q z‖)) := by gcongr
    _ = _ := by ring

/-- **The error is in `L²` and tends to zero there.** -/
theorem tendsto_eLpNorm_quotientError (hF : IsDiscSolution H z₀ R F Fs Ft)
    (hH : IsSmallTerm U K ε H) (hU : IsOpen U) (hRU : ball z₀ R ⊆ U) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1)
    {r : ℝ} {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hχr : tsupport χ ⊆ closedBall z₀ r) {h : ℕ → ℝ}
    (hh : ∀ n, h n ≠ 0) (hr : ∀ n, r + |h n| < R) (h0 : Tendsto h atTop (𝓝 0))
    (hae : ∀ᵐ z, Tendsto (fun n => jet F Fs Ft (z + h n • v)) atTop (𝓝 (jet F Fs Ft z)))
    {N : ℝ≥0∞} (hN : N ≠ ⊤)
    (hb : ∀ n, eLpNorm (fun z => χ z • diffQuotient v (h n) (jet F Fs Ft) z) 4 volume ≤ N) :
    (∀ n, MemLp (fun z => χ z • quotientError H F Fs Ft v (h n) z) 2 volume) ∧
      Tendsto (fun n => eLpNorm (fun z => χ z • quotientError H F Fs Ft v (h n) z) 2 volume) atTop
        (𝓝 0) := by
  have := isAddHaarMeasure_plane
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hT : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  set q := jet F Fs Ft
  have hq : MemLp q 4 volume := hF.memLp_jet
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport χ) hχr
  have hqh : ∀ n, MemLp (fun z => q (z + h n • v)) 4 volume := fun n =>
    hq.comp_measurePreserving (measurePreserving_add_right volume _)
  have hD : ∀ n, MemLp (diffQuotient v (h n) q) 4 volume := fun n => memLp_diffQuotient hq v _
  set X : ℕ → ℝ × ℝ → ℝ := fun n z => 1 + ‖diffQuotient v (h n) q z‖
  set E : ℕ → ℝ × ℝ → ℂ := fun n => quotientError H F Fs Ft v (h n)
  have hEm : ∀ n, AEStronglyMeasurable (E n) volume := fun n => by
    refine ((memLp_diffQuotient hF.memLp_s.2 v (h n)).1.add
      ((memLp_diffQuotient hF.memLp_t.2 v (h n)).1.const_smul I)).sub
        (aestronglyMeasurable_fderiv_apply H (aestronglyMeasurable_id.prodMk hq.1)
          (aestronglyMeasurable_const.prodMk (hD n).1))
  set S := closedBall z₀ r
  set e : ℕ → ℝ × ℝ → ℝ := fun n => S.indicator fun z => ‖E n z‖ / X n z
  have hXm : ∀ n, AEStronglyMeasurable (X n) volume := fun n =>
    aestronglyMeasurable_const.add (hD n).1.norm
  have hem : ∀ n, AEStronglyMeasurable (e n) volume := fun n =>
    (((hEm n).norm.aemeasurable.div (hXm n).aemeasurable).aestronglyMeasurable).indicator
      measurableSet_closedBall
  have hX0 : ∀ n z, 0 < X n z := fun n z => by positivity
  have he0 : ∀ n z, 0 ≤ e n z := fun n => indicator_nonneg fun z _ =>
    div_nonneg (norm_nonneg _) (hX0 n z).le
  have h1 : ∀ n, eLpNorm (fun z => χ z • E n z) 2 volume ≤
      eLpNorm (e n) 4 volume * (eLpNorm χ 4 volume + N) := fun n => by
    have e1 : eLpNorm (fun z => χ z • E n z) 2 volume =
        eLpNorm (e n • fun z => χ z * X n z) 2 volume := by
      refine eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
      rw [Pi.smul_apply', norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (he0 n z),
        Real.norm_of_nonneg (hX0 n z).le]
      by_cases hz : z ∈ S
      · simp only [e, indicator_of_mem hz]
        have := (hX0 n z).ne'
        field_simp
      · simp [image_eq_zero_of_notMem_tsupport fun h => hz (hχr h)]
    rw [e1]
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (hχ.aestronglyMeasurable.mul (hXm n))
      (hem n)).trans (mul_le_mul_right ?_ _)
    have e2 : χ * X n = χ + fun z => χ z * ‖diffQuotient v (h n) q z‖ := by
      funext z
      simp only [X, Pi.add_apply, Pi.mul_apply]
      ring
    rw [e2]
    refine (eLpNorm_add_le hχ.aestronglyMeasurable (hχ.aestronglyMeasurable.mul (hD n).1.norm)
      h4).trans (add_le_add le_rfl (le_trans (le_of_eq ?_) (hb n)))
    exact eLpNorm_congr_norm_ae (.of_forall fun z => by simp [norm_smul])
  have hfin : eLpNorm χ 4 volume + N ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(hχ.memLp_of_hasCompactSupport hχc).2.ne, hN⟩
  set C : ℝ := 2 * (K + ε)
  have hC : 0 ≤ C := mul_nonneg zero_le_two (add_nonneg hH.bound_nonneg hH.slope_nonneg)
  set G : ℝ × ℝ → ℝ := fun z => S.indicator (fun _ => C) z + 2 * C * ‖q z‖
  have hG0 : ∀ z, 0 ≤ G z := fun z =>
    add_nonneg (indicator_nonneg (fun _ _ => hC) z) (by positivity)
  have hG : MemLp G 4 volume := (memLp_indicator_const 4 measurableSet_closedBall C
    (Or.inr (isCompact_closedBall z₀ r).measure_lt_top.ne)).add (hq.norm.const_mul _)
  have hlim := hF.tendsto_quotientError_div hH hU hRU hv hh hr h0 hae
  have hm : Tendsto (fun n => eLpNorm (fun z => min (e n z) (G z)) 4 volume) atTop (𝓝 0) := by
    refine LP.tendsto_eLpNorm_zero_of_dominated (by simp) h4' (fun n => (hem n).inf hG.1) hG
      (fun n => .of_forall fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (he0 n z) (hG0 z)), Real.norm_of_nonneg (hG0 z)]
      exact min_le_right _ _
    · filter_upwards [hlim] with z hz
      by_cases hzS : z ∈ S
      · refine squeeze_zero (fun n => le_min (he0 n z) (hG0 z)) (fun n => min_le_left _ _) ?_
        simpa only [e, indicator_of_mem hzS] using hz hzS
      · simp [e, hzS, hG0 z]
  have hq' : Tendsto (fun n => eLpNorm (fun z => q (z + h n • v) - q z) 4 volume) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_comp_add_sub h4 h4' hq).comp ?_
    simpa using h0.smul_const v
  have h2 : ∀ n, eLpNorm (e n) 4 volume ≤ eLpNorm (fun z => min (e n z) (G z)) 4 volume +
      ENNReal.ofReal C * eLpNorm (fun z => q (z + h n • v) - q z) 4 volume := fun n => by
    have hd : AEStronglyMeasurable (fun z => q (z + h n • v) - q z) volume := (hqh n).1.sub hq.1
    refine (eLpNorm_mono_ae_real (g := fun z => min (e n z) (G z) +
      C * ‖q (z + h n • v) - q z‖) ?_).trans ((eLpNorm_add_le ((hem n).inf hG.1)
        (hd.norm.const_mul C) h4).trans (add_le_add le_rfl
          ((eLpNorm_const_mul_le hC _).trans_eq (by rw [eLpNorm_norm]))))
    filter_upwards [hF.norm_quotientError_le hH hU hRU hv (hh n) (hr n)] with z hz
    rw [Real.norm_of_nonneg (he0 n z)]
    by_cases hzS : z ∈ S
    · have h3 : e n z ≤ C * (1 + ‖q z‖ + ‖q (z + h n • v)‖) := by
        simp only [e, indicator_of_mem hzS]
        exact (div_le_iff₀ (hX0 n z)).2 (hz hzS)
      have h5 : ‖q (z + h n • v)‖ ≤ ‖q z‖ + ‖q (z + h n • v) - q z‖ := by
        simpa using norm_add_le (q z) (q (z + h n • v) - q z)
      have h6 : e n z ≤ G z + C * ‖q (z + h n • v) - q z‖ := by
        simp only [G, indicator_of_mem hzS]
        nlinarith [mul_le_mul_of_nonneg_left h5 hC]
      rcases min_choice (e n z) (G z) with h7 | h7 <;> rw [h7]
      · exact le_add_of_nonneg_right (by positivity)
      · exact h6
    · have h3 : e n z = 0 := indicator_of_notMem hzS _
      rw [h3]
      exact add_nonneg (le_min le_rfl (hG0 z)) (by positivity)
  have h3 : Tendsto (fun n => (eLpNorm (fun z => min (e n z) (G z)) 4 volume + ENNReal.ofReal C *
      eLpNorm (fun z => q (z + h n • v) - q z) 4 volume) * (eLpNorm χ 4 volume + N)) atTop
        (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := eLpNorm χ 4 volume + N)
      (hm.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hq'
        (Or.inr ENNReal.ofReal_ne_top))) (Or.inr hfin)
    simpa using this
  have h5 : ∀ n, MemLp (fun z => min (e n z) (G z)) 4 volume := fun n =>
    hG.mono ((hem n).inf hG.1) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_min (he0 n z) (hG0 z)), Real.norm_of_nonneg (hG0 z)]
      exact min_le_right _ _)
  have h6 : ∀ n, eLpNorm (fun z => χ z • E n z) 2 volume ≤ _ := fun n =>
    (h1 n).trans (mul_le_mul_left (h2 n) _)
  exact ⟨fun n => ⟨hχ.aestronglyMeasurable.smul (hEm n), (h6 n).trans_lt (ENNReal.mul_lt_top
      (ENNReal.add_lt_top.2 ⟨(h5 n).2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hqh n).sub hq).2⟩)
      hfin.lt_top)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le) h6⟩

/-- The derivatives of two difference quotients, cut off, are near each other in `L²`. -/
theorem eLpNorm_quotient_sub_le (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    {C : ℝ≥0} (hC : IsCutConstant 2 ε C) {v : ℝ × ℝ} {χ η : ℝ × ℝ → ℝ} {c : ℝ}
    (hRU : tsupport η ⊆ U) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη1 : ∀ z, |η z| ≤ 1)
    (hc : ∀ z, ‖fderiv ℝ η z‖ ≤ c) (hχη : ∀ z ∈ tsupport η, χ z = 1) {h k : ℝ}
    (hh : MemLp (fun z => χ z • quotientError H F Fs Ft v h z) 2 volume)
    (hk : MemLp (fun z => χ z • quotientError H F Fs Ft v k z) 2 volume) :
    eLpNorm (fun z => η z • (diffQuotient v h Fs z - diffQuotient v k Fs z)) 2 volume +
      eLpNorm (fun z => η z • (diffQuotient v h Ft z - diffQuotient v k Ft z)) 2 volume ≤
    C * (eLpNorm (fun z => χ z • quotientError H F Fs Ft v h z) 2 volume +
      eLpNorm (fun z => χ z • quotientError H F Fs Ft v k z) 2 volume + ENNReal.ofReal (K + c) *
        eLpNorm (fun z => diffQuotient v h F z - diffQuotient v k F z) 2 volume) := by
  have := isAddHaarMeasure_plane
  have hK := hH.bound_nonneg
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hF2 : MemLp F 2 volume := hF.continuous.memLp_of_hasCompactSupport hF.hasCompactSupport
  have hu : MemLp (fun z => diffQuotient v h F z - diffQuotient v k F z) 2 volume :=
    (memLp_diffQuotient hF2 v h).sub (memLp_diffQuotient hF2 v k)
  have hsub : ∀ {w : ℝ × ℝ} {g : ℝ × ℝ → ℂ}, HasWeakPartial univ w F g → HasWeakPartial univ w
      (fun z => diffQuotient v h F z - diffQuotient v k F z)
      fun z => diffQuotient v h g z - diffQuotient v k g z := fun hg => by
    refine ((HasWeakPartial.diffQuotient hg v h).add
      ((HasWeakPartial.diffQuotient hg v k).const_smul (-1))).congr (.of_forall fun z => ?_)
        (.of_forall fun z => ?_) <;> simp [sub_eq_add_neg]
  refine (hC η c hη hηc hη1 hc _ _ _ (fun z => ‖χ z • quotientError H F Fs Ft v h z‖ +
    ‖χ z • quotientError H F Fs Ft v k z‖ + K * ‖diffQuotient v h F z - diffQuotient v k F z‖) hu
    ((memLp_diffQuotient hF.memLp_s.1 v h).sub (memLp_diffQuotient hF.memLp_s.1 v k))
    ((memLp_diffQuotient hF.memLp_t.1 v h).sub (memLp_diffQuotient hF.memLp_t.1 v k))
    (hsub hF.weak_s) (hsub hF.weak_t) ((hh.norm.add hk.norm).add (hu.norm.const_mul K))
    (.of_forall fun z hz => ?_)).trans ?_
  · rw [abs_of_nonneg (by positivity), hχη z hz, one_smul, one_smul]
    set L := fderiv ℝ H (z, jet F Fs Ft z)
    set q := jet F Fs Ft
    have e : diffQuotient v h Fs z - diffQuotient v k Fs z +
        I * (diffQuotient v h Ft z - diffQuotient v k Ft z) =
        quotientError H F Fs Ft v h z - quotientError H F Fs Ft v k z +
          L (0, diffQuotient v h q z - diffQuotient v k q z) := by
      have e1 : ((0 : ℝ × ℝ), diffQuotient v h q z - diffQuotient v k q z) =
          (v, diffQuotient v h q z) - (v, diffQuotient v k q z) := by simp
      rw [e1, map_sub]
      simp only [quotientError]
      ring
    have h1 := hH.fderiv_le_add (x := (z, q z)) (hRU hz)
      (0, diffQuotient v h q z - diffQuotient v k q z)
    have h2 : ‖((0 : ℝ × ℝ), diffQuotient v h q z - diffQuotient v k q z).2.2‖ ≤
        ‖diffQuotient v h Fs z - diffQuotient v k Fs z‖ +
          ‖diffQuotient v h Ft z - diffQuotient v k Ft z‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h2 hH.slope_nonneg
    have h4 : ‖((0 : ℝ × ℝ), diffQuotient v h q z - diffQuotient v k q z).2.1‖ =
        ‖diffQuotient v h F z - diffQuotient v k F z‖ := rfl
    rw [h4, norm_zero, mul_zero, zero_add] at h1
    rw [Pi.sub_apply, Pi.sub_apply, e]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (quotientError H F Fs Ft v h z) (quotientError H F Fs Ft v k z)]
  · refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_add hK hc0, add_mul, ← add_assoc]
    refine add_le_add ?_ le_rfl
    refine (eLpNorm_add_le (hh.1.norm.add hk.1.norm) (hu.1.norm.const_mul K) one_le_two).trans
      (add_le_add ?_ ((eLpNorm_const_mul_le hK _).trans_eq (by rw [eLpNorm_norm])))
    refine (eLpNorm_add_le hh.1.norm hk.1.norm one_le_two).trans_eq ?_
    rw [eLpNorm_norm, eLpNorm_norm]

/-- **Second derivatives**: the derivative of the solution along a vector has weak derivatives in
`L⁴`, and these solve the linearised equation. -/
theorem exists_second (hF : IsDiscSolution H z₀ R F Fs Ft) (hH : IsSmallTerm U K ε H)
    (hU : IsOpen U) (hR : 0 < R) (hRU : ball z₀ R ⊆ U) {C₂ C₄ : ℝ≥0} (h2 : IsCutConstant 2 ε C₂)
    (h4 : IsCutConstant 4 ε C₄) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    ∃ A B : ℝ × ℝ → ℂ, MemLp A 4 (volume.restrict (ball z₀ (R / 4))) ∧
      MemLp B 4 (volume.restrict (ball z₀ (R / 4))) ∧
      HasWeakPartial (ball z₀ (R / 4)) (1, 0) (fun z => v.1 • Fs z + v.2 • Ft z) A ∧
      HasWeakPartial (ball z₀ (R / 4)) (0, 1) (fun z => v.1 • Fs z + v.2 • Ft z) B ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ (R / 4)), A z + I * B z =
        fderiv ℝ H (z, jet F Fs Ft z) (v, v.1 • Fs z + v.2 • Ft z, A z, B z) := by
  have := isAddHaarMeasure_plane
  have e4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have e4' : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  set q := jet F Fs Ft
  set Fv : ℝ × ℝ → ℂ := fun z => v.1 • Fs z + v.2 • Ft z with hFvd
  have hq : MemLp q 4 volume := hF.memLp_jet
  have hF2 : MemLp F 2 volume := hF.continuous.memLp_of_hasCompactSupport hF.hasCompactSupport
  have hF4 : MemLp F 4 volume := hF.continuous.memLp_of_hasCompactSupport hF.hasCompactSupport
  have hFv2 : MemLp Fv 2 volume := (hF.memLp_s.1.const_smul v.1).add (hF.memLp_t.1.const_smul v.2)
  have hFv4 : MemLp Fv 4 volume := (hF.memLp_s.2.const_smul v.1).add (hF.memLp_t.2.const_smul v.2)
  have hwv : HasWeakPartial univ v F Fv := hF.weak_combination v
  -- the steps
  set k : ℕ → ℝ := fun n => R / 8 / (n + 1) with hk
  have hk0 : ∀ n, 0 < k n := fun n => by positivity
  have hkR : ∀ n, k n ≤ R / 8 := fun n => div_le_self (by positivity) (by simp)
  have hklim : Tendsto k atTop (𝓝 0) := by
    simpa [hk, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (R / 8)
  obtain ⟨ns, hns, hae⟩ := exists_seq_ae_of_tendsto_eLpNorm (p := 4) (by simp)
    (f := fun n z => q (z + k n • v)) (fun n => hq.comp_measurePreserving
      (measurePreserving_add_right volume _)) hq ((tendsto_eLpNorm_comp_add_sub e4 e4' hq).comp (by
        simpa using hklim.smul_const v))
  set h : ℕ → ℝ := fun n => k (ns n) with hh
  have hh0 : ∀ n, h n ≠ 0 := fun n => (hk0 _).ne'
  have hhR : ∀ n, 3 * R / 4 + |h n| < R := fun n => by
    rw [abs_of_pos (hk0 _)]
    linarith [hkR (ns n)]
  have hhlim : Tendsto h atTop (𝓝 0) := hklim.comp hns.tendsto_atTop
  -- the cut-offs
  set χ : ContDiffBump z₀ := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩ with hχ
  set η : ContDiffBump z₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩ with hη
  have hχ1 : ∀ z, |χ z| ≤ 1 := fun z => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hη1 : ∀ z, |η z| ≤ 1 := fun z => by rw [abs_of_nonneg η.nonneg]; exact η.le_one
  have hχη : ∀ z ∈ tsupport η, χ z = 1 := fun z hz => by
    rw [η.tsupport_eq] at hz
    exact χ.one_of_mem_closedBall hz
  have hηU : tsupport η ⊆ U := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_ball (by simp only [hη]; linarith)).trans hRU
  obtain ⟨c, hc⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  obtain ⟨N, hN, hNb⟩ := hF.exists_quotient_bound hH hU hRU h4 hv (r := 3 * R / 4) χ.contDiff
    χ.tsupport_eq.le hχ1
  have hDm : ∀ {g : ℝ × ℝ → ℂ} {p : ℝ≥0∞}, MemLp g p volume → ∀ n,
      MemLp (diffQuotient v (h n) g) p volume := fun hg n => memLp_diffQuotient hg v _
  have hb : ∀ n, eLpNorm (fun z => χ z • diffQuotient v (h n) q z) 4 volume ≤
      eLpNorm Fv 4 volume + N := fun n => by
    have hχm : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 4 volume →
        AEStronglyMeasurable (fun z => ‖χ z • diffQuotient v (h n) g z‖) volume := fun hg =>
      (χ.continuous.aestronglyMeasurable.smul (hDm hg n).1).norm
    refine (eLpNorm_mono_real (g := fun z => ‖diffQuotient v (h n) F z‖ +
      (‖χ z • diffQuotient v (h n) Fs z‖ + ‖χ z • diffQuotient v (h n) Ft z‖)) fun z => ?_).trans
      ((eLpNorm_add_le (hDm hF4 n).1.norm ((hχm hF.memLp_s.2).add (hχm hF.memLp_t.2)) e4).trans
        (add_le_add ?_ ?_))
    · refine max_le ?_ (max_le ?_ ?_)
      · have h1 : ‖χ z • diffQuotient v (h n) F z‖ ≤ ‖diffQuotient v (h n) F z‖ := by
          rw [norm_smul (χ z)]
          exact mul_le_of_le_one_left (norm_nonneg (diffQuotient v (h n) F z)) (hχ1 z)
        exact h1.trans (le_add_of_nonneg_right (by positivity))
      · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))
      · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _))
    · rw [eLpNorm_norm]
      exact eLpNorm_diffQuotient_le e4 e4' hF.continuous hF.hasCompactSupport hFv4 hwv _
    · refine (eLpNorm_add_le (hχm hF.memLp_s.2) (hχm hF.memLp_t.2) e4).trans ?_
      rw [eLpNorm_norm, eLpNorm_norm]
      exact hNb _ (hh0 n) (hhR n)
  obtain ⟨hEm, hE⟩ := hF.tendsto_eLpNorm_quotientError hH hU hRU hv (r := 3 * R / 4) χ.continuous
    χ.tsupport_eq.le hh0 hhR hhlim hae (ENNReal.add_ne_top.2 ⟨hFv4.2.ne, hN⟩) hb
  have hhne : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hhlim, .of_forall hh0⟩
  have hFl : Tendsto (fun n => eLpNorm (fun z => diffQuotient v (h n) F z - Fv z) 2 volume) atTop
      (𝓝 0) := (tendsto_eLpNorm_diffQuotient_sub one_le_two (by simp) hF.continuous
        hF.hasCompactSupport hFv2 hwv).comp hhne
  set t : ℕ → ℝ≥0∞ := fun n => C₂ * (eLpNorm (fun z => χ z • quotientError H F Fs Ft v (h n) z) 2
    volume + ENNReal.ofReal (K + c) * eLpNorm (fun z => diffQuotient v (h n) F z - Fv z) 2 volume)
  have ht : Tendsto t atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (C₂ : ℝ≥0∞)) (hE.add (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (K + c)) hFl (Or.inr ENNReal.ofReal_ne_top))) (Or.inr ENNReal.coe_ne_top)
    simpa only [mul_zero, add_zero] using this
  have hcau : ∀ n m,
      eLpNorm (fun z => η z • (diffQuotient v (h n) Fs z - diffQuotient v (h m) Fs z)) 2 volume +
        eLpNorm (fun z => η z • (diffQuotient v (h n) Ft z - diffQuotient v (h m) Ft z)) 2 volume ≤
          t n + t m := fun n m => by
    refine (hF.eLpNorm_quotient_sub_le hH h2 hηU η.contDiff η.hasCompactSupport hη1 hc hχη (hEm n)
      (hEm m)).trans ?_
    have h1 : eLpNorm (fun z => diffQuotient v (h n) F z - diffQuotient v (h m) F z) 2 volume ≤
        eLpNorm (fun z => diffQuotient v (h n) F z - Fv z) 2 volume +
          eLpNorm (fun z => diffQuotient v (h m) F z - Fv z) 2 volume := by
      refine le_trans (le_of_eq ?_) (eLpNorm_sub_le ((hDm hF2 n).1.sub hFv2.1)
        ((hDm hF2 m).1.sub hFv2.1) one_le_two)
      congr 1
      funext z
      simp only [Pi.sub_apply]
      abel
    calc _ ≤ _ := mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right h1 _)) _
      _ = _ := by ring
  -- the limits
  have hfm : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 2 volume → ∀ n,
      MemLp (fun z => η z • diffQuotient v (h n) g z) 2 volume := fun hg n =>
    memLp_smul_of_restrict η.continuous η.hasCompactSupport ((hDm hg n).restrict _)
  have hex : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 2 volume → (∀ n m, eLpNorm (fun z => η z •
      (diffQuotient v (h n) g z - diffQuotient v (h m) g z)) 2 volume ≤ t n + t m) →
      ∃ A, MemLp A 2 volume ∧ Tendsto (fun n => eLpNorm
        ((fun z => η z • diffQuotient v (h n) g z) - A) 2 volume) atTop (𝓝 0) :=
      fun {g} hg hgc => by
    refine exists_tendsto_eLpNorm_of_cauchy (hfm hg) fun e he => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht (ENNReal.ofReal (e / 2))
      (by simpa using he))
    refine ⟨M, fun n hn m hm => ENNReal.toReal_le_of_le_ofReal he.le ?_⟩
    have e1 : (fun z => η z • diffQuotient v (h n) g z) -
        (fun z => η z • diffQuotient v (h m) g z) =
          fun z => η z • (diffQuotient v (h n) g z - diffQuotient v (h m) g z) := by
      funext z
      rw [Pi.sub_apply, smul_sub]
    rw [e1]
    refine (hgc n m).trans ((add_le_add (hM n hn) (hM m hm)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  obtain ⟨A, hA, hAl⟩ := hex hF.memLp_s.1 fun n m => le_self_add.trans (hcau n m)
  obtain ⟨B, hB, hBl⟩ := hex hF.memLp_t.1 fun n m => le_add_self.trans (hcau n m)
  set D := ball z₀ (R / 4) with hD
  have hη1' : ∀ z ∈ D, η z = 1 := fun z hz => η.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hχ1' : ∀ z ∈ D, χ z = 1 := fun z hz => χ.one_of_mem_closedBall
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by simp only [hχ]; linarith)) hz)
  have hDU : ∀ z ∈ D, z ∈ ball z₀ R ∧ z ∈ closedBall z₀ (3 * R / 4) := fun z hz =>
    ⟨ball_subset_ball (by linarith) hz,
      ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩
  set μ := (volume : Measure (ℝ × ℝ)).restrict D with hμ
  have hres : ∀ {g : ℝ × ℝ → ℂ} {A : ℝ × ℝ → ℂ}, Tendsto (fun n => eLpNorm
      ((fun z => η z • diffQuotient v (h n) g z) - A) 2 volume) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (diffQuotient v (h n) g - A) 2 μ) atTop (𝓝 0) := fun {g A} hg => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun n => zero_le)
      fun n => (le_of_eq (eLpNorm_congr_ae ?_)).trans (eLpNorm_restrict_le _ _ _ _)
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, hη1' z hz, one_smul]
  have hFl' : Tendsto (fun n => eLpNorm (diffQuotient v (h n) F - Fv) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFl (fun n => zero_le)
      fun n => eLpNorm_restrict_le _ _ _ _
  have hweak : ∀ {w : ℝ × ℝ} {g A : ℝ × ℝ → ℂ}, MemLp g 2 volume → MemLp A 2 volume →
      HasWeakPartial univ w F g →
      Tendsto (fun n => eLpNorm (diffQuotient v (h n) g - A) 2 μ) atTop (𝓝 0) →
      HasWeakPartial D w Fv A := fun {w g A} hg hA hwg hl =>
    HasWeakPartial.of_tendsto (p := 2) (l := atTop)
      (fun n => (HasWeakPartial.diffQuotient hwg v (h n)).mono (subset_univ _))
      (fun n => (hDm hF2 n).restrict _) (fun n => (hDm hg n).restrict _) (hFv2.restrict _)
      (hA.restrict _) hFl' hl
  obtain ⟨n₁, hn₁, e₁⟩ := exists_seq_ae_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hDm hF.memLp_s.1 n).restrict _) (hA.restrict _) (hres hAl)
  obtain ⟨n₂, hn₂, e₂⟩ := exists_seq_ae_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hDm hF.memLp_t.1 (n₁ n)).restrict _) (hB.restrict _)
    ((hres hBl).comp hn₁.tendsto_atTop)
  obtain ⟨n₃, hn₃, e₃⟩ := exists_seq_ae_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hDm hF2 (n₁ (n₂ n))).restrict _) (hFv2.restrict _)
    (hFl'.comp (hn₁.comp hn₂).tendsto_atTop)
  set σ : ℕ → ℕ := fun n => n₁ (n₂ (n₃ n)) with hσ
  have hσl : Tendsto σ atTop atTop := (hn₁.comp (hn₂.comp hn₃)).tendsto_atTop
  have hae' : ∀ᵐ z ∂μ, Tendsto (fun n => diffQuotient v (h (σ n)) Fs z) atTop (𝓝 (A z)) ∧
      Tendsto (fun n => diffQuotient v (h (σ n)) Ft z) atTop (𝓝 (B z)) ∧
      Tendsto (fun n => diffQuotient v (h (σ n)) F z) atTop (𝓝 (Fv z)) := by
    filter_upwards [e₁, e₂, e₃] with z t₁ t₂ t₃
    exact ⟨t₁.comp (hn₂.comp hn₃).tendsto_atTop, t₂.comp hn₃.tendsto_atTop, t₃⟩
  have hfour : ∀ {g A : ℝ × ℝ → ℂ}, MemLp g 4 volume → MemLp A 2 volume →
      (∀ n, eLpNorm (fun z => χ z • diffQuotient v (h n) g z) 4 volume ≤ N) →
      (∀ᵐ z ∂μ, Tendsto (fun n => diffQuotient v (h (σ n)) g z) atTop (𝓝 (A z))) →
      MemLp A 4 μ := fun {g A} hg hA hgN hl => by
    refine ⟨(hA.restrict _).1, (((Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n =>
      ((hDm hg (σ n)).restrict D).1) A hl).trans (liminf_le_of_frequently_le'
        (Frequently.of_forall fun n => ?_)))).trans_lt hN.lt_top⟩
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_restrict_le _ _ _ D).trans (hgN (σ n)))
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [hχ1' z hz, one_smul]
  refine ⟨A, B, hfour hF.memLp_s.2 hA (fun n => le_self_add.trans (hNb _ (hh0 n) (hhR n)))
      (hae'.mono fun z hz => hz.1),
    hfour hF.memLp_t.2 hB (fun n => le_add_self.trans (hNb _ (hh0 n) (hhR n)))
      (hae'.mono fun z hz => hz.2.1),
    hweak hF.memLp_s.1 hA hF.weak_s (hres hAl), hweak hF.memLp_t.1 hB hF.weak_t (hres hBl), ?_⟩
  filter_upwards [hae', ae_restrict_of_ae (ae_all_iff.2 fun n => hF.quotient_equation hv (hhR n)),
    self_mem_ae_restrict measurableSet_ball] with z hz hqe hzD
  have hd : DifferentiableAt ℝ H (z, q z) :=
    (hH.contDiffOn.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hRU (hDU z hzD).1, mem_univ _⟩)).differentiableAt (by simp)
  have hl := tendsto_quotient_fderiv hd (hhne.comp hσl) (ξ := fun n =>
    (v, diffQuotient v (h (σ n)) F z, diffQuotient v (h (σ n)) Fs z, diffQuotient v (h (σ n)) Ft z))
    (tendsto_const_nhds.prodMk_nhds (hz.2.2.prodMk_nhds (hz.1.prodMk_nhds hz.2.1)))
  refine tendsto_nhds_unique ((hz.1.add (hz.2.1.const_mul I)).congr fun n => ?_) hl
  have e : ∀ g : ℝ × ℝ → ℂ, g (z + h (σ n) • v) = g z + h (σ n) • diffQuotient v (h (σ n)) g z :=
    fun g => by rw [smul_inv_smul₀ (hh0 _), add_sub_cancel]
  rw [(hqe (σ n) (hDU z hzD).2).2.2, e F, e Fs, e Ft]
  rfl

end IsDiscSolution

end FloerAnalysis
