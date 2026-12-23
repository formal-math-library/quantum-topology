/-
Forms of finite order on a product of two spaces, and liftings in one factor.
-/
import Canon.Lemmas.Analysis.JetWave
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Liftings in one factor

A form of finite order on a product is determined by its values on products of functions.  If
the forms on the first factor with some vanishing conditions lift with bounds, then so do the
forms on the product with these conditions in the first variable.

## Main results

* `JetTensor.eq_zero_of_tmul`: products determine the form.
* `JetTensor.exists_tensor_lift`: lifting in the first factor.
-/

open EllipticTorus Filter Set JetBoundedForm JetWave
open scoped ContDiff Topology

noncomputable section

namespace JetTensor

variable {X₁ X₂ V : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of a map in the first variable and a function in the second. -/
def tmul : smoothMaps X₁ V →ₗ[ℝ] smoothMaps X₂ ℝ →ₗ[ℝ] smoothMaps (X₁ × X₂) V :=
  LinearMap.mk₂ ℝ
    (fun u g => ⟨fun p => g.1 p.2 • u.1 p.1,
      show ContDiff ℝ ∞ fun p : X₁ × X₂ => g.1 p.2 • u.1 p.1 from
        ((show ContDiff ℝ ∞ g.1 from g.2).comp contDiff_snd).smul
          ((show ContDiff ℝ ∞ u.1 from u.2).comp contDiff_fst)⟩)
    (fun _ _ _ => Subtype.ext <| funext fun _ => smul_add _ _ _)
    (fun _ _ _ => Subtype.ext <| funext fun _ => smul_comm _ _ _)
    (fun _ _ _ => Subtype.ext <| funext fun _ => add_smul _ _ _)
    fun _ _ _ => Subtype.ext <| funext fun _ => mul_smul _ _ _

/-- The value of a product. -/
theorem tmul_apply (u : smoothMaps X₁ V) (g : smoothMaps X₂ ℝ) (p : X₁ × X₂) :
    (tmul u g).1 p = g.1 p.2 • u.1 p.1 := rfl

/-- The derivatives of a product are bounded by those of the factors. -/
theorem norm_iteratedFDeriv_tmul_le (u : smoothMaps X₁ V) (g : smoothMaps X₂ ℝ) {N : ℕ}
    {cu cg : ℝ} (hcg : 0 ≤ cg) (p : X₁ × X₂)
    (hu : ∀ i ≤ N, ‖iteratedFDeriv ℝ i u.1 p.1‖ ≤ cu)
    (hg : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g.1 p.2‖ ≤ cg) {i : ℕ} (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (tmul u g).1 p‖ ≤ 2 ^ N * (cg * cu) := by
  have hud : ContDiff ℝ ∞ u.1 := u.2
  have hgd : ContDiff ℝ ∞ g.1 := g.2
  have hcu : 0 ≤ cu := (norm_nonneg _).trans (hu 0 (Nat.zero_le N))
  have h1 : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun q : X₁ × X₂ => u.1 q.1) p‖ ≤ cu := fun j hj => by
    show ‖iteratedFDeriv ℝ j (u.1 ∘ ContinuousLinearMap.fst ℝ X₁ X₂) p‖ ≤ cu
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hud _ (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hu j (hj.trans hi)))
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ X₁ X₂)
  have h2 : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun q : X₁ × X₂ => g.1 q.2) p‖ ≤ cg := fun j hj => by
    show ‖iteratedFDeriv ℝ j (g.1 ∘ ContinuousLinearMap.snd ℝ X₁ X₂) p‖ ≤ cg
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hgd _ (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hg j (hj.trans hi)))
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ X₁ X₂)
  refine (norm_iteratedFDeriv_smul_le (hgd.comp contDiff_snd) (hud.comp contDiff_fst) p
    (n := i) (WithTop.coe_le_coe.2 le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun q : X₁ × X₂ => g.1 q.2) p‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun q : X₁ × X₂ => u.1 q.1) p‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (cg * cu) :=
        Finset.sum_le_sum fun j hj => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (h2 j (Nat.lt_succ_iff.1
            (Finset.mem_range.1 hj))) (h1 _ (Nat.sub_le i j)) (norm_nonneg _) hcg)
            (Nat.cast_nonneg _)
    _ = 2 ^ i * (cg * cu) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_num
    _ ≤ 2 ^ N * (cg * cu) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (mul_nonneg hcg hcu)

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- The chart of a product given by charts of the factors. -/
def prodChart (T₁ : X₁ ≃L[ℝ] (ι₁ → ℝ)) (T₂ : X₂ ≃L[ℝ] (ι₂ → ℝ)) :
    (X₁ × X₂) ≃L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
  (T₁.prodCongr T₂).trans (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ fun _ => ℝ).symm

variable {T₁ : X₁ ≃L[ℝ] (ι₁ → ℝ)} {T₂ : X₂ ≃L[ℝ] (ι₂ → ℝ)} {b₁ : ι₁ → ℝ} {b₂ : ι₂ → ℝ}
  {χ₁ : X₁ → ℝ} {χ₂ : X₂ → ℝ} {L₁ U₁ : Set X₁} {L₂ U₂ : Set X₂}

omit [Fintype ι₁] [Fintype ι₂] in
/-- The product chart, coordinate by coordinate. -/
theorem prodChart_add_elim (p : X₁ × X₂) :
    prodChart T₁ T₂ p + Sum.elim b₁ b₂ = Sum.elim (T₁ p.1 + b₁) (T₂ p.2 + b₂) :=
  funext fun j => by cases j <;> rfl

omit [Fintype ι₁] [Fintype ι₂] in
/-- The product of two windows is a window. -/
theorem isWindow_prod (h₁ : IsWindow T₁ b₁ χ₁ L₁ U₁) (h₂ : IsWindow T₂ b₂ χ₂ L₂ U₂) :
    IsWindow (prodChart T₁ T₂) (Sum.elim b₁ b₂) (fun p => χ₁ p.1 * χ₂ p.2) (L₁ ×ˢ L₂)
      (U₁ ×ˢ U₂) := by
  have hts : tsupport (fun p : X₁ × X₂ => χ₁ p.1 * χ₂ p.2) ⊆ tsupport χ₁ ×ˢ tsupport χ₂ :=
    closure_minimal (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      ((isClosed_tsupport χ₁).prod (isClosed_tsupport χ₂))
  refine ⟨(h₁.contDiff.comp contDiff_fst).mul (h₂.contDiff.comp contDiff_snd),
    (h₁.hasCompactSupport.isCompact.prod h₂.hasCompactSupport.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hts,
    hts.trans (prod_mono h₁.tsupport_subset h₂.tsupport_subset), fun p hp j _ => ?_, ?_⟩
  · rw [prodChart_add_elim]
    cases j with
    | inl j => exact h₁.mapsTo _ (hts hp).1 j trivial
    | inr j => exact h₂.mapsTo _ (hts hp).2 j trivial
  · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    have e₁ := h₁.eventually_eq_one.filter_mono (nhds_le_nhdsSet hp.1)
    have e₂ := h₂.eventually_eq_one.filter_mono (nhds_le_nhdsSet hp.2)
    exact ((continuous_fst.tendsto p).eventually e₁).and ((continuous_snd.tendsto p).eventually e₂)
      |>.mono fun q hq => by rw [hq.1, hq.2, one_mul]

/-- The characters of a sum of index sets are products. -/
theorem character_sumElim (μ : ι₁ ⊕ ι₂ → ℤ) (y₁ : ι₁ → ℝ) (y₂ : ι₂ → ℝ) :
    character μ (Sum.elim y₁ y₂) = character (μ ∘ Sum.inl) y₁ * character (μ ∘ Sum.inr) y₂ := by
  simp [character, Fintype.sum_sum_type, mul_add, Complex.exp_add]

/-- A plane wave of a product is a product of plane waves. -/
theorem wave_prodChart (μ : ι₁ ⊕ ι₂ → ℤ) (p : X₁ × X₂) :
    (wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ).1 p =
      (wave T₁ b₁ (μ ∘ Sum.inl)).1 p.1 * (wave T₂ b₂ (μ ∘ Sum.inr)).1 p.2 := by
  show character μ (prodChart T₁ T₂ p + Sum.elim b₁ b₂) = _
  rw [prodChart_add_elim, character_sumElim]
  rfl

/-- Both factors of a weight are at most the weight. -/
theorem weight_le_weight (μ : ι₁ ⊕ ι₂ → ℤ) :
    weight (μ ∘ Sum.inl) ≤ weight μ ∧ weight (μ ∘ Sum.inr) ≤ weight μ := by
  simp only [weight, Fintype.sum_sum_type, Function.comp_apply]
  constructor <;> linarith [Finset.sum_nonneg fun (j : ι₁) (_ : j ∈ Finset.univ) =>
    abs_nonneg ((μ (Sum.inl j) : ℤ) : ℝ), Finset.sum_nonneg fun (j : ι₂) (_ : j ∈ Finset.univ) =>
    abs_nonneg ((μ (Sum.inr j) : ℤ) : ℝ)]

/-- The coefficients of a product are the products of the coefficients. -/
theorem waveCoeff_prod (h₁ : IsWindow T₁ b₁ χ₁ L₁ U₁) (h₂ : IsWindow T₂ b₂ χ₂ L₂ U₂)
    {f₁ : X₁ → ℂ} {f₂ : X₂ → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (μ : ι₁ ⊕ ι₂ → ℤ) :
    waveCoeff (prodChart T₁ T₂) (Sum.elim b₁ b₂) (fun p => χ₁ p.1 * χ₂ p.2)
        (fun p => f₁ p.1 * f₂ p.2) μ =
      waveCoeff T₁ b₁ χ₁ f₁ (μ ∘ Sum.inl) * waveCoeff T₂ b₂ χ₂ f₂ (μ ∘ Sum.inr) := by
  set P₁ := periodize (localise T₁ b₁ χ₁ f₁) with hP₁
  set P₂ := periodize (localise T₂ b₂ χ₂ f₂) with hP₂
  have hd₁ : ContDiff ℝ ∞ P₁ :=
    contDiff_periodize (h₁.tsupport_localise _) (h₁.contDiff_localise hf₁)
  have hd₂ : ContDiff ℝ ∞ P₂ :=
    contDiff_periodize (h₂.tsupport_localise _) (h₂.contDiff_localise hf₂)
  have hn₁ := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 (isPeriodic_periodize _) hd₁)
  have hn₂ := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 (isPeriodic_periodize _) hd₂)
  let c : (ι₁ ⊕ ι₂ → ℤ) → ℂ := fun μ => coeff P₁ (μ ∘ Sum.inl) * coeff P₂ (μ ∘ Sum.inr)
  let e : (ι₁ ⊕ ι₂ → ℤ) ≃ (ι₁ → ℤ) × (ι₂ → ℤ) := Equiv.sumArrowEquivProdArrow ι₁ ι₂ ℤ
  have hc : kerNorm 0 c ≠ ⊤ := by
    have hs : Summable fun μ => ‖c μ‖ :=
      (e.summable_iff.2 (hn₁.mul_norm hn₂)).congr fun μ => rfl
    rw [kerNorm]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    simp only [← ofReal_norm]
    exact hs.tsum_ofReal_ne_top
  suffices periodize (localise (prodChart T₁ T₂) (Sum.elim b₁ b₂) (fun p => χ₁ p.1 * χ₂ p.2)
      fun p => f₁ p.1 * f₂ p.2) = fourierSeries c by
    rw [waveCoeff, this, coeff_fourierSeries hc]
    rfl
  funext y
  have hsplit : periodize (localise (prodChart T₁ T₂) (Sum.elim b₁ b₂)
      (fun p => χ₁ p.1 * χ₂ p.2) fun p => f₁ p.1 * f₂ p.2) y =
      P₁ (y ∘ Sum.inl) * P₂ (y ∘ Sum.inr) := by
    have hinv : (prodChart T₁ T₂).symm ((fun j => Int.fract (y j)) - Sum.elim b₁ b₂) =
        (T₁.symm ((fun j => Int.fract (y (Sum.inl j))) - b₁),
          T₂.symm ((fun j => Int.fract (y (Sum.inr j))) - b₂)) := by
      refine (prodChart T₁ T₂).injective ?_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine funext fun j => ?_
      cases j with
      | inl j =>
        exact (congrFun (T₁.apply_symm_apply ((fun k => Int.fract (y (Sum.inl k))) - b₁)) j).symm
      | inr j =>
        exact (congrFun (T₂.apply_symm_apply ((fun k => Int.fract (y (Sum.inr k))) - b₂)) j).symm
    simp only [periodize, localise, hinv, hP₁, hP₂, Function.comp_apply, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [hsplit, hP₁, hP₂]
  rw [congrFun (eq_fourierSeries (isPeriodic_periodize _) hd₁.continuous
      (kerNorm_coeff_ne_top 0 (isPeriodic_periodize _) hd₁)) (y ∘ Sum.inl),
    congrFun (eq_fourierSeries (isPeriodic_periodize _) hd₂.continuous
      (kerNorm_coeff_ne_top 0 (isPeriodic_periodize _) hd₂)) (y ∘ Sum.inr)]
  simp only [fourierSeries]
  rw [tsum_mul_tsum_of_summable_norm (hn₁.congr fun m => by simp)
    (hn₂.congr fun m => by simp), ← e.tsum_eq]
  refine tsum_congr fun μ => ?_
  have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) := (Sum.elim_comp_inl_inr y).symm
  conv_rhs => rw [hy, character_sumElim]
  simp only [e, c, smul_eq_mul, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
  ring

variable {A : Type*} [Fintype A] [DecidableEq A] [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]

/-- The insertion of a component. -/
def single (a : A) : smoothMaps X₁ ℝ →ₗ[ℝ] smoothMaps X₁ (A → ℝ) :=
  postcomp (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a)

omit [FiniteDimensional ℝ X₁] in
/-- A map is the sum of its components. -/
theorem sum_single (f : smoothMaps X₁ (A → ℝ)) :
    ∑ a, single a (postcomp (ContinuousLinearMap.proj a) f) = f :=
  Subtype.ext <| funext fun x => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact Finset.univ_sum_single (f.1 x)

/-- **Products determine a form of finite order.** -/
theorem eq_zero_of_tmul (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂) {N : ℕ} {K : ℝ}
    (G : smoothMaps (X₁ × X₂) (A → ℝ) →ₗ[ℝ] ℝ)
    (hbd : ∀ f c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L₁ ×ˢ L₂, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c) →
      |G f| ≤ K * c)
    (h0 : ∀ u g, G (tmul u g) = 0) : G = 0 := by
  obtain ⟨T₁, b₁, χ₁, h₁⟩ := exists_window hL₁ isOpen_univ (subset_univ L₁)
  obtain ⟨T₂, b₂, χ₂, h₂⟩ := exists_window hL₂ isOpen_univ (subset_univ L₂)
  refine LinearMap.ext fun f => ?_
  rw [← sum_single f, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  let Φ : smoothMaps (X₁ × X₂) ℝ →ₗ[ℝ] ℂ :=
    Complex.ofRealCLM.toLinearMap.comp (G.comp (single a))
  have hΦ : ∀ (g₁ : smoothMaps X₁ ℝ) (g₂ : smoothMaps X₂ ℝ), Φ (tmul g₁ g₂) = 0 := by
    intro g₁ g₂
    have he : single a (tmul g₁ g₂) = tmul (single a g₁) g₂ :=
      Subtype.ext <| funext fun p => map_smul (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a)
        (g₂.1 p.2) (g₁.1 p.1)
    show ((G (single a (tmul g₁ g₂)) : ℝ) : ℂ) = 0
    rw [he, h0, Complex.ofReal_zero]
  have hwave : ∀ μ, complexify Φ (wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ) = 0 := fun μ => by
    set u := wave T₁ b₁ (μ ∘ Sum.inl)
    set v := wave T₂ b₂ (μ ∘ Sum.inr)
    have hre : postcomp Complex.reCLM (wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ) =
        tmul (postcomp Complex.reCLM u) (postcomp Complex.reCLM v) -
          tmul (postcomp Complex.imCLM u) (postcomp Complex.imCLM v) :=
      Subtype.ext <| funext fun p => by
        show ((wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ).1 p).re =
          (v.1 p.2).re * (u.1 p.1).re - (v.1 p.2).im * (u.1 p.1).im
        rw [wave_prodChart, Complex.mul_re]; ring
    have him : postcomp Complex.imCLM (wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ) =
        tmul (postcomp Complex.reCLM u) (postcomp Complex.imCLM v) +
          tmul (postcomp Complex.imCLM u) (postcomp Complex.reCLM v) :=
      Subtype.ext <| funext fun p => by
        show ((wave (prodChart T₁ T₂) (Sum.elim b₁ b₂) μ).1 p).im =
          (v.1 p.2).im * (u.1 p.1).re + (v.1 p.2).re * (u.1 p.1).im
        rw [wave_prodChart, Complex.mul_im]; ring
    rw [complexify_apply, hre, him, map_sub, map_add, hΦ, hΦ, hΦ, hΦ]
    simp
  have hbΦ : ∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L₁ ×ˢ L₂, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
      ‖Φ g‖ ≤ K * c := fun g c hc hb => by
    show ‖((G (single a g) : ℝ) : ℂ)‖ ≤ K * c
    rw [Complex.norm_real]
    refine hbd _ c hc fun i hi x hx => ?_
    show ‖iteratedFDeriv ℝ i (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a ∘ g.1) x‖ ≤ c
    exact ((ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).norm_iteratedFDeriv_comp_left
      (show ContDiff ℝ ∞ g.1 from g.2).contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun t => by simp [Pi.norm_single])).trans (hb i hi x hx))
  have hsum := (isWindow_prod h₁ h₂).hasSum_waveCoeff hbΦ
    (postcomp Complex.ofRealCLM (postcomp (ContinuousLinearMap.proj a) f))
  simp only [hwave, mul_zero, complexify_ofReal] at hsum
  exact Complex.ofReal_eq_zero.1 (hsum.unique hasSum_zero)

/-- A component of an array, as a complex function. -/
def component {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : A) :
    smoothMaps X (A → ℝ) →ₗ[ℝ] smoothMaps X ℂ :=
  postcomp (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) a))

omit [DecidableEq A] [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] in
/-- **Numbers of polynomial growth, one for each wave and component, make a form of finite
order on the window.** -/
theorem exists_series_form {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    [Fintype ι] {T : X ≃L[ℝ] (ι → ℝ)} {b : ι → ℝ} {χ : X → ℝ} {L U : Set X}
    (hw : IsWindow T b χ L U) (z : A → (ι → ℤ) → ℂ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {p : ℕ}
    (hz : ∀ a μ, ‖z a μ‖ ≤ K₀ * weight μ ^ p) :
    ∃ (H : smoothMaps X (A → ℝ) →ₗ[ℝ] ℝ) (M : ℕ) (K : ℝ), 0 ≤ K ∧
      (∀ f c, 0 ≤ c → (∀ i ≤ M, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c) →
        |H f| ≤ K * c) ∧
      ∀ f, (∀ a, Summable fun μ => waveCoeff T b χ (component a f).1 μ * z a μ) ∧
        H f = ∑ a, (∑' μ, waveCoeff T b χ (component a f).1 μ * z a μ).re := by
  set r₀ := 2 * Fintype.card ι
  obtain ⟨Cd, hCd, hdec⟩ := hw.exists_weight_pow_mul_norm_waveCoeff_le (p + r₀)
  have hterm : ∀ (a : A) (f : smoothMaps X (A → ℝ)) (c : ℝ), 0 ≤ c →
      (∀ i ≤ p + r₀, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c) → ∀ μ,
        ‖waveCoeff T b χ (component a f).1 μ * z a μ‖ ≤ K₀ * Cd * c * (weight μ ^ r₀)⁻¹ := by
    intro a f c hc0 hb μ
    have h := hdec (component a f).1 (component a f).2 c hc0 (fun i hi x hx => by
      have he : (component a f).1 =
          (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)) ∘ f.1 := rfl
      rw [he]
      set B : (A → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) a)
      have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simpa [B] using norm_le_pi_norm v a
      have h1 := B.norm_iteratedFDeriv_comp_left (f := f.1) (x := x) (n := i) (N := ∞)
        (show ContDiff ℝ ∞ f.1 from f.2).contDiffAt (WithTop.coe_le_coe.2 le_top)
      exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hB).trans (hb i hi x hx))) μ
    have hwp := weight_pos μ
    rw [norm_mul, le_mul_inv_iff₀ (pow_pos hwp _)]
    calc ‖waveCoeff T b χ (component a f).1 μ‖ * ‖z a μ‖ * weight μ ^ r₀
        ≤ ‖waveCoeff T b χ (component a f).1 μ‖ * (K₀ * weight μ ^ p) * weight μ ^ r₀ := by
          gcongr; exact hz a μ
      _ = K₀ * (weight μ ^ (p + r₀) * ‖waveCoeff T b χ (component a f).1 μ‖) := by
          rw [pow_add]; ring
      _ ≤ K₀ * (Cd * c) := mul_le_mul_of_nonneg_left h hK₀
      _ = K₀ * Cd * c := by ring
  have hsum : ∀ a (f : smoothMaps X (A → ℝ)),
      Summable fun μ => waveCoeff T b χ (component a f).1 μ * z a μ := fun a f => by
    have hcont : ∀ i : ℕ, ∃ c, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c := fun i =>
      hw.hasCompactSupport.isCompact.exists_bound_of_continuousOn
        ((show ContDiff ℝ ∞ f.1 from f.2).continuous_iteratedFDeriv
          (WithTop.coe_le_coe.2 le_top)).continuousOn
    choose cf hcf using hcont
    exact Summable.of_norm_bounded ((summable_inv_weight_pow le_rfl).mul_left _)
      (hterm a f (∑ i ∈ Finset.range (p + r₀ + 1), |cf i|)
        (Finset.sum_nonneg fun i _ => abs_nonneg _) fun i hi x hx => (hcf i x hx).trans
          ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (cf j))
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))))
  let H : smoothMaps X (A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ a, (∑' μ, waveCoeff T b χ (component a f).1 μ * z a μ).re
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Complex.add_re, ← (hsum a f).tsum_add (hsum a g)]
        refine congrArg Complex.re (tsum_congr fun μ => ?_)
        rw [map_add, ← add_mul]
        exact congrArg (· * z a μ) (hw.waveCoeff_add (component a f).2 (component a g).2 μ)
      map_smul' := fun s f => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Complex.re_ofReal_mul, ← tsum_mul_left]
        refine congrArg Complex.re (tsum_congr fun μ => ?_)
        rw [map_smul, show ((s • component a f : smoothMaps X ℂ)).1 =
          fun x => (s : ℂ) * (component a f).1 x from funext fun x => Complex.real_smul,
          waveCoeff_const_mul, mul_assoc] }
  refine ⟨H, p + r₀, Fintype.card A * (K₀ * Cd * ∑' μ : ι → ℤ, (weight μ ^ r₀)⁻¹),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hK₀ hCd)
      (tsum_nonneg fun μ => inv_nonneg.2 (pow_nonneg (weight_pos μ).le _))),
    fun f c hc0 hb => ?_, fun f => ⟨fun a => hsum a f, rfl⟩⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (K₀ * Cd * c * ∑' μ, (weight μ ^ r₀)⁻¹) fun a _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ]; ring))
  exact (Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded
    (((summable_inv_weight_pow le_rfl).hasSum).mul_left _) (hterm a f c hc0 hb))

/-- **Lifting in the first factor.**  If the forms of order `N` on `L₁` that kill `S` lift along
`P` with bounds to forms of order `M` on `L₁'` that kill `S'`, as far as maps in `S''` can tell,
then so do the forms of order `N` on `L₁ × L₂` with these conditions in the first variable. -/
theorem exists_tensor_lift {L₁' : Set X₁} (hL₁ : IsCompact L₁) (hL₁' : IsCompact L₁')
    (hU₁ : IsOpen U₁) (hLU₁ : L₁' ⊆ U₁) (hL₂ : IsCompact L₂) (hU₂ : IsOpen U₂) (hLU₂ : L₂ ⊆ U₂)
    {N M : ℕ} {C : ℝ} (hC : 0 ≤ C) (P : smoothMaps X₁ (A → ℝ) → smoothMaps X₁ (A → ℝ))
    (S S' S'' : Set (smoothMaps X₁ (A → ℝ)))
    (hlift : ∀ (F : smoothMaps X₁ (A → ℝ) →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K →
      (∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L₁, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |F g| ≤ K * c) →
      (∀ g ∈ S, F g = 0) →
      ∃ H : smoothMaps X₁ (A → ℝ) →ₗ[ℝ] ℝ,
        (∀ g c, 0 ≤ c → (∀ i ≤ M, ∀ x ∈ L₁', ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
          |H g| ≤ C * K * c) ∧
        (∀ g ∈ S', H g = 0) ∧ ∀ g ∈ S'', F g = H (P g))
    {K : ℝ} (hK : 0 ≤ K) (F : smoothMaps (X₁ × X₂) (A → ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ f c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L₁ ×ˢ L₂, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c) →
      |F f| ≤ K * c)
    (hFS : ∀ u ∈ S, ∀ g, F (tmul u g) = 0) :
    ∃ (H : smoothMaps (X₁ × X₂) (A → ℝ) →ₗ[ℝ] ℝ) (L : Set (X₁ × X₂)) (M' : ℕ) (K' : ℝ),
      IsCompact L ∧ L ⊆ U₁ ×ˢ U₂ ∧ 0 ≤ K' ∧
        (∀ f c, 0 ≤ c → (∀ i ≤ M', ∀ x ∈ L, ‖iteratedFDeriv ℝ i f.1 x‖ ≤ c) →
          |H f| ≤ K' * c) ∧
        (∀ u ∈ S', ∀ g, H (tmul u g) = 0) ∧
        ∀ u ∈ S'', ∀ g, F (tmul u g) = H (tmul (P u) g) := by
  classical
  obtain ⟨T₁, b₁, χ₁, h₁⟩ := exists_window hL₁' hU₁ hLU₁
  obtain ⟨T₂, b₂, χ₂, h₂⟩ := exists_window hL₂ hU₂ hLU₂
  have hw := isWindow_prod h₁ h₂
  set T := prodChart T₁ T₂
  set b := Sum.elim b₁ b₂
  set χ := fun p : X₁ × X₂ => χ₁ p.1 * χ₂ p.2
  set t₁ : ℝ := max 1 (2 * Real.pi * ‖(T₁ : X₁ →L[ℝ] (Fin (Module.finrank ℝ X₁) → ℝ))‖)
  set t₂ : ℝ := max 1 (2 * Real.pi * ‖(T₂ : X₂ →L[ℝ] (Fin (Module.finrank ℝ X₂) → ℝ))‖)
  -- the parts of the waves and their derivatives
  have hwave₁ : ∀ (B : ℂ →L[ℝ] ℝ), ‖B‖ ≤ 1 → ∀ m, ∀ i ≤ M, ∀ x,
      ‖iteratedFDeriv ℝ i (postcomp B (wave T₁ b₁ m)).1 x‖ ≤ (t₁ * weight m) ^ M :=
    fun B hB m i hi x => by
      refine (B.norm_iteratedFDeriv_comp_left (show ContDiff ℝ ∞ (wave T₁ b₁ m).1 from
        (wave T₁ b₁ m).2).contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hB).trans
            ((norm_iteratedFDeriv_wave_le m i x).trans ?_))
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by have := one_le_weight m; positivity) ?_ i).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_weight m)) hi)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos m).le
  have hwave₂ : ∀ (B : ℂ →L[ℝ] ℝ), ‖B‖ ≤ 1 → ∀ l, ∀ i ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ i (postcomp B (wave T₂ b₂ l)).1 x‖ ≤ (t₂ * weight l) ^ N :=
    fun B hB l i hi x => by
      refine (B.norm_iteratedFDeriv_comp_left (show ContDiff ℝ ∞ (wave T₂ b₂ l).1 from
        (wave T₂ b₂ l).2).contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hB).trans
            ((norm_iteratedFDeriv_wave_le l i x).trans ?_))
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by have := one_le_weight l; positivity) ?_ i).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_weight l)) hi)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_pos l).le
  -- liftings for the parts of the waves in the second variable
  have hex : ∀ (B : ℂ →L[ℝ] ℝ), ‖B‖ ≤ 1 → ∀ l, ∃ H : smoothMaps X₁ (A → ℝ) →ₗ[ℝ] ℝ,
      (∀ g c, 0 ≤ c → (∀ i ≤ M, ∀ x ∈ L₁', ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
        |H g| ≤ C * (K * (2 ^ N * (t₂ * weight l) ^ N)) * c) ∧
      (∀ g ∈ S', H g = 0) ∧
      ∀ g ∈ S'', F (tmul g (postcomp B (wave T₂ b₂ l))) = H (P g) := fun B hB l => by
    have h0 : 0 ≤ (t₂ * weight l) ^ N :=
      pow_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (weight_pos l).le) _
    refine hlift (F.comp (tmul.flip (postcomp B (wave T₂ b₂ l)))) _
      (mul_nonneg hK (mul_nonneg (by positivity) h0)) (fun g c hc hb => ?_) fun g hg => hFS g hg _
    refine (hF (tmul g _) (2 ^ N * ((t₂ * weight l) ^ N * c))
      (mul_nonneg (by positivity) (mul_nonneg h0 hc)) fun i hi p hp =>
        norm_iteratedFDeriv_tmul_le g _ h0 p (fun j hj => hb j hj _ hp.1)
          (fun j hj => hwave₂ B hB l j hj _) hi).trans_eq (by ring)
  have hre1 : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM_norm.le
  have him1 : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM_norm.le
  choose hR hRb hRS hRP using hex Complex.reCLM hre1
  choose hI hIb hIS hIP using hex Complex.imCLM him1
  let hc : (Fin (Module.finrank ℝ X₂) → ℤ) → smoothMaps X₁ (A → ℝ) →ₗ[ℝ] ℂ := fun l =>
    Complex.ofRealCLM.toLinearMap.comp (hR l) +
      Complex.I • Complex.ofRealCLM.toLinearMap.comp (hI l)
  -- their bounds
  have hcb : ∀ l g c, 0 ≤ c → (∀ i ≤ M, ∀ x ∈ L₁', ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
      ‖hc l g‖ ≤ 2 * (C * (K * (2 ^ N * (t₂ * weight l) ^ N))) * c := fun l g c hc0 hb => by
    show ‖(hR l g : ℂ) + Complex.I * (hI l g : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hRb l g c hc0 hb, hIb l g c hc0 hb]
  have hsb : ∀ l (a : A) g c, 0 ≤ c → (∀ i ≤ M, ∀ x ∈ L₁', ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) →
      ‖(hc l).comp (single a) g‖ ≤ 2 * (C * (K * (2 ^ N * (t₂ * weight l) ^ N))) * c :=
    fun l a g c hc0 hb => hcb l _ c hc0 fun i hi x hx => by
      show ‖iteratedFDeriv ℝ i (ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a ∘ g.1) x‖ ≤ c
      exact ((ContinuousLinearMap.single ℝ (fun _ : A => ℝ) a).norm_iteratedFDeriv_comp_left
        (show ContDiff ℝ ∞ g.1 from g.2).contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun s => by simp [Pi.norm_single])).trans (hb i hi x hx))
  -- the numbers by which the coefficients are multiplied
  let z : A → (Fin (Module.finrank ℝ X₁) ⊕ Fin (Module.finrank ℝ X₂) → ℤ) → ℂ := fun a μ =>
    complexify ((hc (μ ∘ Sum.inr)).comp (single a)) (wave T₁ b₁ (μ ∘ Sum.inl))
  set K₀ : ℝ := 4 * (C * (K * 2 ^ N)) * t₂ ^ N * t₁ ^ M
  have ht₂ : 0 ≤ t₂ := zero_le_one.trans (le_max_left _ _)
  have ht₁ : 0 ≤ t₁ := zero_le_one.trans (le_max_left _ _)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hz : ∀ a μ, ‖z a μ‖ ≤ K₀ * weight μ ^ (N + M) := fun a μ => by
    have hwm := weight_pos (μ ∘ Sum.inl)
    have hwl := weight_pos (μ ∘ Sum.inr)
    have h0 : 0 ≤ (t₁ * weight (μ ∘ Sum.inl)) ^ M := by positivity
    have hA : ‖z a μ‖ ≤
        4 * (C * (K * (2 ^ N * (t₂ * weight (μ ∘ Sum.inr)) ^ N))) *
          (t₁ * weight (μ ∘ Sum.inl)) ^ M := by
      simp only [z, complexify_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [hsb (μ ∘ Sum.inr) a _ _ h0 fun i hi x _ => hwave₁ _ hre1 (μ ∘ Sum.inl) i hi x,
        hsb (μ ∘ Sum.inr) a _ _ h0 fun i hi x _ => hwave₁ _ him1 (μ ∘ Sum.inl) i hi x]
    refine hA.trans ?_
    rw [mul_pow, mul_pow, pow_add]
    calc 4 * (C * (K * (2 ^ N * (t₂ ^ N * weight (μ ∘ Sum.inr) ^ N)))) *
          (t₁ ^ M * weight (μ ∘ Sum.inl) ^ M)
        = K₀ * (weight (μ ∘ Sum.inr) ^ N * weight (μ ∘ Sum.inl) ^ M) := by simp only [K₀]; ring
      _ ≤ K₀ * (weight μ ^ N * weight μ ^ M) := by
          have := weight_pos μ
          gcongr
          · exact (weight_le_weight μ).2
          · exact (weight_le_weight μ).1
  obtain ⟨H, M', K', hK', hHb, hHval⟩ := exists_series_form hw z hK₀ hz
  -- the value on a product
  have hprod : ∀ (u : smoothMaps X₁ (A → ℝ)) (g : smoothMaps X₂ ℝ),
      H (tmul u g) = (∑' l, waveCoeff T₂ b₂ χ₂ (postcomp Complex.ofRealCLM g).1 l * hc l u).re := by
    intro u g
    let e := Equiv.sumArrowEquivProdArrow (Fin (Module.finrank ℝ X₁)) (Fin (Module.finrank ℝ X₂)) ℤ
    let ua : A → smoothMaps X₁ ℝ := fun a => postcomp (ContinuousLinearMap.proj a) u
    set q := waveCoeff T₂ b₂ χ₂ (postcomp Complex.ofRealCLM g).1
    have hcoef : ∀ a μ, waveCoeff T b χ (component a (tmul u g)).1 μ =
        waveCoeff T₁ b₁ χ₁ (postcomp Complex.ofRealCLM (ua a)).1 (μ ∘ Sum.inl) *
          q (μ ∘ Sum.inr) := fun a μ => by
      rw [← waveCoeff_prod h₁ h₂ (postcomp Complex.ofRealCLM (ua a)).2
        (postcomp Complex.ofRealCLM g).2]
      refine congrArg (fun φ => waveCoeff T b χ φ μ) (funext fun p => ?_)
      show ((g.1 p.2 * u.1 p.1 a : ℝ) : ℂ) = (u.1 p.1 a : ℂ) * (g.1 p.2 : ℂ)
      push_cast; ring
    have hinner : ∀ a l,
      HasSum (fun m => waveCoeff T₁ b₁ χ₁ (postcomp Complex.ofRealCLM (ua a)).1 m *
        q l * complexify ((hc l).comp (single a)) (wave T₁ b₁ m))
          (q l * hc l (single a (ua a))) := fun a l => by
      have h := (h₁.hasSum_waveCoeff (hsb l a) (postcomp Complex.ofRealCLM (ua a))).mul_left (q l)
      rw [complexify_ofReal] at h
      exact h.congr_fun fun m => by ring
    have hpair : ∀ a, HasSum (fun l => q l * hc l (single a (ua a)))
        (∑' μ, waveCoeff T b χ (component a (tmul u g)).1 μ * z a μ) := fun a => by
      have hs := ((hHval (tmul u g)).1 a).hasSum
      have hs' := (((Equiv.prodComm _ _).trans e.symm).hasSum_iff).2 hs
      refine hs'.prod_fiberwise fun l => (hinner a l).congr_fun fun m => ?_
      show waveCoeff T b χ (component a (tmul u g)).1 (e.symm (m, l)) * z a (e.symm (m, l)) = _
      rw [hcoef]
      rfl
    rw [(hHval (tmul u g)).2, ← Complex.re_sum]
    refine congrArg Complex.re ((hasSum_sum fun a _ => hpair a).congr_fun fun l => ?_).tsum_eq.symm
    rw [← Finset.mul_sum, ← map_sum, sum_single]
  refine ⟨H, tsupport χ, M', K', hw.hasCompactSupport.isCompact, hw.tsupport_subset, hK', hHb,
    fun u hu g => ?_, fun u hu g => ?_⟩
  · rw [hprod, ← Complex.zero_re]
    refine congrArg Complex.re ((tsum_congr fun l => ?_).trans tsum_zero)
    show _ * ((hR l u : ℂ) + Complex.I * (hI l u : ℂ)) = 0
    simp [hRS l u hu, hIS l u hu]
  · -- the first variable held fixed
    have hcont : ∀ i : ℕ, ∃ c, ∀ x ∈ L₁, ‖iteratedFDeriv ℝ i u.1 x‖ ≤ c := fun i =>
      hL₁.exists_bound_of_continuousOn ((show ContDiff ℝ ∞ u.1 from u.2).continuous_iteratedFDeriv
        (WithTop.coe_le_coe.2 le_top)).continuousOn
    choose cu hcu using hcont
    set c₁ := ∑ i ∈ Finset.range (N + 1), |cu i|
    let Φ : smoothMaps X₂ ℝ →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.comp (F.comp (tmul u))
    have hΦ : ∀ v c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L₂, ‖iteratedFDeriv ℝ i v.1 x‖ ≤ c) →
        ‖Φ v‖ ≤ K * 2 ^ N * c₁ * c := fun v c hc0 hb => by
      show ‖((F (tmul u v) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      refine (hF _ (2 ^ N * (c * c₁)) (mul_nonneg (by positivity) (mul_nonneg hc0
        (Finset.sum_nonneg fun i _ => abs_nonneg _))) fun i hi p hp =>
          norm_iteratedFDeriv_tmul_le u v hc0 p (fun j hj => (hcu j _ hp.1).trans
            ((le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (cu k))
              (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))))
            (fun j hj => hb j hj _ hp.2) hi).trans_eq (by ring)
    have h := h₂.hasSum_waveCoeff hΦ (postcomp Complex.ofRealCLM g)
    rw [complexify_ofReal] at h
    have he : ∀ l, complexify Φ (wave T₂ b₂ l) = hc l (P u) := fun l => by
      rw [complexify_apply]
      show (F (tmul u _) : ℂ) + Complex.I * (F (tmul u _) : ℂ) =
        (hR l (P u) : ℂ) + Complex.I * (hI l (P u) : ℂ)
      rw [hRP l u hu, hIP l u hu]
    rw [hprod, ← Complex.ofReal_re (F (tmul u g))]
    refine congrArg Complex.re (h.tsum_eq.symm.trans (tsum_congr fun l => ?_))
    rw [he]

end JetTensor
