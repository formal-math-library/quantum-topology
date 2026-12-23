/-
Unique continuation for systems of Dirac type coupled with transport equations along rays.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation

/-!
# Systems of Dirac type coupled with transport equations

A vector field transversal to the levels of a function satisfies a Carleman estimate with the same
weights as a system of Dirac type.  So a pair, the first part of which solves a system of Dirac
type and the second a transport equation along the rays from a point `q`, both up to terms of
order zero in the pair, vanishes on a ball about `q` once it vanishes near `q`.

## Main results

* `DiracUniqueContinuation.exists_carleman_transport`: the estimate for a vector field.
* `DiracUniqueContinuation.eventually_zero_of_convex_transport`: the zero set spreads across a
  strictly convex hypersurface transversal to the field.
* `DiracUniqueContinuation.eqOn_ball_zero_of_radial`: zeros spread over balls about the centre
  of the rays.
-/

open MeasureTheory Set Filter Metric Module
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracUniqueContinuation

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ₀ : Measure E) [μ₀.IsAddHaarMeasure]
  {Ω : Set E} {e : ι → E}

/-- **The Carleman estimate for a vector field** on which `t` has derivative one. -/
theorem exists_carleman_transport (hΩ : IsOpen Ω) {X : ι → E → ℝ}
    (hX : ∀ i, ContDiffOn ℝ 1 (X i) Ω) {t : E → ℝ} (ht : ContDiffOn ℝ 2 t Ω)
    (hXt : ∀ x ∈ Ω, ∑ i, dirDeriv e t i x * X i x = 1) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    ∃ η > 0, ∀ τ : ℝ, 0 ≤ τ → ∀ (δ : ℝ) (u : E → W), ContDiffOn ℝ 2 u Ω →
      (∀ x ∉ K, u x = 0) → (∀ x, u x ≠ 0 → |t x - δ| ≤ η) →
      τ * ∫ x, Real.exp (τ * (t x - δ) ^ 2) * ‖u x‖ ^ 2 ∂μ₀ ≤
        2 * ∫ x, Real.exp (τ * (t x - δ) ^ 2) * ‖∑ i, X i x • dirDeriv e u i x‖ ^ 2 ∂μ₀ := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun x => ∑ i, dirDeriv e (X i) i x)
    ((continuousOn_finsetSum _ fun i _ => continuousOn_dirDeriv e hΩ (hX i) i).mono hKΩ)
  refine ⟨1 / (2 * (|D| + 1)), by positivity, fun τ hτ δ u hu hu0 hsupp => ?_⟩
  set q : E → ℝ := fun y => t y - δ with hqdef
  set w : E → ℝ := fun y => Real.exp (τ / 2 * q y ^ 2) with hwdef
  have hq2 : ContDiffOn ℝ 2 q Ω := ht.sub contDiffOn_const
  have hw : ContDiffOn ℝ 2 w Ω := (contDiffOn_const.mul (hq2.pow 2)).exp
  have hww : ∀ y, Real.exp (τ * q y ^ 2) = w y ^ 2 := fun y => by
    rw [hwdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  set v : E → W := fun y => w y • u y with hvdef
  have hv : ContDiffOn ℝ 2 v Ω := hw.smul hu
  set flux : ι → E → ℝ := fun j y => τ • (q y • (X j y • ⟪v y, v y⟫)) with hflux
  have hfluxs : ∀ j, ContDiffOn ℝ 1 (flux j) Ω := fun j =>
    ((hq2.of_le one_le_two).smul ((hX j).smul ((hv.of_le one_le_two).inner ℝ
      (hv.of_le one_le_two)))).const_smul τ
  have hI := fun j => integral_dirDeriv_eq_zero e μ₀ hΩ hK hKΩ (hfluxs j)
    (fun x hx => by simp [hflux, hvdef, hu0 x hx]) j
  set Xu : E → W := fun y => ∑ i, X i y • dirDeriv e u i y with hXu
  have hpt : ∀ x, τ / 2 * (w x ^ 2 * ‖u x‖ ^ 2) ≤
      w x ^ 2 * ‖Xu x‖ ^ 2 + ∑ j, dirDeriv e (flux j) j x := fun x => by
    by_cases hx : x ∈ K
    swap
    · have hz : ∀ j, dirDeriv e (flux j) j x = 0 := fun j =>
        dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
          (fun y hy => by simp [hflux, hvdef, hu0 y hy]) hx j
      simp only [hu0 x hx, norm_zero, hz, Finset.sum_const_zero, add_zero]
      nlinarith [sq_nonneg (w x * ‖Xu x‖)]
    have hxΩ := hKΩ hx
    have hdu := differentiableAt_of_contDiffOn hΩ (hu.of_le one_le_two) hxΩ
    have hdw := differentiableAt_of_contDiffOn hΩ (hw.of_le one_le_two) hxΩ
    have hdt := differentiableAt_of_contDiffOn hΩ (ht.of_le one_le_two) hxΩ
    have hdq := differentiableAt_of_contDiffOn hΩ (hq2.of_le one_le_two) hxΩ
    have hdv := differentiableAt_of_contDiffOn hΩ (hv.of_le one_le_two) hxΩ
    have hdX := fun i => differentiableAt_of_contDiffOn hΩ (hX i) hxΩ
    have hqd : ∀ i, dirDeriv e q i x = dirDeriv e t i x := fun i => by
      rw [dirDeriv_eq e (hdt.hasFDerivAt.sub_const δ)]; rfl
    have hwd : ∀ i, dirDeriv e w i x = τ * q x * w x * dirDeriv e t i x := fun i => by
      have h := (((hdt.hasFDerivAt.sub_const δ).pow 2).const_mul (τ / 2)).exp
      rw [dirDeriv_eq e h, dirDeriv]
      simp [hwdef, hqdef]
      ring
    have hXv : ∑ i, X i x • dirDeriv e v i x = w x • Xu x + (τ * q x) • v x := by
      have hvd : ∀ i, X i x • dirDeriv e v i x = w x • (X i x • dirDeriv e u i x) +
          (dirDeriv e t i x * X i x * (τ * q x)) • v x := fun i => by
        rw [show dirDeriv e v i x = _ from dirDeriv_smul e hdw hdu i, hwd, hvdef]
        module
      rw [Finset.sum_congr rfl fun i _ => hvd i, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.sum_smul, ← Finset.sum_mul, hXt x hxΩ, one_mul]
    have hdiv : ∑ j, dirDeriv e (flux j) j x =
        τ * ((1 + q x * ∑ j, dirDeriv e (X j) j x) * ‖v x‖ ^ 2 +
          2 * q x * ⟪∑ i, X i x • dirDeriv e v i x, v x⟫) := by
      have hterm : ∀ j, dirDeriv e (flux j) j x =
          τ * ((dirDeriv e t j x * X j x + q x * dirDeriv e (X j) j x) * ‖v x‖ ^ 2 +
            2 * q x * (X j x * ⟪dirDeriv e v j x, v x⟫)) := fun j => by
        have hvv := hdv.inner ℝ hdv
        have h1 := (hdX j).fun_smul hvv
        rw [show dirDeriv e (flux j) j x = _ from dirDeriv_smul e (differentiableAt_const τ)
            (hdq.fun_smul h1) j, dirDeriv_smul e hdq h1, dirDeriv_smul e (hdX j) hvv,
          dirDeriv_inner e hdv hdv, real_inner_comm (dirDeriv e v j x) (v x), hqd,
          dirDeriv_eq_zero_of_eqOn_const e hΩ (f := fun _ : E => τ) (fun _ _ => rfl) hxΩ,
          real_inner_self_eq_norm_sq]
        simp only [smul_eq_mul]
        ring
      rw [← hXt x hxΩ, Finset.mul_sum, ← Finset.sum_add_distrib, sum_inner]
      simp only [real_inner_smul_left, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm j
    have hle : 1 / 2 * ‖v x‖ ^ 2 ≤ (1 + q x * ∑ j, dirDeriv e (X j) j x) * ‖v x‖ ^ 2 := by
      rcases eq_or_ne (u x) 0 with h0 | h0
      · simp [hvdef, h0]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp := mul_le_mul (hsupp x h0) ((hD x hx).trans (le_abs_self D)) (norm_nonneg _)
        (by positivity)
      rw [Real.norm_eq_abs, ← abs_mul] at hp
      have : 1 / (2 * (|D| + 1)) * |D| ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [abs_nonneg D]
      linarith [neg_abs_le (q x * ∑ j, dirDeriv e (X j) j x)]
    have hvn : ‖v x‖ ^ 2 = w x ^ 2 * ‖u x‖ ^ 2 := by
      rw [hvdef, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have ha : ‖w x • Xu x‖ ^ 2 = w x ^ 2 * ‖Xu x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hsq := norm_add_sq_real (w x • Xu x) ((τ * q x) • v x)
    rw [real_inner_smul_right, norm_smul (τ * q x), mul_pow, Real.norm_eq_abs, sq_abs] at hsq
    rw [hdiv, hXv, inner_add_left, real_inner_smul_left (v x), real_inner_self_eq_norm_sq, ← hvn,
      ← ha]
    nlinarith [sq_nonneg ‖w x • Xu x + (τ * q x) • v x‖, mul_le_mul_of_nonneg_left hle hτ,
      mul_nonneg (sq_nonneg (τ * q x)) (sq_nonneg ‖v x‖)]
  have hwc : ContinuousOn (fun x => w x ^ 2) Ω := hw.continuousOn.pow 2
  have hiu : Integrable (fun x => τ / 2 * (w x ^ 2 * ‖u x‖ ^ 2)) μ₀ :=
    integrable_of_eq_zero_off μ₀ hΩ hK hKΩ
      (continuousOn_const.mul (hwc.mul (hu.continuousOn.norm.pow 2)))
      fun x hx => by simp [hu0 x hx]
  have hiL : Integrable (fun x => w x ^ 2 * ‖Xu x‖ ^ 2) μ₀ := by
    refine integrable_of_eq_zero_off μ₀ hΩ hK hKΩ (hwc.mul ((continuousOn_finsetSum _ fun i _ =>
      (hX i).continuousOn.smul (continuousOn_dirDeriv e hΩ (hu.of_le one_le_two) i)).norm.pow 2))
      fun x hx => ?_
    have hd : ∀ i, dirDeriv e u i x = 0 := fun i =>
      dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0) (fun y hy => hu0 y hy) hx i
    simp [hXu, hd]
  have hid : Integrable (fun x => ∑ j, dirDeriv e (flux j) j x) μ₀ :=
    integrable_finsetSum _ fun j _ => (hI j).1
  have hint := integral_mono hiu (hiL.add hid) hpt
  rw [integral_add' hiL hid, integral_finsetSum _ fun j _ => (hI j).1] at hint
  simp only [(hI _).2, Finset.sum_const_zero, add_zero, integral_const_mul] at hint
  simp only [show ∀ y, t y - δ = q y from fun _ => rfl, hww]
  change τ * _ ≤ 2 * ∫ x, w x ^ 2 * ‖Xu x‖ ^ 2 ∂μ₀
  linarith

end Estimate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V]

omit [Fintype ι] in
/-- The derivatives of the parts of a pair along a vector are those of the pair. -/
theorem dirDeriv_fst_snd {E U U' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup U'] [NormedSpace ℝ U']
    (e : ι → E) {p : E → U × U'} {x : E} (hp : DifferentiableAt ℝ p x) (i : ι) :
    (dirDeriv e p i x).1 = dirDeriv e (fun y => (p y).1) i x ∧
      (dirDeriv e p i x).2 = dirDeriv e (fun y => (p y).2) i x :=
  ⟨((congrArg (fun A => A (e i)) (hasFDerivAt_fst.comp x hp.hasFDerivAt).fderiv).trans rfl).symm,
    ((congrArg (fun A => A (e i)) (hasFDerivAt_snd.comp x hp.hasFDerivAt).fderiv).trans rfl).symm⟩

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {γ : ι → E → V →L[ℝ] V} {Ω : Set E} {e : ι → E}

/-- If near `z` a pair solving a system of Dirac type and a transport equation, up to terms of
order zero, is supported where `t ≥ a ‖y - z‖²`, for a function `t` vanishing at `z` with nonzero
derivative there along the field of the transport, then it vanishes near `z`. -/
theorem eventually_zero_of_convex_transport (h : IsDiracType γ Ω) (hΩ : IsOpen Ω) {u : E → V}
    (hu : ContDiffOn ℝ 2 u Ω) {w : E → W} (hw : ContDiffOn ℝ 2 w Ω) {X : ι → E → ℝ}
    (hX : ∀ i, ContDiffOn ℝ 1 (X i) Ω) {f : E → ℝ} (hf : ContinuousOn f Ω)
    (hle : ∀ x ∈ Ω, ‖∑ i, γ i x (dirDeriv e u i x)‖ ≤ f x * (‖u x‖ + ‖w x‖))
    (hle' : ∀ x ∈ Ω, ‖∑ i, X i x • dirDeriv e w i x‖ ≤ f x * (‖u x‖ + ‖w x‖))
    {t : E → ℝ} (ht : ContDiffOn ℝ 2 t Ω) {z : E} (hz : z ∈ Ω) (htz : t z = 0)
    (hdt : ∑ i, dirDeriv e t i z * X i z ≠ 0) {a : ℝ} (ha : 0 < a)
    (hconv : ∀ᶠ y in 𝓝 z, (u y ≠ 0 ∨ w y ≠ 0) → a * ‖y - z‖ ^ 2 ≤ t y) :
    ∀ᶠ y in 𝓝 z, u y = 0 ∧ w y = 0 := by
  classical
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  set v₀ : V := ‖v₁‖⁻¹ • v₁
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hv₁]
  -- shrink to a set where the field is transversal
  set s : E → ℝ := fun x => ∑ i, dirDeriv e t i x * X i x
  have hsd : ContDiffOn ℝ 1 s Ω := ContDiffOn.sum fun i _ =>
    (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast ht) i).mul (hX i)
  set Ω' := Ω ∩ s ⁻¹' {r | r ≠ 0}
  have hΩ' : IsOpen Ω' := hsd.continuousOn.isOpen_inter_preimage hΩ isOpen_ne
  have hsub : Ω' ⊆ Ω := inter_subset_left
  have h' := h.mono hsub
  have ht' := ht.mono hsub
  have hdt' : ∀ x ∈ Ω', differential e t x ≠ 0 := fun x hx h0 => hx.2 <|
    Finset.sum_eq_zero fun i _ => by rw [show dirDeriv e t i x = 0 from congrFun h0 i, zero_mul]
  set N := normalizer γ v₀ e t
  have hN : ContinuousOn N Ω' := (h'.contDiffOn_normalizer hv₀ hΩ' ht' hdt').continuousOn
  set X' : ι → E → ℝ := fun i x => (s x)⁻¹ * X i x
  have hX' : ∀ i, ContDiffOn ℝ 1 (X' i) Ω' := fun i =>
    ((hsd.mono hsub).inv fun x hx => hx.2).mul ((hX i).mono hsub)
  have hX't : ∀ x ∈ Ω', ∑ i, dirDeriv e t i x * X' i x = 1 := fun x hx => by
    simp only [X', mul_left_comm _ (s x)⁻¹, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hx.2
  set L : ι → E → V × W →L[ℝ] V × W := fun i x =>
    (ContinuousLinearMap.inl ℝ V W).comp
        (((N x).comp (γ i x)).comp (ContinuousLinearMap.fst ℝ V W)) +
      X' i x • (ContinuousLinearMap.inr ℝ V W).comp (ContinuousLinearMap.snd ℝ V W)
  have hL : ∀ i, ContinuousOn (L i) Ω' := fun i =>
    (continuousOn_const.clm_comp ((hN.clm_comp (h'.contDiffOn i).continuousOn).clm_comp
      continuousOn_const)).add ((hX' i).continuousOn.smul continuousOn_const)
  have hLval : ∀ (p : E → V × W) (x : E), DifferentiableAt ℝ p x →
      ∑ i, L i x (dirDeriv e p i x) = (N x (∑ i, γ i x (dirDeriv e (fun y => (p y).1) i x)),
        (s x)⁻¹ • ∑ i, X i x • dirDeriv e (fun y => (p y).2) i x) := fun p x hp => by
    refine Prod.ext ?_ ?_
    · simp [L, map_sum, (dirDeriv_fst_snd e hp _).1, Prod.fst_sum]
    · simp [L, X', (dirDeriv_fst_snd e hp _).2, Prod.snd_sum, Finset.smul_sum, smul_smul]
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ₀ : Measure E := Measure.addHaarMeasure (Classical.arbitrary _)
  have hp : ContDiffOn ℝ 2 (fun y => (u y, w y)) Ω' := (hu.prodMk hw).mono hsub
  refine (eventually_zero_of_carleman (e := e) μ₀ hΩ' (L := L) hL hp
    (f := fun x => 2 * ((‖N x‖ + |(s x)⁻¹|) * |f x|))
    (continuousOn_const.mul ((hN.norm.add
      (((hsd.mono hsub).continuousOn.inv₀ fun x hx => hx.2).abs)).mul
      (hf.mono hsub).abs)) (fun x hx => ?_) ht' ⟨hz, hdt⟩ htz ha
    (hconv.mono fun y hy hne => hy (not_and_or.1 fun h0 => hne (Prod.ext h0.1 h0.2)))
    fun K hK hKΩ' => ?_).mono fun y hy => ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  · rw [hLval _ x (differentiableAt_of_contDiffOn hΩ' (hp.of_le one_le_two) hx), Prod.norm_def]
    have hf' : f x * (‖u x‖ + ‖w x‖) ≤ 2 * (|f x| * ‖(u x, w x)‖) := by
      have h1 : ‖u x‖ + ‖w x‖ ≤ 2 * ‖(u x, w x)‖ := by
        linarith [norm_fst_le (u x, w x), norm_snd_le (u x, w x)]
      calc f x * (‖u x‖ + ‖w x‖) ≤ |f x| * (‖u x‖ + ‖w x‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
    refine max_le (((N x).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((hle x hx.1).trans hf') (norm_nonneg _)).trans ?_)) ?_
    · nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (s x)⁻¹) (abs_nonneg (f x)))
        (norm_nonneg (u x, w x))]
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left ((hle' x hx.1).trans hf') (abs_nonneg _)).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (N x)) (abs_nonneg (f x)))
        (norm_nonneg (u x, w x))]
  · obtain ⟨c, hc, hell⟩ := h'.exists_elliptic (v₀ := v₀) (e := e) hv₀ hΩ' ht' hdt' hK hKΩ'
    obtain ⟨η₁, hη₁, τ₀, hcarl⟩ := (h'.splitting hv₀ hΩ' ht' hdt').exists_carleman μ₀ hΩ' hK hKΩ'
      hc hell
    obtain ⟨η₂, hη₂, hcarl'⟩ := exists_carleman_transport (W := W) μ₀ hΩ' hX' ht' hX't hK hKΩ'
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, 10, max τ₀ 0, fun τ hτ δ p hp' hp0 hsupp => ?_⟩
    have hp1 : ContDiffOn ℝ 2 (fun y => (p y).1) Ω' := contDiff_fst.comp_contDiffOn hp'
    have hp2 : ContDiffOn ℝ 2 (fun y => (p y).2) Ω' := contDiff_snd.comp_contDiffOn hp'
    have hd : ∀ x ∈ Ω', DifferentiableAt ℝ p x := fun x hx =>
      differentiableAt_of_contDiffOn hΩ' (hp'.of_le one_le_two) hx
    have hLc : ContinuousOn (fun x => ∑ i, L i x (dirDeriv e p i x)) Ω' :=
      continuousOn_finsetSum _ fun i _ =>
        (hL i).clm_apply (continuousOn_dirDeriv e hΩ' (hp'.of_le one_le_two) i)
    set g : E → ℝ := fun x => Real.exp (τ * (t x - δ) ^ 2)
    have hgc : ContinuousOn g Ω' :=
      (continuousOn_const.mul ((ht'.continuousOn.sub continuousOn_const).pow 2)).rexp
    have hint : ∀ φ : E → ℝ, ContinuousOn φ Ω' → (∀ x ∉ K, φ x = 0) →
        Integrable (fun x => g x * φ x ^ 2) μ₀ := fun φ hφ h0 =>
      integrable_of_eq_zero_off μ₀ hΩ' hK hKΩ' (hgc.mul (hφ.pow 2))
        fun x hx => by simp [h0 x hx]
    have hL0 : ∀ x ∉ K, ∑ i, L i x (dirDeriv e p i x) = 0 := fun x hx => by
      simp [fun i => dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
        (fun y hy => hp0 y hy) hx i]
    have hiL := hint _ hLc.norm fun x hx => by simp [hL0 x hx]
    have h1 := hcarl τ ((le_max_left _ _).trans hτ) δ (fun y => (p y).1) hp1
      (fun x hx => by simp [hp0 x hx])
      fun x hx => (hsupp x fun h0 => hx (by simp [h0])).trans (min_le_left _ _)
    have h2 := hcarl' τ ((le_max_right _ _).trans hτ) δ (fun y => (p y).2) hp2
      (fun x hx => by simp [hp0 x hx])
      fun x hx => (hsupp x fun h0 => hx (by simp [h0])).trans (min_le_right _ _)
    have hτ0 : 0 ≤ τ := (le_max_right _ _).trans hτ
    have hA : ∫ x, g x * ‖(h'.splitting hv₀ hΩ' ht' hdt').along (fun y => (p y).1) x +
        (h'.splitting hv₀ hΩ' ht' hdt').tang (fun y => (p y).1) x‖ ^ 2 ∂μ₀ ≤
        ∫ x, g x * ‖∑ i, L i x (dirDeriv e p i x)‖ ^ 2 ∂μ₀ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
        (sq_nonneg _)) hiL (ae_of_all _ fun x => ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
      rw [h'.along_add_tang hv₀ hΩ' ht' hdt']
      by_cases hx : x ∈ K
      · rw [hLval p x (hd x (hKΩ' hx))]
        exact norm_fst_le (N x _, _)
      · have : ∀ i, dirDeriv e (fun y => (p y).1) i x = 0 := fun i =>
          dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
            (fun y hy => by simp [hp0 y hy]) hx i
        simp [this, hL0 x hx]
    have hB : ∫ x, g x * ‖∑ i, X' i x • dirDeriv e (fun y => (p y).2) i x‖ ^ 2 ∂μ₀ ≤
        ∫ x, g x * ‖∑ i, L i x (dirDeriv e p i x)‖ ^ 2 ∂μ₀ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
        (sq_nonneg _)) hiL (ae_of_all _ fun x => ?_)
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
      by_cases hx : x ∈ K
      · rw [hLval p x (hd x (hKΩ' hx))]
        simp only [X', ← smul_smul, ← Finset.smul_sum]
        exact norm_snd_le (N x _, _)
      · have : ∀ i, dirDeriv e (fun y => (p y).2) i x = 0 := fun i =>
          dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
            (fun y hy => by simp [hp0 y hy]) hx i
        simp [this, hL0 x hx]
    have hsplit : ∫ x, g x * ‖p x‖ ^ 2 ∂μ₀ ≤
        (∫ x, g x * ‖(p x).1‖ ^ 2 ∂μ₀) + ∫ x, g x * ‖(p x).2‖ ^ 2 ∂μ₀ := by
      have i1 := hint _ hp1.continuousOn.norm fun x hx => by simp [hp0 x hx]
      have i2 := hint _ hp2.continuousOn.norm fun x hx => by simp [hp0 x hx]
      refine (integral_mono (hint _ hp'.continuousOn.norm fun x hx => by simp [hp0 x hx])
        (i1.add i2) fun x => ?_).trans_eq
        (integral_add' i1 i2)
      show g x * ‖p x‖ ^ 2 ≤ g x * ‖(p x).1‖ ^ 2 + g x * ‖(p x).2‖ ^ 2
      rw [← mul_add, Prod.norm_def]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rcases max_choice ‖(p x).1‖ ‖(p x).2‖ with hm | hm <;> rw [hm] <;>
        linarith [sq_nonneg ‖(p x).1‖, sq_nonneg ‖(p x).2‖]
    change τ * ∫ x, g x * ‖p x‖ ^ 2 ∂μ₀ ≤
      10 * ∫ x, g x * ‖∑ i, L i x (dirDeriv e p i x)‖ ^ 2 ∂μ₀
    change τ * ∫ x, g x * ‖(p x).1‖ ^ 2 ∂μ₀ ≤ 8 * ∫ x, g x *
      ‖(h'.splitting hv₀ hΩ' ht' hdt').along (fun y => (p y).1) x +
        (h'.splitting hv₀ hΩ' ht' hdt').tang (fun y => (p y).1) x‖ ^ 2 ∂μ₀ at h1
    change τ * ∫ x, g x * ‖(p x).2‖ ^ 2 ∂μ₀ ≤ 2 * ∫ x, g x *
      ‖∑ i, X' i x • dirDeriv e (fun y => (p y).2) i x‖ ^ 2 ∂μ₀ at h2
    linarith [mul_le_mul_of_nonneg_left hsplit hτ0]

end Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {γ : ι → E → V →L[ℝ] V} {Ω : Set E}

/-- **Zeros spread along rays.**  A pair which solves, up to terms of order zero, a system of
Dirac type and a transport equation along the rays from `q`, and vanishes near `q`, vanishes on
every ball about `q` in the domain. -/
theorem eqOn_ball_zero_of_radial (bas : OrthonormalBasis ι ℝ E) (h : IsDiracType γ Ω)
    (hΩ : IsOpen Ω) {u : E → V} (hu : ContDiffOn ℝ 2 u Ω) {w : E → W} (hw : ContDiffOn ℝ 2 w Ω)
    {f : E → ℝ} (hf : ContinuousOn f Ω) {q : E} {ρ : ℝ} (hρ : ball q ρ ⊆ Ω)
    (hle : ∀ x ∈ Ω, ‖∑ i, γ i x (dirDeriv bas u i x)‖ ≤ f x * (‖u x‖ + ‖w x‖))
    (hle' : ∀ x ∈ Ω, ‖fderiv ℝ w x (x - q)‖ ≤ f x * (‖u x‖ + ‖w x‖))
    (h0 : ∀ᶠ x in 𝓝 q, u x = 0 ∧ w x = 0) : ∀ x ∈ ball q ρ, u x = 0 ∧ w x = 0 := by
  set U : Set E := {y | ∀ᶠ x in 𝓝 y, u x = 0 ∧ w x = 0}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  suffices ball q ρ ⊆ U from fun y hy => (this hy : ∀ᶠ x in 𝓝 y, u x = 0 ∧ w x = 0).self_of_nhds
  intro p hp
  by_contra hpU
  -- a nearest point to `q` outside `U`
  obtain ⟨z, ⟨hzball, hzU⟩, hzmin⟩ :=
    ((isCompact_closedBall q (dist q p)).inter_right hU.isClosed_compl).exists_isMinOn
      ⟨p, by simp [dist_comm], hpU⟩
      (continuous_const.dist continuous_id).continuousOn (f := fun y => dist q y)
  have hzq : z ≠ q := fun hzq => hzU (hzq ▸ h0)
  have hout : ∀ y, (u y ≠ 0 ∨ w y ≠ 0) → dist q z ≤ dist q y := fun y hy =>
    le_of_not_gt fun hlt => by
      have hyU : y ∈ U := by_contra fun hyU => not_le.2 hlt (hzmin ⟨by
        rw [mem_closedBall, dist_comm]
        rw [mem_closedBall, dist_comm] at hzball
        linarith, hyU⟩)
      have := (hyU : ∀ᶠ x in 𝓝 y, u x = 0 ∧ w x = 0).self_of_nhds
      tauto
  have hzΩ : z ∈ Ω := hρ (mem_ball.2 (by
    rw [mem_closedBall] at hzball
    rw [mem_ball, dist_comm] at hp
    exact hzball.trans_lt hp))
  set X : ι → E → ℝ := fun i y => ⟪bas i, y - q⟫
  have hXs : ∀ y, ∑ i, X i y • bas i = y - q := fun y => bas.sum_repr' _
  refine hzU (eventually_zero_of_convex_transport (e := fun i => bas i) h hΩ hu hw (X := X)
    (fun i => (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).contDiffOn) hf hle
    (fun x hx => ?_) (contDiff_touching q z).contDiffOn hzΩ (by simp [touching]) ?_
    (a := 3 / (2 * ‖z - q‖)) (by have := norm_pos_iff.2 (sub_ne_zero.2 hzq); positivity)
    (Eventually.of_forall fun y hy => le_touching hzq (hout y hy)))
  · refine le_of_eq_of_le ?_ (hle' x hx)
    rw [← hXs x, map_sum]
    simp [dirDeriv, map_smul]
  · have hd : ∑ i, dirDeriv (fun i => bas i) (touching q z) i z * X i z =
        innerSL ℝ (‖z - q‖⁻¹ • (z - q)) (∑ i, X i z • bas i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, dirDeriv_eq _ (hasFDerivAt_touching q z)]
    rw [hd, hXs, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (sub_ne_zero.2 hzq)
    positivity

end DiracUniqueContinuation
