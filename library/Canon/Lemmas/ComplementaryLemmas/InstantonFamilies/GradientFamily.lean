/-
The gradient of a series of cylinder functions, and of a smooth family of such series.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.SingularForms.PerturbationSpace
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Gradients in smooth families of holonomy perturbations

Let countably many cylinder functions of the singular connections on the complement of a link, with
their weights, give a Banach space of perturbations.  The gradient of the sum of a series of these
functions is the sum of the gradients: the weights bound the gradients with all derivatives, so that
their series is smooth over the three-sphere, which is an orbifold.  So at each singular connection
and each point the gradient is a continuous linear function of the coefficients, and it depends
smoothly on the parameters of a smooth family.

## Main results

* `ComplementaryLemmas.isVariation_tsum`: the gradient of a series, term by term.
* `ComplementaryLemmas.contMDiff_variation`: the gradients in a smooth family.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal RealInnerProductSpace
open Set MeasureTheory SingularInstanton FurtherProofs.Orbifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (readForm readPair)

noncomputable section

namespace ComplementaryLemmas

open OrbifoldSpace

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ B : Form} {φ : ℕ → Form → ℝ} {C π : ℕ → ℝ}

/-- The gradients of the functions of a perturbation space at a connection are bounded, with all
derivatives, by multiples of the weights. -/
private theorem exists_hasHessianBound (hφ : IsPerturbationSpace V G A₀ φ C)
    (hB : B ∈ configurationSpace V G A₀) (m : ℕ) : ∃ K : ℝ≥0, ∀ i,
      HasHessianBound V G A₀ m (K * C i) (0, starTwo G (variation V (φ i) B)) := by
  obtain ⟨p, hp⟩ := hφ.2.2.2.2.2.2 0 m
  choose c hc using hB.2.2.2
  obtain ⟨K, hK⟩ := hp (∑ l ∈ Finset.range (p + 1), |c l|)
  refine ⟨K.toNNReal, fun i l hl x hx => ?_⟩
  have h1 := hK i B hB 0 (fun l hl x hx => (hc l x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |c l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))))) (isOrbifoldSmooth_zero_direction V G A₀)
    (hasHessianBound_zero V G A₀ p zero_le_one) l hl x hx
  simp only [gradientDeriv, iteratedDeriv_zero, smul_zero, add_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (hφ.1 i).le)

/-- The derivative of a function of connections along a multiple of a form. -/
private theorem hasDerivAt_smul {f : Form → ℝ} {b : Form} {D : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (B + s • b)) D 0) (c : ℝ) :
    HasDerivAt (fun s : ℝ => f (B + s • c • b)) (D * c) 0 := by
  have h1 := HasDerivAt.comp (h₂ := fun s : ℝ => f (B + s • b)) (h := fun s => s * c) (0 : ℝ)
    (by simpa using h) ((hasDerivAt_id (0 : ℝ)).mul_const c)
  simpa only [Function.comp_def, mul_smul, one_mul] using h1

/-- Series of functions of a perturbation space can be differentiated term by term along lines. -/
private theorem hasDerivAt_tsum_line (hφ : IsPerturbationSpace V G A₀ φ C)
    (hπ : π ∈ perturbationSequences C) {b : Form}
    (hline : ∀ s : ℝ, B + s • b ∈ configurationSpace V G A₀) (hb : IsOrbifoldSmooth V G A₀ (0, b))
    (hb1 : HasHessianBound V G A₀ 0 1 (0, b)) {D : ℕ → ℝ}
    (hD : ∀ i, HasDerivAt (fun s : ℝ => φ i (B + s • b)) (D i) 0) :
    HasDerivAt (fun s : ℝ => ∑' i, π i * φ i (B + s • b)) (∑' i, π i * D i) 0 := by
  have hB : B ∈ configurationSpace V G A₀ := by simpa using hline 0
  obtain ⟨K, hK⟩ := hφ.2.2.2.2.1 1
  have hd (i : ℕ) : Differentiable ℝ fun s : ℝ => φ i (B + s • b) :=
    (hφ.2.2.2.1 i B hB b hb).1.differentiable (by simp)
  have h1 (i : ℕ) (s : ℝ) : ‖π i * deriv (fun t : ℝ => φ i (B + t • b)) s‖ ≤ K * (C i * |π i|) := by
    have h2 := hK i _ (hline s) b hb hb1
    simp only [iteratedDeriv_one, add_assoc, ← add_smul] at h2
    rw [deriv_comp_const_add (f := fun t : ℝ => φ i (B + t • b)), add_zero] at h2
    calc ‖π i * deriv (fun t : ℝ => φ i (B + t • b)) s‖ ≤ |π i| * (K * C i) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = K * (C i * |π i|) := by ring
  have h2 := hasDerivAt_tsum (hπ.mul_left K) (fun i s => (hd i s).hasDerivAt.const_mul (π i)) h1
    (hφ.summable_mul hπ (hline 0)).of_abs 0
  simpa only [(hD _).deriv] using h2

section Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {R : Gram} {r : X → ℍ[ℝ]}

section Terms

variable (h : IsSphere V G A₀ R F r) (hφ : IsPerturbationSpace V G A₀ φ C)
  (hB : B ∈ configurationSpace V G A₀)
include h hφ hB

/-- The gradient of a function of a perturbation space represents its derivative. -/
private theorem isVariation_apply (i : ℕ) : IsVariation V (φ i) B (variation V (φ i) B) := by
  obtain ⟨ν, hν⟩ := hφ.2.2.1 i B hB
  rwa [hν.variation_eq h.isReading.isOpen h.eq_inter]

/-- The gradients of the functions of a perturbation space are smooth over the orbifold. -/
private theorem isOrbifoldSmooth_gradient (i : ℕ) :
    IsOrbifoldSmooth V G A₀ (0, starTwo G (variation V (φ i) B)) := by
  have hν := isVariation_apply h hφ hB i
  obtain ⟨-, hd, -⟩ := smoothOn_sqrt_det h.isReading.smoothOn_gram fun q => h.det_gram_pos
  refine ⟨contDiffOn_const, fun a => hd.smul (ContDiffOn.sum fun d _ =>
    (h.isReading.smoothOn_gram a d).smul (hν.1 d)), fun x _ => ⟨rfl, fun a => ?_⟩, fun l => ?_⟩
  · simp [starTwo, Fin.sum_univ_three, hν.2.1]
  · obtain ⟨K, hK⟩ := exists_hasHessianBound hφ hB l
    exact ⟨K * C i, hK i l le_rfl⟩

/-- The gradient of a function of a perturbation space as the star of a one-form over the
orbifold. -/
private theorem variation_eq_starOne (i : ℕ) : variation V (φ i) B =
    starOne G (ofForm V R r (toForm V R r F (starTwo G (variation V (φ i) B)))) := by
  funext a q
  by_cases hq : q ∈ V
  · rw [← h.starOne_starTwo (variation V (φ i) B) hq]
    simp only [starOne, h.ofForm_toForm _ _ hq]
  · simp [(isVariation_apply h hφ hB i).2.2.1 a q hq, starOne, ofForm, indicator_of_notMem hq]

variable [I.Boundaryless] [CompactSpace (Cover I X)]

/-- Bounds of the gradients as one-forms over the orbifold, with all derivatives, by multiples of
the weights. -/
private theorem exists_orderSize_le (m : ℕ) : ∃ K : ℝ≥0, ∀ i x, F.forms.orderSize m
    (toForm V R r F (starTwo G (variation V (φ i) B))) x ≤ (K * (C i).toNNReal : ℝ≥0) := by
  obtain ⟨D, hD⟩ := h.exists_orderSize_toSection_le m
  obtain ⟨K, hK⟩ := exists_hasHessianBound hφ hB (m + 3)
  refine ⟨D * K, fun i x => (MetricBundle.orderSize_snd_le m x
    (h.isSmooth_toSection (isOrbifoldSmooth_gradient h hφ hB i))).trans
      ((hD _ (isOrbifoldSmooth_gradient h hφ hB i) (K * (C i).toNNReal) ?_ x).trans_eq ?_)⟩
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ (hφ.1 i).le]
    exact hK i
  · push_cast
    rw [mul_assoc]

/-- Bounds of the gradients as one-forms over the orbifold. -/
private theorem exists_norm_toForm_le : ∃ K : ℝ≥0, ∀ i x,
    ‖toForm V R r F (starTwo G (variation V (φ i) B)) x‖ ≤ K * C i := by
  obtain ⟨K, hK⟩ := exists_orderSize_le h hφ hB 0
  refine ⟨K, fun i x => ?_⟩
  have h1 := hK i x
  rw [MetricBundle.orderSize_zero, enorm_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    Real.coe_toNNReal _ (hφ.1 i).le] at h1
  exact h1

/-- The gradients at a point are bounded by multiples of the weights. -/
private theorem exists_norm_variation_le (a : Fin 3) {q : ℍ[ℝ]} (hq : q ∈ V) :
    ∃ K : ℝ, ∀ i, ‖variation V (φ i) B a q‖ ≤ K * C i := by
  obtain ⟨x, rfl⟩ := h.subset_range hq
  obtain ⟨L, hL⟩ := h.exists_starOne_eq hq a
  obtain ⟨K, hK⟩ := exists_norm_toForm_le h hφ hB
  refine ⟨‖L‖ * K, fun i => ?_⟩
  rw [variation_eq_starOne h hφ hB i, hL, mul_assoc]
  exact L.le_of_opNorm_le_of_le le_rfl (hK i x)

end Terms

section Series

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]

/-- The integral of the product of a test form with the star of a one-form over the orbifold. -/
private theorem sphereIntegral_starOne (h : IsSphere V G A₀ R F r)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.forms.IsSmooth a) {b : Form}
    (hb : ∀ i, SmoothOn (b i) V) (h0 : ∀ i, ∀ q ∉ V, b i q = 0) :
    (sphereIntegral fun q => ∑ i, ⟪starOne G (ofForm V R r a) i q, b i q⟫) =
      ∫ x, ⟪a x, readForm R r b x⟫ ∂T.volume := by
  have hVs : V ⊆ sphere 0 1 := h.eq_inter ▸ inter_subset_right
  have ha' (i : Fin 3) : SmoothOn (ofForm V R r a i) V :=
    (h.smoothOn_ofSection (f := fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), a x))
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha⟩)).2 i
  let ψ (q : ℍ[ℝ]) : ℝ := ∑ i, ⟪∑ c, R q i c • ofForm V R r a c q, ∑ c, R q i c • b c q⟫
  have hψ {q : ℍ[ℝ]} (hq : q ∉ V) : ψ q = 0 := by simp [ψ, h0 _ q hq]
  have hc {b : Form} (hb : ∀ i, SmoothOn (b i) V) (i : Fin 3) :
      ContinuousOn (fun q => ∑ c, R q i c • b c q) V := continuousOn_finsetSum _ fun c _ =>
    ((h.isReading.smoothOn i c).continuousOn hVs).smul ((hb c).continuousOn hVs)
  have h1 (q : ℍ[ℝ]) : ∑ i, ⟪starOne G (ofForm V R r a) i q, b i q⟫ = √(G q).det * ψ q := by
    by_cases hq : q ∈ V
    · simp only [starOne, ← h.isReading.transpose_mul_self hq, Matrix.mul_apply,
        Matrix.transpose_apply, ψ, Fin.sum_univ_three, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    · rw [hψ hq, mul_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [h0 i q hq, inner_zero_right]
  have hψc : ContinuousOn ψ V :=
    continuousOn_finsetSum _ fun i _ => (hc ha' i).inner (hc hb i)
  simp only [h1, ← h.integral_comp hψc fun _ => hψ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : r x ∈ V
  · change ⟪readForm R r (ofForm V R r a) x, readForm R r b x⟫ = _
    rw [h.readForm_ofForm a hx]
  · rw [hψ hx, show readForm R r b x = 0 from PiLp.ext fun i => by simp [readForm, h0 _ _ hx],
      inner_zero_right]

/-- The gradient of a series, term by term, over the orbifold. -/
private theorem isVariation_tsum_of_isSphere [CompactSpace (Cover I X)] (h : IsSphere V G A₀ R F r)
    (hφ : IsPerturbationSpace V G A₀ φ C) (hB : B ∈ configurationSpace V G A₀)
    (hπ : π ∈ perturbationSequences C) {f : Form → ℝ}
    (hf : ∀ B ∈ configurationSpace V G A₀, f B = ∑' i, π i * φ i B) :
    IsVariation V f B fun a q => ∑' i, π i • variation V (φ i) B a q := by
  have hVs : V ⊆ sphere 0 1 := h.eq_inter ▸ inter_subset_right
  have hp : Function.Surjective (proj : Cover I X → X) := fun x => ⟨lift x, proj_lift x⟩
  have := hp.compactSpace continuous_proj
  have hν := isVariation_apply h hφ hB
  let g (i : ℕ) : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    toForm V R r F (starTwo G (variation V (φ i) B))
  have hg (i : ℕ) : F.forms.IsSmooth (g i) :=
    (MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection (isOrbifoldSmooth_gradient h hφ hB i))).2
  have hgν (i : ℕ) : variation V (φ i) B = starOne G (ofForm V R r (g i)) :=
    variation_eq_starOne h hφ hB i
  obtain ⟨K, hgK⟩ := exists_norm_toForm_le h hφ hB
  have hπg (i : ℕ) (x : X) : ‖π i • g i x‖ ≤ K * (C i * |π i|) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hgK i x) (abs_nonneg _)).trans_eq (by ring)
  have hsum (x : X) : Summable fun i => π i • g i x :=
    (hπ.mul_left (K : ℝ)).of_norm_bounded fun i => hπg i x
  have hw : F.forms.IsSmooth fun x => ∑' i, π i • g i x := by
    refine MetricBundle.isSmooth_tsum (fun i => (hg i).const_smul (π i)) fun m _ _ => ?_
    obtain ⟨K, hK⟩ := exists_orderSize_le h hφ hB m
    refine ⟨fun i => (‖π i‖₊ * (K * (C i).toNNReal) : ℝ≥0), ?_, fun i x _ => ?_⟩
    · rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
      refine (hπ.mul_left (K : ℝ)).congr fun i => ?_
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (hφ.1 i).le, coe_nnnorm,
        Real.norm_eq_abs]
      ring
    · dsimp only
      rw [MetricBundle.orderSize_const_smul m (hg i), ENNReal.coe_mul]
      exact mul_le_mul' le_rfl (hK i x)
  have hwν : (fun a q => ∑' i, π i • variation V (φ i) B a q) =
      starOne G (ofForm V R r fun x => ∑' i, π i • g i x) := by
    funext a q
    by_cases hq : q ∈ V
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      obtain ⟨L, hL⟩ := h.exists_starOne_eq hq a
      rw [hL, L.map_tsum (hsum x)]
      simp only [map_smul, ← hL, ← hgν]
    · simp [(hν _).2.2.1 a q hq, starOne, ofForm, indicator_of_notMem hq]
  have hVs' (i : Fin 3) : SmoothOn (ofForm V R r (fun x => ∑' i, π i • g i x) i) V :=
    (h.smoothOn_ofSection (f := fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), ∑' i, π i • g i x))
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, hw⟩)).2 i
  refine ⟨fun a => ?_, fun a q => ?_, fun a q hq => ?_, fun b hb1 hb2 ⟨L, hLV, hL, h0⟩ => ?_⟩
  · obtain ⟨hd, -, hi⟩ := smoothOn_sqrt_det h.isReading.smoothOn_gram fun q => h.det_gram_pos
    rw [hwν]
    exact hd.smul (ContDiffOn.sum fun d _ => (hi a d).smul (hVs' d))
  · by_cases hq : q ∈ V
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      obtain ⟨L, hL⟩ := h.exists_starOne_eq hq a
      have h1 : Summable fun i => π i • variation V (φ i) B a (r x) := by
        simpa only [map_smul, ← hL, ← hgν] using L.summable (hsum x)
      have h2 (q : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) q = q.re := by
        simp [Quaternion.inner_def]
      rw [← h2, ContinuousLinearMap.map_tsum _ h1]
      simp [h2, (hν _).2.1]
    · simp [(hν _).2.2.1 a q hq]
  · simp [(hν _).2.2.1 a q hq]
  have h0' (i : Fin 3) (q : ℍ[ℝ]) (hq : q ∉ V) : b i q = 0 := h0 i q fun hqL => hq (hLV hqL)
  have hbV (i : Fin 3) : SmoothOn (b i) V := (hb1 i).mono_sphere hVs
  have hbs : F.forms.IsSmooth (readForm R r b) := h.isSmooth_readForm hbV hLV hL h0
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖readForm R r b x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range hbs.continuous_norm).bddAbove
    exact ⟨|M|, abs_nonneg M, fun x => (hM (mem_range_self x)).trans (le_abs_self M)⟩
  have hint : ∑' i, π i * (sphereIntegral fun q => ∑ a, ⟪variation V (φ i) B a q, b a q⟫) =
      sphereIntegral fun q => ∑ a, ⟪∑' i, π i • variation V (φ i) B a q, b a q⟫ := by
    have h1 (i : ℕ) : π i * (sphereIntegral fun q => ∑ a, ⟪variation V (φ i) B a q, b a q⟫) =
        ∫ x, ⟪readForm R r b x, π i • g i x⟫ ∂T.volume := by
      rw [hgν i, sphereIntegral_starOne h (hg i) hbV h0', ← integral_const_mul]
      simp only [real_inner_comm, real_inner_smul_right]
    have h2 : (sphereIntegral fun q => ∑ a, ⟪∑' i, π i • variation V (φ i) B a q, b a q⟫) =
        ∫ x, ∑' i, ⟪readForm R r b x, π i • g i x⟫ ∂T.volume := by
      refine (congrArg (fun ν : Form => sphereIntegral fun q => ∑ a, ⟪ν a q, b a q⟫) hwν).trans
        ((sphereIntegral_starOne h hw hbV h0').trans ?_)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [real_inner_comm]
      exact (innerSL ℝ (readForm R r b x)).map_tsum (hsum x)
    simp only [h1]
    rw [h2]
    have hc (i : ℕ) : Continuous fun x => ⟪readForm R r b x, π i • g i x⟫ := by
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
      have h3 := (hg i).const_smul (π i)
      exact ((((hbs.add h3).continuous_norm.mul (hbs.add h3).continuous_norm).sub
        (hbs.continuous_norm.mul hbs.continuous_norm)).sub
          (h3.continuous_norm.mul h3.continuous_norm)).div_const 2
    refine integral_tsum_of_summable_integral_norm (fun i =>
      (hc i).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    refine ((hπ.mul_left (K : ℝ)).mul_left (M * T.volume.real univ)).of_nonneg_of_le
      (fun i => integral_nonneg fun x => norm_nonneg _) fun i => ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (integrable_const _)
      (ae_of_all _ fun x => (norm_inner_le_norm _ _).trans
        (mul_le_mul (hM x) (hπg i x) (norm_nonneg _) hM0))).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + M)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have hcb (x : X) : readForm R r (c • b) x = c • readForm R r b x :=
    PiLp.ext fun i => by simp [readForm, Finset.smul_sum, smul_comm c]
  have hb : IsOrbifoldSmooth V G A₀ (0, c • b) := by
    refine h.isOrbifoldSmooth_of_isSmooth
      (f := fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), c • readForm R r b x))
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, hbs.const_smul c⟩)
      contDiffOn_const (fun i => (hbV i).const_smul c) (fun q _ => ⟨rfl, fun i => ?_⟩) fun x _ => ?_
    · simp [hb2]
    · rw [← hcb]
      rfl
  have hbc : HasHessianBound V G A₀ 0 1 (0, c • b) := by
    intro l hl q hq
    obtain ⟨x, rfl⟩ := h.subset_range hq
    rw [Nat.le_zero.1 hl, Function.iterate_zero, id, ← h.norm_readForm _ hq, hcb, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc0, hc]
    exact inv_mul_le_one_of_le₀ ((hM x).trans (by linarith)) (by positivity)
  have h1 := hasDerivAt_tsum_line hφ hπ (fun s => (h.line hB hb s).1) hb hbc fun i =>
    hasDerivAt_smul ((hν i).2.2.2 b hb1 hb2 ⟨L, hLV, hL, h0⟩) c
  simp only [← hf _ (h.line hB hb _).1] at h1
  have h2 := hasDerivAt_smul h1 c⁻¹
  rw [inv_smul_smul₀ hc0.ne'] at h2
  simp only [← mul_assoc, tsum_mul_right] at h2
  rwa [mul_inv_cancel_right₀ hc0.ne', hint] at h2

end Series

end Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The gradient of a series**, term by term.  The sum of the gradients of the functions of a
perturbation space, with the coefficients of an element of the Banach space, is the gradient of that
element. -/
theorem isVariation_tsum (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hφ : IsPerturbationSpace Γ.complement G A₀ φ C)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (hπ : π ∈ perturbationSequences C)
    {f : Form → ℝ} (hf : ∀ B ∈ configurationSpace Γ.complement G A₀, f B = ∑' i, π i * φ i B) :
    IsVariation Γ.complement f B fun a x => ∑' i, π i • variation Γ.complement (φ i) B a x := by
  obtain ⟨ζ, T, E, R, hζ, h⟩ := hG.exists_isSphere hA
  borelize (ConeSphere ζ)
  exact isVariation_tsum_of_isSphere h hφ hB hπ hf

/-- **The gradient in a smooth family.**  If the coefficients of a series of functions of a
perturbation space are a smooth map to `ℓ¹`, after multiplication by the weights, then the gradient
at each singular connection and each point is a smooth function of the parameter. -/
theorem contMDiff_variation (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    (hφ : IsPerturbationSpace Γ.complement G A₀ φ C) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H P] {k : WithTop ℕ∞} {w : P → lp (fun _ : ℕ => ℝ) 1}
    (hw : ContMDiff J 𝓘(ℝ, lp (fun _ : ℕ => ℝ) 1) k w) {f : P → Form → ℝ}
    (hf : ∀ γ, ∀ B ∈ configurationSpace Γ.complement G A₀, f γ B = ∑' i, w γ i / C i * φ i B)
    (hB : B ∈ configurationSpace Γ.complement G A₀) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    ContMDiff J 𝓘(ℝ, ℍ[ℝ]) k fun γ => variation Γ.complement (f γ) B a x := by
  obtain ⟨ζ, T, E, R, hζ, h⟩ := hG.exists_isSphere hA
  borelize (ConeSphere ζ)
  obtain ⟨K, hK⟩ := exists_norm_variation_le h hφ hB a hx
  let v : lp (fun _ : ℕ => ℍ[ℝ]) ∞ := ⟨fun i => (C i)⁻¹ • variation Γ.complement (φ i) B a x,
    memℓp_infty ⟨K, by
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hφ.1 i), inv_mul_le_iff₀ (hφ.1 i),
        mul_comm]
      exact hK i⟩⟩
  let L := (lp.dualPairing 1 ∞ (fun _ : ℕ => ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ[ℝ])) (K := 1)
    fun _ => ContinuousLinearMap.opNorm_lsmul_le).flip v
  refine (L.contMDiff.comp hw).congr fun γ => ?_
  have hπ : (fun i => w γ i / C i) ∈ perturbationSequences C := by
    have h1 := (lp.memℓp (w γ)).summable (by simp)
    refine h1.congr fun i => ?_
    simp [abs_div, abs_of_pos (hφ.1 i), mul_div_cancel₀ _ (hφ.1 i).ne']
  rw [(isVariation_tsum hG hA hφ hB hπ (hf γ)).variation_eq h.isReading.isOpen h.eq_inter]
  refine tsum_congr fun i => ?_
  change _ = w γ i • (C i)⁻¹ • variation Γ.complement (φ i) B a x
  rw [smul_smul, div_eq_mul_inv]

end ComplementaryLemmas
