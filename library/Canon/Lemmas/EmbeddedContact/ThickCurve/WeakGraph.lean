/-
Weak convergence of thick curves to the graph of a holomorphic function.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Radial
import Canon.Lemmas.EmbeddedContact.ThickCurve.WeakZeros
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Weak convergence to a graph

Let thick curves of bounded mass tend to the graph of a holomorphic function `y` of one variable.
Their two-forms are closed, and the function `p.2 - y p.1` is zero on the limit.  So in the limit
their product with its derivative is zero, and the two-forms are multiples of that of the graph.

## Main result

* `EmbeddedContact.TendstoZeros.tendsto_integral_graph`: the convergence of all components.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

variable {V W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {K : ℝ} {ε : ℕ → ℝ} {g : ℂ × ℂ → ℝ}

/-- Continuous functions are limits of smooth functions with supports in one compact set. -/
private theorem exists_contDiff_approx (hV : IsOpen V) (hg : Continuous g)
    (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V) : ∃ L, IsCompact L ∧ L ⊆ V ∧ tsupport g ⊆ L ∧
      ∀ η > 0, ∃ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ L ∧ ∀ p, |g p - h p| ≤ η := by
  obtain ⟨ρ, hρ, h1⟩ := hc.isCompact.exists_cthickening_subset_open hV hgV
  refine ⟨cthickening ρ (tsupport g), hc.isCompact.cthickening, h1,
    self_subset_cthickening _, fun η hη => ?_⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hg) η hη
  obtain ⟨h, hh, h3⟩ := hg.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min hρ hδ)
  refine ⟨h, hh, closure_minimal (fun p hp => ?_) isClosed_cthickening, fun p => ?_⟩
  · by_contra hp'
    have h4 (x) (hx : x ∈ ball p (min ρ δ)) : g x = 0 := image_eq_zero_of_notMem_tsupport fun h5 =>
      hp' (mem_cthickening_of_dist_le p x ρ _ h5
        ((dist_comm _ _).trans_lt (lt_of_lt_of_le hx (min_le_left _ _))).le)
    have h5 := h4 p (mem_ball_self (lt_min hρ hδ))
    refine hp (dist_le_zero.1 ?_)
    exact h5 ▸ h3 p 0 fun x hx => by rw [h4 x hx, h5, dist_self]
  · rw [abs_sub_comm]
    exact h3 p η fun x hx => (h2 (lt_of_lt_of_le hx (min_le_right _ _))).le

private theorem integrable_mul (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V)
    {ψ : ℂ × ℂ → ℝ} (hψ : ContinuousOn ψ V) : Integrable fun p => g p * ψ p :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((hg.continuousOn.mul (hψ.mono hgV)).integrableOn_compact hc.isCompact)
    fun p hp => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hp) (ψ p)

private theorem integral_sub_add {F₁ F₂ F₃ : ℂ × ℂ → ℝ} (h₁ : Integrable F₁) (h₂ : Integrable F₂)
    (h₃ : Integrable F₃) :
    ∫ p, (F₁ p - F₂ p + F₃ p) = (∫ p, F₁ p) - (∫ p, F₂ p) + ∫ p, F₃ p := by
  rw [← integral_sub h₁ h₂]
  exact integral_add (h₁.sub h₂) h₃

private theorem norm_apply_le (σ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℂ × ℂ) :
    ‖σ ![a, b]‖ ≤ ‖a‖ * ‖b‖ * ‖σ‖ := by
  simpa [Fin.prod_univ_two, mul_comm] using σ.le_opNorm ![a, b]

/-- The integral of a function that is at most a multiple of a two-form. -/
private theorem norm_integral_le (hW : IsOpen W) (hb : Bornology.IsBounded W) {ρ : ℝ}
    {S : Set (ℂ × ℂ)} {σ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : IsThickCurve J K ρ W S σ ∧ ∫ p in W, ‖σ p‖ ≤ K) {F : ℂ × ℂ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ p ∈ W, ‖F p‖ ≤ c * ‖σ p‖) (hF0 : ∀ p ∉ W, F p = 0) : ‖∫ p, F p‖ ≤ c * K := by
  have h1 : IntegrableOn σ W := .of_bound hb.measure_lt_top
    (hσ.1.contDiffOn.continuousOn.aestronglyMeasurable hW.measurableSet) _
    (ae_restrict_of_forall_mem hW.measurableSet hσ.1.norm_le)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
  refine (norm_integral_le_of_norm_le (h1.norm.const_mul c)
    (ae_restrict_of_forall_mem hW.measurableSet hF)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hσ.2 hc

/-- The two-forms are small on functions that are zero on the limit. -/
private theorem tendsto_integral_of_eq_zero (hVW : V ⊆ W) (h : TendstoZeros V Z τ f)
    (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (τ n) ∧ ∫ p in W, ‖τ n p‖ ≤ K)
    (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V)
    (hgf : ∀ p ∈ V, f p = 0 → g p = 0) (a b : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, g p * τ n p ![a, b]) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hδ : 0 < η / (‖a‖ * ‖b‖ * |K| + 1) := by positivity
  set δ := η / (‖a‖ * ‖b‖ * |K| + 1) with hδη
  filter_upwards [hτ, h.eventually_notMem (tsupport g ∩ {p | δ ≤ ‖g p‖})
    (hc.isCompact.inter_right (isClosed_le continuous_const hg.norm)) (fun p hp => hgV hp.1)
    fun p hp h0 => hδ.not_ge (hp.2.trans_eq (by rw [hgf p (hgV hp.1) h0, norm_zero]))] with n hn hn'
  rw [dist_zero_right]
  refine (norm_integral_le hW hb hn (c := δ * (‖a‖ * ‖b‖)) (by positivity) (fun p hp => ?_)
    fun p hp => ?_).trans_lt ?_
  · by_cases h1 : p ∈ tsupport g ∩ {p | δ ≤ ‖g p‖}
    · simp [hn.1.eq_zero p hp (hn' p h1)]
    · have h2 : ‖g p‖ ≤ δ := by
        by_contra! h2
        exact h1 ⟨subset_tsupport g (norm_pos_iff.1 (hδ.trans h2)), h2.le⟩
      rw [norm_mul, mul_assoc]
      exact mul_le_mul h2 (norm_apply_le _ a b) (norm_nonneg _) hδ.le
  · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hVW (hgV h)), zero_mul]
  · calc _ ≤ δ * (‖a‖ * ‖b‖ * |K|) := by
          rw [mul_assoc]
          gcongr
          exact le_abs_self K
      _ < δ * (‖a‖ * ‖b‖ * |K| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = η := div_mul_cancel₀ _ (by positivity)

/-- The same for the derivative of such a function, with smooth test functions. -/
private theorem tendsto_integral_fderiv_of_contDiff (hV : IsOpen V) (hVW : V ⊆ W)
    (h : TendstoZeros V Z τ f) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (τ n) ∧ ∫ p in W, ‖τ n p‖ ≤ K)
    {l : ℂ × ℂ → ℝ} (hl : ContDiffOn ℝ 1 l V) (hlf : ∀ p ∈ V, f p = 0 → l p = 0)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V) (a b c : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, g p * (fderiv ℝ l p a * τ n p ![b, c] - fderiv ℝ l p b * τ n p ![a, c] +
      fderiv ℝ l p c * τ n p ![a, b])) atTop (𝓝 0) := by
  have hs (v) : tsupport (fun p => fderiv ℝ g p v * l p) ⊆ tsupport g :=
    (tsupport_mul_subset_left (g := l)).trans (tsupport_fderiv_apply_subset ℝ v)
  have hG (v : ℂ × ℂ) : Continuous fun p => fderiv ℝ g p v * l p := by
    refine continuous_of_tsupport fun p hp => ?_
    exact ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt.mul
      (hl.continuousOn.continuousAt (hV.mem_nhds (hgV (hs v hp))))
  have hGc (v : ℂ × ℂ) : HasCompactSupport fun p => fderiv ℝ g p v * l p :=
    hc.mono' ((subset_tsupport _).trans (hs v))
  have h0 (x y z : ℂ × ℂ) := tendsto_integral_of_eq_zero hVW h hW hb hτ (hG x) (hGc x)
    ((hs x).trans hgV) (fun p hp h0 => by rw [hlf p hp h0, mul_zero]) y z
  have h1 := (((h0 a b c).sub (h0 b a c)).add (h0 c a b)).neg
  rw [sub_zero, add_zero, neg_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hτ] with n ⟨hn, _⟩
  have ht (x y : ℂ × ℂ) : ContDiffOn ℝ 1 (fun p => τ n p ![x, y]) V :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).contDiff.comp_contDiffOn
      ((hn.contDiffOn.of_le (by norm_cast)).mono hVW)
  let A (x y z p : ℂ × ℂ) : ℝ := g p * fderiv ℝ (fun p => l p * τ n p ![y, z]) p x +
    fderiv ℝ g p x * (l p * τ n p ![y, z])
  let B (x y z p : ℂ × ℂ) : ℝ := fderiv ℝ g p x * l p * τ n p ![y, z]
  have hA (x y z : ℂ × ℂ) : Integrable (A x y z) ∧ ∫ p, A x y z p = 0 :=
    integral_mul_fderiv_add hV hg hc hgV (hl.mul (ht y z)) x
  have hB (x y z : ℂ × ℂ) : Integrable (B x y z) :=
    integrable_mul (hG x) (hGc x) ((hs x).trans hgV) (ht y z).continuousOn
  have hAB (p : ℂ × ℂ) : g p * (fderiv ℝ l p a * τ n p ![b, c] - fderiv ℝ l p b * τ n p ![a, c] +
      fderiv ℝ l p c * τ n p ![a, b]) =
        (A a b c p - A b a c p + A c a b p) - (B a b c p - B b a c p + B c a b p) := by
    by_cases hp : p ∈ V
    · have hD (x y z : ℂ × ℂ) : fderiv ℝ (fun p => l p * τ n p ![y, z]) p x =
          l p * fderiv ℝ (τ n) p x ![y, z] + τ n p ![y, z] * fderiv ℝ l p x := by
        have h2 := ((hl.contDiffAt (hV.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
        have h3 := (((hn.contDiffOn.mono hVW).contDiffAt (hV.mem_nhds hp)).differentiableAt
          (by simp)).hasFDerivAt
        have h4 : HasFDerivAt (fun p => l p * τ n p ![y, z]) _ p :=
          h2.mul ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![y, z]).hasFDerivAt.comp p h3)
        rw [h4.fderiv]
        simp
      simp only [A, B]
      rw [hD, hD, hD, fderiv_apply_of_extDeriv (hn.extDeriv_eq_zero p (hVW hp)) a b c]
      ring
    · have h2 : p ∉ tsupport g := fun h => hp (hgV h)
      have h3 : fderiv ℝ g p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        h2 (tsupport_fderiv_subset ℝ h)
      simp [A, B, image_eq_zero_of_notMem_tsupport h2, h3]
  simp only [hAB]
  refine Eq.trans ?_ (integral_sub (((hA a b c).1.sub (hA b a c).1).add (hA c a b).1)
    (((hB a b c).sub (hB b a c)).add (hB c a b))).symm
  have h2 := integral_sub_add (hA a b c).1 (hA b a c).1 (hA c a b).1
  rw [(hA a b c).2, (hA b a c).2, (hA c a b).2, sub_zero, add_zero] at h2
  exact (zero_sub _).symm.trans
    (congrArg₂ _ h2.symm (integral_sub_add (hB a b c) (hB b a c) (hB c a b)).symm)

private theorem continuousOn_fderiv_mul (hV : IsOpen V) {l : ℂ × ℂ → ℝ} (hl : ContDiffOn ℝ 1 l V)
    {σ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ContinuousOn σ V) (a b c : ℂ × ℂ) :
    ContinuousOn (fun p => fderiv ℝ l p a * σ p ![b, c] - fderiv ℝ l p b * σ p ![a, c] +
      fderiv ℝ l p c * σ p ![a, b]) V := by
  have h1 (x y z : ℂ × ℂ) : ContinuousOn (fun p => fderiv ℝ l p x * σ p ![y, z]) V :=
    ((hl.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).mul
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![y, z]).continuous.comp_continuousOn hσ)
  exact ((h1 a b c).sub (h1 b a c)).add (h1 c a b)

/-- In the limit the product of the two-forms with the derivative of a function that is zero on the
limit is zero. -/
private theorem tendsto_integral_fderiv (hV : IsOpen V) (hVW : V ⊆ W)
    (h : TendstoZeros V Z τ f) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (τ n) ∧ ∫ p in W, ‖τ n p‖ ≤ K)
    {l : ℂ × ℂ → ℝ} (hl : ContDiffOn ℝ 1 l V) (hlf : ∀ p ∈ V, f p = 0 → l p = 0)
    (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V) (a b c : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, g p * (fderiv ℝ l p a * τ n p ![b, c] - fderiv ℝ l p b * τ n p ![a, c] +
      fderiv ℝ l p c * τ n p ![a, b])) atTop (𝓝 0) := by
  obtain ⟨L, hL, hLV, hgL, happ⟩ := exists_contDiff_approx hV hg hc hgV
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn
    ((hl.continuousOn_fderiv_of_isOpen hV le_rfl).mono hLV)
  set N : ℝ := 3 * (|B| * (‖a‖ * ‖b‖ * ‖c‖))
  have hN : 0 ≤ N := by positivity
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hδ : 0 < η / 2 / (N * |K| + 1) := by positivity
  set δ := η / 2 / (N * |K| + 1) with hδη
  obtain ⟨φ, hφ, hφL, hgφ⟩ := happ δ hδ
  have hφc : HasCompactSupport φ := hL.of_isClosed_subset (isClosed_tsupport φ) hφL
  filter_upwards [hτ, Metric.tendsto_nhds.1 (tendsto_integral_fderiv_of_contDiff hV hVW h hW hb hτ
    hl hlf (hφ.of_le (by norm_cast)) hφc (hφL.trans hLV) a b c) (η / 2) (half_pos hη)] with n hn h1
  have h2 := continuousOn_fderiv_mul hV hl (hn.1.contDiffOn.continuousOn.mono hVW) a b c
  set ρ : ℂ × ℂ → ℝ := fun p => fderiv ℝ l p a * τ n p ![b, c] - fderiv ℝ l p b * τ n p ![a, c] +
    fderiv ℝ l p c * τ n p ![a, b]
  have h3 : ∫ p, g p * ρ p = (∫ p, φ p * ρ p) + ∫ p, (g p - φ p) * ρ p := by
    rw [← integral_add (integrable_mul hφ.continuous hφc (hφL.trans hLV) h2)]
    · exact integral_congr_ae (.of_forall fun p => by ring)
    · simp only [sub_mul]
      exact (integrable_mul hg hc hgV h2).sub
        (integrable_mul hφ.continuous hφc (hφL.trans hLV) h2)
  have h4 : ‖∫ p, (g p - φ p) * ρ p‖ ≤ δ * N * K := by
    have h5 (p) (hp : p ∉ L) : g p - φ p = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp (hgL h),
        image_eq_zero_of_notMem_tsupport fun h => hp (hφL h), sub_zero]
    refine norm_integral_le hW hb hn (by positivity) (fun p _ => ?_) fun p hp => ?_
    · by_cases hp : p ∈ L
      · have h6 (x y z : ℂ × ℂ) : ‖fderiv ℝ l p x * τ n p ![y, z]‖ ≤
            |B| * ‖x‖ * (‖y‖ * ‖z‖ * ‖τ n p‖) := by
          rw [norm_mul]
          exact mul_le_mul (((fderiv ℝ l p).le_opNorm x).trans (mul_le_mul_of_nonneg_right
            ((hB p hp).trans (le_abs_self B)) (norm_nonneg x))) (norm_apply_le _ y z)
            (norm_nonneg _) (by positivity)
        have h7 : ‖ρ p‖ ≤ N * ‖τ n p‖ := by
          refine (norm_add_le_of_le (norm_sub_le_of_le (h6 a b c) (h6 b a c))
            (h6 c a b)).trans_eq ?_
          ring
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hgφ p) h7 (norm_nonneg _) hδ.le
      · rw [h5 p hp, zero_mul, norm_zero]
        positivity
    · rw [h5 p fun h => hp (hVW (hLV h)), zero_mul]
  have h5 : δ * N * K < η / 2 := by
    calc δ * N * K ≤ δ * (N * |K|) := by
          rw [mul_assoc]
          gcongr
          exact le_abs_self K
      _ < δ * (N * |K| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = η / 2 := div_mul_cancel₀ _ (by positivity)
  rw [dist_zero_right] at h1 ⊢
  rw [h3]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Weak convergence to a graph**: if thick curves tend to the graph of a holomorphic function,
all components of their two-forms tend to those of the graph. -/
theorem TendstoZeros.tendsto_integral_graph (hV : IsOpen V) (hVW : V ⊆ W)
    (h : TendstoZeros V Z τ f) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (τ n) ∧ ∫ p in W, ‖τ n p‖ ≤ K) {D : Set ℂ}
    (hD : IsOpen D) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y D)
    (hf : ∀ p ∈ V, p.1 ∈ D ∧ (p.2 ≠ y p.1 → f p ≠ 0) ∧
      (p.2 = y p.1 → analyticOrderAt (fun w => f (p.1, w)) p.2 = 1))
    (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V) (u v : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, g p * τ n p ![u, v]) atTop (𝓝 (∫ x in D,
      g (x, y x) * (conj (u.2 - deriv y x * u.1) * (v.2 - deriv y x * v.1)).im)) := by
  set E : ℂ × ℂ → ℂ × ℂ → ℂ := fun w p => w.2 - deriv y p.1 * w.1 with hE
  have hE0 (w : ℂ × ℂ) : ContinuousOn (E w) V :=
    continuousOn_const.sub (((hy.deriv hD).continuousOn.comp continuousOn_fst
      fun p hp => (hf p hp).1).mul continuousOn_const)
  have hl : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => p.2 - y p.1) V :=
    contDiffOn_snd.sub (((hy.contDiffOn hD).restrict_scalars ℝ).comp contDiffOn_fst
      fun p hp => (hf p hp).1)
  have hd {p : ℂ × ℂ} (hp : p ∈ V) (r : ℂ →L[ℝ] ℝ) (w : ℂ × ℂ) :
      fderiv ℝ (fun p : ℂ × ℂ => r (p.2 - y p.1)) p w = r (E w p) := by
    have h1 := ((hy.differentiableAt (hD.mem_nhds (hf p hp).1)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ).comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => r (p.2 - y p.1)) _ p :=
      r.hasFDerivAt.comp p (hasFDerivAt_snd.sub h1)
    rw [h2.fderiv]
    simp [hE, mul_comm]
  have hl0 (r : ℂ →L[ℝ] ℝ) (p) (hp : p ∈ V) (h0 : f p = 0) : r (p.2 - y p.1) = 0 := by
    rw [sub_eq_zero.2 (by_contra fun h1 => (hf p hp).2.1 h1 h0), map_zero]
  have hs (ψ : ℂ × ℂ → ℝ) : tsupport (fun p => g p * ψ p) ⊆ V :=
    (tsupport_mul_subset_left (g := ψ)).trans hgV
  have hm {ψ : ℂ × ℂ → ℝ} (hψ : ContinuousOn ψ V) : Continuous fun p => g p * ψ p :=
    (hg.continuousOn.mul hψ).continuous_of_tsupport_subset hV (hs ψ)
  have hre (w : ℂ × ℂ) : ContinuousOn (fun p => (E w p).re) V :=
    reCLM.continuous.comp_continuousOn (hE0 w)
  have him : ContinuousOn (fun p => (conj (E u p) * E v p).im) V :=
    imCLM.continuous.comp_continuousOn
      ((conjCLE.continuous.comp_continuousOn (hE0 u)).mul (hE0 v))
  set G : ℂ × ℂ → ℝ := fun p => g p * (conj (E u p) * E v p).im
  have hG0 {p : ℂ × ℂ} (hp : p ∉ V) : G p = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hp (hgV h)) _
  have hG : ∫ x, ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * G (x, w) =
      ∫ x in D, G (x, y x) := by
    rw [← integral_indicator hD.measurableSet]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      refine (finsum_eq_single _ (y x) fun w hw => ?_).trans ?_
      · by_cases h1 : (x, w) ∈ V
        · have h2 : analyticOrderAt (fun w => f (x, w)) w = 0 :=
            analyticOrderAt_eq_zero.2 (Or.inr ((hf _ h1).2.1 hw))
          simp [h2]
        · rw [hG0 h1, mul_zero]
      · by_cases h1 : (x, y x) ∈ V
        · simp [(hf _ h1).2.2 rfl]
        · rw [hG0 h1, mul_zero]
    · refine (finsum_eq_zero_of_forall_eq_zero fun w => ?_).trans (indicator_of_notMem hx _).symm
      rw [hG0 fun h1 => hx (hf _ h1).1, mul_zero]
  have hl1 (r : ℂ →L[ℝ] ℝ) : ContDiffOn ℝ 1 (fun p : ℂ × ℂ => r (p.2 - y p.1)) V :=
    r.contDiff.comp_contDiffOn hl
  have t₁ := tendsto_integral_fderiv hV hVW h hW hb hτ (hl1 reCLM) (hl0 reCLM) hg hc hgV u v (0, 1)
  have t₂ := tendsto_integral_fderiv hV hVW h hW hb hτ (hl1 imCLM) (hl0 imCLM) (hm (hre u))
    hc.mul_right (hs _) v (0, 1) (0, I)
  have t₃ := tendsto_integral_fderiv hV hVW h hW hb hτ (hl1 imCLM) (hl0 imCLM) (hm (hre v))
    hc.mul_right (hs _) u (0, 1) (0, I)
  have t₄ := (h.tendsto_integral_of_isThickCurve hV hVW hW hb hτ (hm him) hc.mul_right (hs _)
    fun p hp => ?_).2
  · have t := ((t₁.sub t₂).add t₃).add t₄
    rw [sub_zero, add_zero, zero_add] at t
    refine Tendsto.congr' ?_ (hG ▸ t)
    filter_upwards [hτ] with n ⟨hn, _⟩
    have h1 := hn.contDiffOn.continuousOn.mono hVW
    have i₁ := integrable_mul hg hc hgV (continuousOn_fderiv_mul hV (hl1 reCLM) h1 u v (0, 1))
    have i₂ := integrable_mul (hm (hre u)) hc.mul_right (hs _)
      (continuousOn_fderiv_mul hV (hl1 imCLM) h1 v (0, 1) (0, I))
    have i₃ := integrable_mul (hm (hre v)) hc.mul_right (hs _)
      (continuousOn_fderiv_mul hV (hl1 imCLM) h1 u (0, 1) (0, I))
    have i₄ := integrable_mul (hm him) hc.mul_right (hs _) ((ContinuousAlternatingMap.apply ℝ
      (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn h1)
    rw [← integral_sub_add i₁ i₂ i₃]
    refine (integral_add ((i₁.sub i₂).add i₃) i₄).symm.trans
      (integral_congr_ae (.of_forall fun p => ?_))
    by_cases hp : p ∈ V
    · simp only [Pi.add_apply, Pi.sub_apply, hd hp]
      simp [hE]
      ring
    · simp [image_eq_zero_of_notMem_tsupport fun h => hp (hgV h)]
  · have hp := hs _ hp
    have h1 : ∀ᶠ w in 𝓝 p.2, (p.1, w) ∈ V :=
      (by fun_prop : Continuous fun w : ℂ => (p.1, w)).continuousAt (hV.mem_nhds hp)
    exact ((mem_closure_iff_frequently.1 (dense_compl_singleton (y p.1) p.2)).and_eventually
      h1).mono fun w hw => (hf _ hw.2).2.1 hw.1

end EmbeddedContact
