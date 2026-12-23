/-
Functions with bounded derivatives on narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.EmbeddedContact.Flat.TubeDerivatives

/-!
# Bounds on narrow tubes

We consider families of functions `f δ` on tubes of radius `c * δ` that have a fixed value on the
axis, bounded derivatives, and second derivatives of size `1 / δ`.  Smooth functions of such
families are such families, and so are functions that are cut off at the distance `δ` from the axis.

## Main definition

* `EmbeddedContact.Flat.IsTubeFamily c y f`: these families.

## Main results

* `EmbeddedContact.Flat.IsTubeFamily.comp`: smooth functions of a family.
* `EmbeddedContact.Flat.isTubeFamily_smul`: functions that are cut off near the axis.
* `EmbeddedContact.Flat.isTubeFamily_fderiv_smul`: the derivatives of such functions.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f g : ℝ × ℂ → V} {C C' s s' : ℝ}

/-- The bounds with one radius. -/
theorem hasTubeBounds_singleton (hs : 0 < s) : HasTubeBounds C s {s} f ↔ ∀ p : ℝ × ℂ, ‖p.2‖ < s →
    ContDiffAt ℝ ∞ f p ∧ ‖fderiv ℝ f p‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C * (1 + s⁻¹) := by
  refine forall₂_congr fun p hp => ?_
  rw [Finset.filter_singleton, if_pos (by linarith), Finset.sum_singleton]

/-- The distance from the values on the axis. -/
theorem HasTubeBounds.norm_sub_le {R : Finset ℝ} (h : HasTubeBounds C s R f) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < s) : ‖f p - f (p.1, 0)‖ ≤ C * ‖p.2‖ := by
  have h1 : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ < s} := by
    have h1 : {q : ℝ × ℂ | ‖q.2‖ < s} = (LinearMap.snd ℝ ℝ ℂ) ⁻¹' Metric.ball 0 s := by
      ext q
      simp
    exact h1 ▸ (convex_ball 0 s).linear_preimage _
  have h2 := h1.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun q hq => (h q hq).1.differentiableAt (by simp)) (fun q hq => (h q hq).2.1)
    (x := (p.1, 0)) (y := p) ((norm_zero (E := ℂ)).trans_lt ((norm_nonneg _).trans_lt hp)) hp
  have h3 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  rwa [h3, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h2

/-- The bounds in a narrower tube. -/
theorem HasTubeBounds.mono_singleton (h : HasTubeBounds C s' {s'} f) (hs : 0 < s) (hss : s ≤ s')
    (hC : C ≤ C') : HasTubeBounds C' s {s} f := by
  rw [hasTubeBounds_singleton (hs.trans_le hss)] at h
  refine (hasTubeBounds_singleton hs).2 fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := h p (hp.trans_le hss)
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans (h2.trans hC)
  have hs' : 0 < s' := hs.trans_le hss
  exact ⟨h1, h2.trans hC, h3.trans (by gcongr)⟩

theorem HasTubeBounds.congr {R : Finset ℝ} (h : HasTubeBounds C s R f)
    (heq : ∀ p : ℝ × ℂ, ‖p.2‖ < s → g p = f p) : HasTubeBounds C s R g := fun p hp => by
  have h1 : g =ᶠ[𝓝 p] f := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
      using heq q hq
  rw [h1.fderiv.fderiv_eq, h1.fderiv_eq]
  exact ⟨(h p hp).1.congr_of_eventuallyEq h1, (h p hp).2⟩

/-- The bounds for linear maps of a function. -/
theorem HasTubeBounds.clm_comp {R : Finset ℝ} (h : HasTubeBounds C s R f) {L : V →L[ℝ] W}
    (hL : ‖L‖ ≤ 1) : HasTubeBounds C s R fun p => L (f p) := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := h p hp
  refine ⟨L.contDiff.contDiffAt.comp p h1, ?_, ?_⟩
  · have h4 : fderiv ℝ (fun p => L (f p)) p = L.comp (fderiv ℝ f p) :=
      (L.hasFDerivAt.comp p (h1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h4]
    exact (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans h2)
  · refine (norm_fderiv_fderiv_comp_le (f := L) (L.contDiff.contDiffAt)
      (h1.of_le ENat.LEInfty.out)).trans ?_
    have h4 : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
    have h5 : ‖fderiv ℝ (fderiv ℝ L) (f p)‖ = 0 := by
      rw [h4, fderiv_fun_const]
      exact ContinuousLinearMap.opNorm_zero
    rw [h5, zero_mul, zero_add, L.fderiv]
    exact (mul_le_of_le_one_left (by positivity) hL).trans h3

/-- Continuous functions are small near a zero. -/
theorem eventually_lt_of_eq_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {a : ℝ}
    (ha : 0 < a) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < a :=
  ((hf.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds).eventually_lt_const ha

/-- In the tubes of radius `c δ` the functions `f δ` have bounded derivatives and second derivatives
of size `1 / δ`. On the axis they are equal to `y`. -/
def IsTubeFamily (c : ℝ) (y : V) (f : ℝ → ℝ × ℂ → V) : Prop :=
  ∃ C, ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasTubeBounds C (c * δ) {c * δ} (f δ) ∧ ∀ t, f δ (t, 0) = y

namespace IsTubeFamily

variable {c : ℝ} {y : V} {f : ℝ → ℝ × ℂ → V}

theorem of_eq {y' : V} (h : IsTubeFamily c y f) (e : y = y') : IsTubeFamily c y' f :=
  e ▸ h

theorem congr {g : ℝ → ℝ × ℂ → V} (hf : IsTubeFamily c y f)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ = g δ) : IsTubeFamily c y g := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with δ hδ h
  rwa [← h]

theorem prodMk {y' : W} {g : ℝ → ℝ × ℂ → W} (hc : 0 < c) (hf : IsTubeFamily c y f)
    (hg : IsTubeFamily c y' g) : IsTubeFamily c (y, y') fun δ p => (f δ p, g δ p) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨max C C', ?_⟩
  filter_upwards [hC, hC', self_mem_nhdsWithin] with δ h h' (hδ : 0 < δ)
  have hs : 0 < c * δ := mul_pos hc hδ
  refine ⟨(hasTubeBounds_singleton hs).2 fun p hp => ?_, fun t => Prod.ext (h.2 t) (h'.2 t)⟩
  obtain ⟨h1, h2, h3⟩ := (hasTubeBounds_singleton hs).1 h.1 p hp
  obtain ⟨h1', h2', h3'⟩ := (hasTubeBounds_singleton hs).1 h'.1 p hp
  have hn (i : ℕ) : ‖iteratedFDeriv ℝ i (fun p => (f δ p, g δ p)) p‖ =
      max ‖iteratedFDeriv ℝ i (f δ) p‖ ‖iteratedFDeriv ℝ i (g δ) p‖ := by
    rw [iteratedFDeriv_prodMk (h1.of_le ENat.LEInfty.out) (h1'.of_le ENat.LEInfty.out) le_rfl,
      ContinuousMultilinearMap.opNorm_prod]
  refine ⟨h1.prodMk h1', ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one, hn, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
    exact max_le_max h2 h2'
  · rw [norm_fderiv_fderiv, hn, ← norm_fderiv_fderiv, ← norm_fderiv_fderiv,
      max_mul_of_nonneg _ _ (by positivity)]
    exact max_le_max h3 h3'

/-- Smooth functions of a family. -/
theorem comp {F : V → W} (hc : 0 < c) (hF : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ F x)
    (hf : IsTubeFamily c y f) : IsTubeFamily c (F y) fun δ p => F (f δ p) := by
  obtain ⟨C, hC⟩ := hf
  have h1 := hF.self_of_nhds.fderiv_right (m := ∞) (by simp)
  have h2 := h1.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have h3 := (h1.fderiv_right (m := ∞) (by simp)).continuousAt.norm.eventually_lt_const
    (lt_add_one _)
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (hF.and (h2.and h3))
  set A := ‖fderiv ℝ F y‖ + 1
  set B := ‖fderiv ℝ (fderiv ℝ F) y‖ + 1
  have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * (c * δ) < ε :=
    eventually_lt_of_eq_zero (by fun_prop) (by simp) hε
  refine ⟨A * C + B * C ^ 2, ?_⟩
  filter_upwards [hC, h5, self_mem_nhdsWithin] with δ h h5 (hδ : 0 < δ)
  have hs : 0 < c * δ := mul_pos hc hδ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h.1 (0, 0) (by simpa using hs)).2.1
  refine ⟨(hasTubeBounds_singleton hs).2 fun p hp => ?_, fun t => congrArg F (h.2 t)⟩
  have h6 : dist (f δ p) y < ε := by
    rw [dist_eq_norm, ← h.2 p.1]
    refine (h.1.norm_sub_le hp).trans_lt (h5.trans_le' ?_)
    gcongr
  obtain ⟨h7, h8, h9⟩ := h4 h6
  obtain ⟨h1, h2, h3⟩ := (hasTubeBounds_singleton hs).1 h.1 p hp
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨h7.comp p h1, ?_, ?_⟩
  · have h10 : fderiv ℝ (fun p => F (f δ p)) p = _ :=
      fderiv_comp p (h7.differentiableAt (by simp)) (h1.differentiableAt (by simp))
    rw [h10]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ A * C := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · refine (norm_fderiv_fderiv_comp_le (h7.of_le ENat.LEInfty.out)
      (h1.of_le ENat.LEInfty.out)).trans ?_
    calc _ ≤ B * C ^ 2 * 1 + A * (C * (1 + (c * δ)⁻¹)) := by
          rw [mul_one]
          gcongr
      _ ≤ B * C ^ 2 * (1 + (c * δ)⁻¹) + A * (C * (1 + (c * δ)⁻¹)) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

theorem comp_contDiff {F : V → W} (hc : 0 < c) (hF : ContDiff ℝ ∞ F) (hf : IsTubeFamily c y f) :
    IsTubeFamily c (F y) fun δ p => F (f δ p) :=
  hf.comp hc (.of_forall fun _ => hF.contDiffAt)

theorem add {y' : V} {g : ℝ → ℝ × ℂ → V} (hc : 0 < c) (hf : IsTubeFamily c y f)
    (hg : IsTubeFamily c y' g) : IsTubeFamily c (y + y') fun δ p => f δ p + g δ p :=
  (hf.prodMk hc hg).comp_contDiff hc (F := fun x => x.1 + x.2) contDiff_add

/-- In narrow tubes the values are near that on the axis. -/
theorem eventually {P : V → Prop} (hc : 0 < c) (hf : IsTubeFamily c y f) (hP : ∀ᶠ x in 𝓝 y, P x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ < c * δ → P (f δ p) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 hP
  have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * (c * δ) < ε :=
    eventually_lt_of_eq_zero (by fun_prop) (by simp) hε
  filter_upwards [hC, h5, self_mem_nhdsWithin] with δ h h5 (hδ : 0 < δ) p hp
  have hs : 0 < c * δ := mul_pos hc hδ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h.1 (0, 0) (by simpa using hs)).2.1
  refine h4 ?_
  rw [dist_eq_norm, ← h.2 p.1]
  refine (h.1.norm_sub_le hp).trans_lt (h5.trans_le' ?_)
  gcongr

end IsTubeFamily

variable {T c : ℝ} {k : ℝ × ℂ → V} {θ : ℂ → ℝ}

/-- Functions on narrow tubes given by their derivatives. -/
theorem isTubeFamily_of_norm_iteratedFDeriv_le {f : ℝ → ℝ × ℂ → V} {y : V} (hc : 0 < c)
    (hf : ∀ δ, ContDiff ℝ ∞ (f δ)) (h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, f δ (t, 0) = y) {C₁ C₂ : ℝ}
    (h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ ≤ c * δ → ‖iteratedFDeriv ℝ 1 (f δ) p‖ ≤ C₁)
    (h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ ≤ c * δ →
      ‖iteratedFDeriv ℝ 2 (f δ) p‖ * δ ≤ C₂) : IsTubeFamily c y f := by
  refine ⟨max C₁ (c * C₂), ?_⟩
  filter_upwards [h0, h1, h2, self_mem_nhdsWithin] with δ h0 h1 h2 (hδ : 0 < δ)
  have hs : 0 < c * δ := mul_pos hc hδ
  refine ⟨(hasTubeBounds_singleton hs).2 fun p hp => ⟨(hf δ).contDiffAt, ?_, ?_⟩, h0⟩
  · rw [← norm_iteratedFDeriv_one]
    exact (h1 p hp.le).trans (le_max_left _ _)
  · rw [norm_fderiv_fderiv]
    have h3 := h2 p hp.le
    have h4 : 0 ≤ C₂ := le_trans (by positivity) h3
    calc _ = ‖iteratedFDeriv ℝ 2 (f δ) p‖ * δ * δ⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδ.ne', mul_one]
      _ ≤ C₂ * δ⁻¹ := by gcongr
      _ = c * C₂ * (c * δ)⁻¹ := by field_simp
      _ ≤ max C₁ (c * C₂) * (1 + (c * δ)⁻¹) := by
          gcongr
          · exact le_max_right _ _
          · linarith

theorem eventually_mul_le_one (hc : 0 < c) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 ∧ c * δ ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (inv_pos.2 hc))] with δ hδ
  obtain ⟨h1, h2⟩ := le_min_iff.1 hδ.2
  exact ⟨h1, by rwa [← le_div_iff₀' hc, one_div]⟩

/-- Functions that vanish on the axis, cut off near it. -/
theorem isTubeFamily_smul (hc : 0 < c) (hθ : ContDiff ℝ ∞ θ) (hT : 0 < T) (hk : ContDiff ℝ ∞ k)
    (hp : ∀ t z, k (t + T, z) = k (t, z)) (h0 : ∀ t, k (t, 0) = 0) :
    IsTubeFamily c 0 fun δ q => θ (δ⁻¹ • q.2) • k q := by
  have h1 : ∀ j < 1, ∀ t, iteratedFDeriv ℝ j k (t, 0) = 0 := fun j hj t => by
    rw [Nat.lt_one_iff.1 hj, ← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]
  obtain ⟨C₁, hC₁, h2⟩ := exists_norm_iteratedFDeriv_smul_le hθ hT hk hp h1 c 1
  obtain ⟨C₂, hC₂, h3⟩ := exists_norm_iteratedFDeriv_smul_le hθ hT hk hp h1 c 2
  refine isTubeFamily_of_norm_iteratedFDeriv_le (C₁ := C₁) (C₂ := C₂) hc (fun δ => ?_)
    (.of_forall fun δ t => by rw [h0, smul_zero]) ?_ ?_
  · exact (hθ.comp (by fun_prop)).smul hk
  · filter_upwards [eventually_mul_le_one hc, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) p hp
    have := h2 δ hδ0 hδ.1 hδ.2 p hp
    exact le_of_mul_le_mul_right (by simpa using this) hδ0
  · filter_upwards [eventually_mul_le_one hc, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) p hp
    have := h3 δ hδ0 hδ.1 hδ.2 p hp
    exact le_of_mul_le_mul_right (by simpa [pow_two, mul_assoc] using this) hδ0

/-- The derivatives of functions that vanish on the axis to the second order, cut off near it. -/
theorem isTubeFamily_fderiv_smul (hc : 0 < c) (hθ : ContDiff ℝ ∞ θ) (hT : 0 < T)
    (hk : ContDiff ℝ ∞ k) (hp : ∀ t z, k (t + T, z) = k (t, z)) (h0 : ∀ t, k (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ k (t, 0) = 0) :
    IsTubeFamily c 0 fun δ => fderiv ℝ fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) • k q := by
  have h2 := iteratedFDeriv_eq_zero_of_lt_two h0 h1
  obtain ⟨C₁, hC₁, h3⟩ := exists_norm_iteratedFDeriv_smul_le hθ hT hk hp h2 c 2
  obtain ⟨C₂, hC₂, h4⟩ := exists_norm_iteratedFDeriv_smul_le hθ hT hk hp h2 c 3
  have h5 (δ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) • k q :=
    (hθ.comp (by fun_prop)).smul hk
  refine isTubeFamily_of_norm_iteratedFDeriv_le (C₁ := C₁) (C₂ := C₂) hc
    (fun δ => (h5 δ).fderiv_right (by simp)) (.of_forall fun δ t => ?_) ?_ ?_
  · have h6 : ContDiff ℝ ∞ fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) := hθ.comp (by fun_prop)
    rw [fderiv_fun_smul (h6.differentiable (by simp) _) (hk.differentiable (by simp) _), h0, h1,
      smul_zero, ContinuousLinearMap.smulRight_zero, add_zero]
  · filter_upwards [eventually_mul_le_one hc, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) p hp
    rw [norm_iteratedFDeriv_fderiv]
    exact le_of_mul_le_mul_right (h3 δ hδ0 hδ.1 hδ.2 p hp) (by positivity)
  · filter_upwards [eventually_mul_le_one hc, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) p hp
    rw [norm_iteratedFDeriv_fderiv]
    have := h4 δ hδ0 hδ.1 hδ.2 p hp
    exact le_of_mul_le_mul_right (by simpa [pow_succ, mul_assoc] using this)
      (by positivity : 0 < δ ^ 2)

/-- Functions that do not depend on the tube. -/
theorem isTubeFamily_const {y : V} (hc : 0 < c) (hT : 0 < T) (hk : ContDiff ℝ ∞ k)
    (hp : ∀ t z, k (t + T, z) = k (t, z)) (h0 : ∀ t, k (t, 0) = y) :
    IsTubeFamily c y fun _ => k := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_iteratedFDeriv_le hT hk hp (m := 0) (by simp) 1
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_iteratedFDeriv_le hT hk hp (m := 0) (by simp) 2
  refine isTubeFamily_of_norm_iteratedFDeriv_le (C₁ := C₁) (C₂ := C₂) hc (fun _ => hk)
    (.of_forall fun _ => h0) ?_ ?_
  · filter_upwards [eventually_mul_le_one hc] with δ hδ p hp
    simpa using h1 p.1 p.2 (hp.trans hδ.2)
  · filter_upwards [eventually_mul_le_one hc, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) p hp
    have h3 : ‖iteratedFDeriv ℝ 2 k p‖ ≤ C₂ := by simpa using h2 p.1 p.2 (hp.trans hδ.2)
    exact (mul_le_of_le_one_right (norm_nonneg _) hδ.1).trans h3

/-- Functions with a derivative that vanishes on the axis. -/
theorem IsTubeFamily.of_fderiv {f : ℝ → ℝ × ℂ → V} {y : V} (hc : 0 < c)
    (hf : ∀ δ, ContDiff ℝ ∞ (f δ)) (h0 : ∀ δ t, f δ (t, 0) = y)
    (h : IsTubeFamily c 0 fun δ => fderiv ℝ (f δ)) : IsTubeFamily c y f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_mul_le_one hc, self_mem_nhdsWithin] with δ h hδ (hδ0 : 0 < δ)
  have hs : 0 < c * δ := mul_pos hc hδ0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h.1 (0, 0) (by simpa using hs)).2.1
  refine ⟨(hasTubeBounds_singleton hs).2 fun p hp => ⟨(hf δ).contDiffAt, ?_, ?_⟩, h0 δ⟩
  · have h1 := h.1.norm_sub_le hp
    rw [h.2, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right hC0 (hp.le.trans hδ.2))
  · exact (h.1 p hp).2.1.trans (le_mul_of_one_le_right hC0 (by
      have : 0 ≤ (c * δ)⁻¹ := by positivity
      linarith))

end EmbeddedContact.Flat
