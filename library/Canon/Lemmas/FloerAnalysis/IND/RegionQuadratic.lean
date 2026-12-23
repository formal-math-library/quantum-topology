/-
Normal forms of quadratic forms of the plane and the cut off of the higher terms at a critical
point.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Exact quadratic critical points

A non-degenerate symmetric bilinear form of the plane is, in linear coordinates, a sum of two
squares with signs.  A smooth function with a non-degenerate critical point is changed inside
any small disc about the point, without new critical points, into one that is exactly quadratic
near the point: the higher terms are cut off, and on the disc they are small against the second
derivative.

## Main results

* `FloerAnalysis.RegionIndex.exists_diagonal`: the normal form.
* `FloerAnalysis.RegionIndex.eventually_cutOff`: the cut off.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric
open scoped ContDiff Topology

/-- **Normal form of a non-degenerate symmetric form of the plane.** -/
theorem exists_diagonal {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hsym : ∀ u v, B u v = B v u)
    (hreg : ∀ u, u ≠ 0 → ∃ v, B u v ≠ 0) :
    ∃ (L : ℂ ≃L[ℝ] ℂ) (ε₁ ε₂ : ℝ), ((ε₁, ε₂) = (1, 1) ∨ (ε₁, ε₂) = (-1, -1) ∨ (ε₁, ε₂) = (1, -1)) ∧
      ∀ z, B z z = ε₁ * (L z).re ^ 2 + ε₂ * (L z).im ^ 2 := by
  -- a vector on which the form does not vanish
  obtain ⟨e, he⟩ : ∃ e, B e e ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := hreg 1 one_ne_zero
    apply hv
    have h1 := h ((1 : ℂ) + v)
    simp only [map_add, add_apply] at h1
    linarith [h 1, h v, hsym 1 v]
  -- an orthogonal one
  set f : ℂ := B e e • (Complex.I * e) - B e (Complex.I * e) • e with hf
  have hef : B e f = 0 := by
    simp only [hf, map_sub, map_smul, smul_eq_mul]
    ring
  have he0 : e ≠ 0 := fun h => he (by simp [h])
  have hind : ∀ s t : ℝ, s • e + t • f = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have : ((s - t * B e (Complex.I * e) : ℝ) : ℂ) * e + ((t * B e e : ℝ) : ℂ) * (Complex.I * e) = 0 := by
      rw [← hst, hf]
      simp only [Complex.real_smul]
      push_cast
      ring
    have h2 : (((s - t * B e (Complex.I * e) : ℝ) : ℂ) + ((t * B e e : ℝ) : ℂ) * Complex.I) = 0 := by
      refine ((mul_eq_zero (b := e)).1 ?_).resolve_right he0
      rw [← this]
      ring
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp at hr hi
    have ht : t = 0 := hi.resolve_right he
    exact ⟨by simpa [ht] using hr, ht⟩
  have hspan : ∀ u : ℂ, ∃ s t : ℝ, u = s • e + t • f := by
    set N : ℝ × ℝ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℝ ℝ).smulRight e +
      (LinearMap.snd ℝ ℝ ℝ).smulRight f with hN
    have hinj : Function.Injective N := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨s, t⟩ h
      obtain ⟨h1, h2⟩ := hind s t (by simpa [hN] using h)
      simp [h1, h2]
    intro u
    obtain ⟨⟨s, t⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := N) (by simp [Complex.finrank_real_complex])).1 hinj u
    exact ⟨s, t, by simpa [hN] using h.symm⟩
  have hff : B f f ≠ 0 := by
    intro h0
    have hf0 : f ≠ 0 := fun h => one_ne_zero (hind 0 1 (by simp [h])).2
    obtain ⟨v, hv⟩ := hreg f hf0
    obtain ⟨s, t, rfl⟩ := hspan v
    simp only [map_add, map_smul, smul_eq_mul] at hv
    rw [h0, hsym f e, hef] at hv
    simp at hv
  -- normalise and order
  have scale : ∀ w : ℂ, B w w ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧ (B (c • w) (c • w) = 1 ∨
      B (c • w) (c • w) = -1) := by
    intro w hw
    refine ⟨(Real.sqrt |B w w|)⁻¹, by positivity, ?_⟩
    have hval : B ((Real.sqrt |B w w|)⁻¹ • w) ((Real.sqrt |B w w|)⁻¹ • w) = B w w / |B w w| := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp
      rw [Real.sq_sqrt (abs_nonneg _)]
    rw [hval]
    rcases lt_or_gt_of_ne hw with h | h
    · right; rw [abs_of_neg h, div_neg, div_self hw]
    · left; rw [abs_of_pos h, div_self hw]
  obtain ⟨c₁, hc₁, hB₁⟩ := scale e he
  obtain ⟨c₂, hc₂, hB₂⟩ := scale f hff
  -- coordinates for an orthogonal basis
  have key : ∀ e₁ e₂ : ℂ, (∀ s t : ℝ, s • e₁ + t • e₂ = 0 → s = 0 ∧ t = 0) → B e₁ e₂ = 0 →
      ∃ L : ℂ ≃L[ℝ] ℂ, ∀ z, B z z = B e₁ e₁ * (L z).re ^ 2 + B e₂ e₂ * (L z).im ^ 2 := by
    intro e₁ e₂ hindep horth
    set M : ℂ →ₗ[ℝ] ℂ := Complex.reLm.smulRight e₁ + Complex.imLm.smulRight e₂ with hM
    have hinj : Function.Injective M := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨h1, h2⟩ := hindep z.re z.im (by simpa [hM] using hz)
      exact Complex.ext h1 h2
    set L := (LinearEquiv.ofInjectiveEndo M hinj).symm.toContinuousLinearEquiv with hL
    refine ⟨L, fun z => ?_⟩
    have hz : (L z).re • e₁ + (L z).im • e₂ = z := by
      have h' : M (L z) = z := (LinearEquiv.ofInjectiveEndo M hinj).apply_symm_apply z
      simpa [hM] using h'
    conv_lhs => rw [← hz]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [hsym e₂ e₁, horth]
    ring
  have hindc : ∀ s t : ℝ, s • (c₁ • e) + t • (c₂ • f) = 0 → s = 0 ∧ t = 0 := fun s t h => by
    obtain ⟨h1, h2⟩ := hind (s * c₁) (t * c₂) (by rw [smul_smul, smul_smul] at h; exact h)
    exact ⟨(mul_eq_zero.1 h1).resolve_right hc₁, (mul_eq_zero.1 h2).resolve_right hc₂⟩
  have horthc : B (c₁ • e) (c₂ • f) = 0 := by
    simp only [map_smul, smul_apply, hef, smul_zero]
  obtain ⟨L, hL⟩ := key _ _ hindc horthc
  obtain ⟨L', hL'⟩ := key (c₂ • f) (c₁ • e) (fun s t h => (hindc t s (by rw [add_comm]; exact h)).symm)
    (by rw [hsym]; exact horthc)
  rcases hB₁ with h₁ | h₁ <;> rcases hB₂ with h₂ | h₂
  · exact ⟨L, 1, 1, Or.inl rfl, fun z => by rw [hL, h₁, h₂]⟩
  · exact ⟨L, 1, -1, Or.inr (Or.inr rfl), fun z => by rw [hL, h₁, h₂]⟩
  · exact ⟨L', 1, -1, Or.inr (Or.inr rfl), fun z => by rw [hL', h₁, h₂]⟩
  · exact ⟨L, -1, -1, Or.inr (Or.inl rfl), fun z => by rw [hL, h₁, h₂]⟩

/-- The higher terms of a function at a critical point. -/
def higherTerms (G : ℂ → ℝ) (c z : ℂ) : ℝ :=
  G z - G c - 2⁻¹ * fderiv ℝ (fderiv ℝ G) c (z - c) (z - c)

/-- The arithmetic of a critical point of the cut off function. -/
theorem eq_sub_of_sub_smul_add_smul_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {g q P : X} {b t : ℝ} (h : g - (b • (g - q) + t • P) = 0) :
    q = t • P - (1 - b) • (g - q) := by
  rw [← sub_eq_zero, ← h]
  module

/-- A vector whose image is a sum of two small terms is zero. -/
theorem eq_zero_of_smul_sub_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℂ} {q P D : X} {K M δ r t b : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hδ : δ = 1 / ((K + 1) * (M + 2))) (hr : 0 < r) (hur : ‖u‖ ≤ r) (hlow : ‖u‖ ≤ K * ‖q‖)
    (hq : q = t • P - (1 - b) • D) (ht : |t| ≤ δ * ‖u‖ ^ 2) (hP : ‖P‖ ≤ M * r⁻¹)
    (hD : ‖D‖ ≤ δ * ‖u‖) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : u = 0 := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h1 : ‖u‖ ^ 2 * r⁻¹ ≤ ‖u‖ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr, sq]
    exact mul_le_mul_of_nonneg_left hur (norm_nonneg _)
  have h2 : |t| * ‖P‖ ≤ δ * M * ‖u‖ := by
    calc |t| * ‖P‖ ≤ (δ * ‖u‖ ^ 2) * (M * r⁻¹) :=
          mul_le_mul ht hP (norm_nonneg _) (by positivity)
      _ = δ * M * (‖u‖ ^ 2 * r⁻¹) := by ring
      _ ≤ δ * M * ‖u‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : ‖q‖ ≤ δ * (M + 1) * ‖u‖ := by
    rw [hq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hb1)]
    have h4 : (1 - b) * ‖D‖ ≤ δ * ‖u‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hD
    linarith
  have h5 : K * (δ * (M + 1)) < 1 := by
    rw [hδ, show K * (1 / ((K + 1) * (M + 2)) * (M + 1)) = (K * (M + 1)) / ((K + 1) * (M + 2)) by
      ring, div_lt_one (by positivity)]
    nlinarith
  by_contra hu
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  nlinarith [hlow.trans (mul_le_mul_of_nonneg_left h3 hK), mul_lt_mul_of_pos_right h5 hn]

/-- **The cut off of the higher terms.**  On every small enough disc about a non-degenerate
critical point there is a smooth cut off `β`, one on the half disc and zero off the disc, such that
`G` without `β` times its higher terms has no critical point in the disc but the centre, and
stays positive. -/
theorem eventually_cutOff {G : ℂ → ℝ} {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hcU : c ∈ U)
    (hG : ContDiffOn ℝ ∞ G U) (h1 : fderiv ℝ G c = 0)
    (hreg : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ G) c u v ≠ 0) (hpos : 0 < G c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ β : ℂ → ℝ, ContDiff ℝ ∞ β ∧
      (∀ z, dist z c ≤ r / 2 → β z = 1) ∧ (∀ z, r ≤ dist z c → β z = 0) ∧
      closedBall c r ⊆ U ∧ ∀ z ∈ closedBall c r, 0 < G z - β z * higherTerms G c z ∧
        (z ≠ c → fderiv ℝ (fun w => G w - β w * higherTerms G c w) z ≠ 0) := by
  have hc2 : ContDiffAt ℝ ∞ G c := hG.contDiffAt (hU.mem_nhds hcU)
  set B := fderiv ℝ (fderiv ℝ G) c with hB
  have hsym : ∀ u v, B u v = B v u := fun u v =>
    (hc2.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞))) u v
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra h0
    obtain ⟨v, hv⟩ := hreg u h0
    exact hv (by rw [hu]; rfl)
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith (B : ℂ →ₗ[ℝ] ℂ →L[ℝ] ℝ)
    (LinearMap.ker_eq_bot.2 hinj)
  have hbelow : ∀ u, ‖u‖ ≤ (K : ℝ) * ‖B u‖ := fun u => hanti.le_mul_norm (map_zero _) u
  set β₁ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hβ₁
  obtain ⟨M₀, hM₀⟩ := (β₁.contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support (β₁.hasCompactSupport.fderiv ℝ)
  set M := |M₀| with hMdef
  have hM : ∀ z, ‖fderiv ℝ β₁ z‖ ≤ M := fun z => (hM₀ z).trans (le_abs_self _)
  have hMnn : 0 ≤ M := abs_nonneg _
  set δ : ℝ := 1 / (((K : ℝ) + 1) * (M + 2)) with hδ
  have hδpos : 0 < δ := by positivity
  -- the higher terms and their derivative
  set R := higherTerms G c with hR
  have hderiv : ∀ z ∈ U, HasFDerivAt R (fderiv ℝ G z - B (z - c)) z := by
    intro z hz
    have hGz := ((hG.differentiableOn (by simp)) z hz).differentiableAt (hU.mem_nhds hz)
    have hs : HasFDerivAt (fun w : ℂ => w - c) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const c
    have hq := (B.hasFDerivAt_of_bilinear hs hs).const_mul (2⁻¹ : ℝ)
    refine ((hGz.hasFDerivAt.sub_const (G c)).sub hq).congr_fderiv ?_
    ext v
    simp [map_sub, sub_apply, hsym v z, hsym v c]
    ring
  have hlittle := ((hc2.fderiv_right (m := 1)
    (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero).hasFDerivAt
    |>.isLittleO.def hδpos
  rw [← hB] at hlittle
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hlittle (hU.mem_nhds hcU))
  have hnear : ∀ z ∈ ball c ρ, z ∈ U ∧ ‖fderiv ℝ G z - B (z - c)‖ ≤ δ * ‖z - c‖ := fun z hz => by
    have h := (hρU hz).1
    simp only [mem_ofPred_eq, h1, sub_zero] at h
    exact ⟨(hρU hz).2, h⟩
  set Q : ℝ := δ * 1 + 2⁻¹ * ‖B‖ with hQ
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ ∧ r ≤ 1 ∧ 0 < r ∧ 2 * Q * r ^ 2 < G c := by
    have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), r < ρ ∧ r ≤ 1 ∧ 2 * Q * r ^ 2 < G c := by
      have ha : ∀ᶠ r in 𝓝 (0 : ℝ), r < ρ := Iio_mem_nhds hρ
      have hb : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 := Iic_mem_nhds one_pos
      refine ha.and (hb.and ?_)
      have : Tendsto (fun r : ℝ => 2 * Q * r ^ 2) (𝓝 0) (𝓝 0) := by
        have h := ((continuous_pow 2).const_mul (2 * Q)).tendsto (0 : ℝ)
        simpa using h
      exact this.eventually (Iio_mem_nhds hpos)
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with r hr hr0
    exact ⟨hr.1, hr.2.1, hr0, hr.2.2⟩
  filter_upwards [hsmall] with r ⟨hrρ, hr1, hr0, hrQ⟩
  set β : ℂ → ℝ := fun z => β₁ (r⁻¹ • (z - c)) with hβ
  have hnorm : ∀ z, ‖r⁻¹ • (z - c)‖ = dist z c / r := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, dist_eq_norm]
    ring
  have hball : closedBall c r ⊆ ball c ρ := closedBall_subset_ball hrρ
  refine ⟨β, β₁.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    fun z hz => ?_, fun z hz => ?_, fun z hz => (hnear z (hball hz)).1, fun z hz => ?_⟩
  · refine β₁.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hr0]
    show dist z c ≤ 1 / 2 * r
    linarith
  · refine β₁.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm, le_div_iff₀ hr0]
    show 1 * r ≤ dist z c
    linarith
  have hzU := (hnear z (hball hz)).1
  have hzr : ‖z - c‖ ≤ r := by rw [← dist_eq_norm]; exact hz
  -- the size of the higher terms
  have hRz : |R z| ≤ δ * ‖z - c‖ ^ 2 := by
    have hb : ∀ w ∈ closedBall c ‖z - c‖,
        ‖fderiv ℝ G w - B (w - c)‖ ≤ δ * ‖z - c‖ := fun w hw => by
      have hwc : ‖w - c‖ ≤ ‖z - c‖ := by rw [← dist_eq_norm]; exact hw
      exact ((hnear w (hball ((closedBall_subset_closedBall hzr) hw))).2).trans
        (mul_le_mul_of_nonneg_left hwc hδpos.le)
    have h := (convex_closedBall c ‖z - c‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := R) (fun w hw => (hderiv w (hnear w (hball ((closedBall_subset_closedBall hzr) hw))).1
        ).hasFDerivWithinAt) hb (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm])
    have hRc : R c = 0 := by simp [hR, higherTerms]
    rw [hRc, sub_zero, Real.norm_eq_abs] at h
    linarith
  have hβ01 : 0 ≤ β z ∧ β z ≤ 1 := ⟨β₁.nonneg, β₁.le_one⟩
  refine ⟨?_, fun hzc h0 => ?_⟩
  · have hq : |B (z - c) (z - c)| ≤ ‖B‖ * ‖z - c‖ ^ 2 := by
      have := B.le_opNorm₂ (z - c) (z - c)
      rw [Real.norm_eq_abs] at this
      linarith
    have hval : G z - β z * R z = G c + 2⁻¹ * B (z - c) (z - c) + (1 - β z) * R z := by
      simp only [hR, higherTerms, ← hB]
      ring
    rw [hval]
    have hz2 : ‖z - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzr 2
    have h3 : |(1 - β z) * R z| ≤ δ * ‖z - c‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hβ01.1])).trans hRz
    have h4 : δ * ‖z - c‖ ^ 2 + 2⁻¹ * (‖B‖ * ‖z - c‖ ^ 2) ≤ Q * r ^ 2 := by
      rw [hQ, show δ * ‖z - c‖ ^ 2 + 2⁻¹ * (‖B‖ * ‖z - c‖ ^ 2) =
        (δ * 1 + 2⁻¹ * ‖B‖) * ‖z - c‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hz2 (by positivity)
    have hQ0 : 0 ≤ Q * r ^ 2 := by positivity
    linarith [(abs_le.1 h3).1, (abs_le.1 hq).1]
  · have hs : HasFDerivAt (fun w : ℂ => r⁻¹ • (w - c)) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const c).const_smul r⁻¹
    have hβd : HasFDerivAt β ((fderiv ℝ β₁ (r⁻¹ • (z - c))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
      (((β₁.contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp z hs
    have hGz := ((hG.differentiableOn (by simp)) z hzU).differentiableAt (hU.mem_nhds hzU)
    have hd := hGz.hasFDerivAt.sub (hβd.mul (hderiv z hzU))
    have h0' : fderiv ℝ G z - (β z • (fderiv ℝ G z - B (z - c)) +
        R z • (fderiv ℝ β₁ (r⁻¹ • (z - c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) = 0 :=
      hd.fderiv.symm.trans h0
    set D := fderiv ℝ G z - B (z - c) with hD
    set P := (fderiv ℝ β₁ (r⁻¹ • (z - c))).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) with hP
    have hBz : B (z - c) = R z • P - (1 - β z) • D :=
      eq_sub_of_sub_smul_add_smul_eq_zero h0'
    have hP' : ‖P‖ ≤ M * r⁻¹ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul (hM _) ?_ (norm_nonneg _) hMnn
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    exact sub_ne_zero.2 hzc (eq_zero_of_smul_sub_smul K.coe_nonneg hMnn hδ hr0 hzr (hbelow (z - c))
      hBz hRz hP' (hnear z (hball hz)).2 hβ01.1 hβ01.2)

end RegionIndex

end FloerAnalysis

end
