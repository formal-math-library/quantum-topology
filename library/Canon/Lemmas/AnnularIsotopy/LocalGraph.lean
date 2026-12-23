/-
Moving curves are locally graphs.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving curves are locally graphs

A smooth curve in a region of the plane is carried along by smooth maps of the region with injective
derivatives.  Near every point and every time one linear functional is injective on the moved curve.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_forall_injOn_of_contDiffOn`: a family of maps of a convex set
  whose derivative is injective at one point and one time is injective nearby.
* `ComparisonTheorems.AnnularIsotopy.exists_functional_near`: the functional.
-/

open Set Metric Topology
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

section Family

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A family of maps of a convex set whose derivative is injective at one point and one time is
injective near the point at all times near that time. -/
theorem exists_forall_injOn_of_contDiffOn [FiniteDimensional ℝ E] {f : ℝ × E → F} {I : Set ℝ}
    {C : Set E} (hI : Convex ℝ I) (hI' : (interior I).Nonempty) (hC : Convex ℝ C)
    (hC' : (interior C).Nonempty) (hf : ContDiffOn ℝ 1 f (I ×ˢ C)) {t₀ : ℝ} {p₀ : E} (ht₀ : t₀ ∈ I)
    (hp₀ : p₀ ∈ C) {M : E →L[ℝ] F} (hM : HasFDerivWithinAt (fun q => f (t₀, q)) M C p₀)
    (hMi : Function.Injective M) :
    ∃ δ > 0, ∀ t ∈ I, dist t t₀ < δ → InjOn (fun q => f (t, q)) (C ∩ ball p₀ δ) := by
  have hS : UniqueDiffOn ℝ (I ×ˢ C) :=
    (uniqueDiffOn_convex hI hI').prod (uniqueDiffOn_convex hC hC')
  obtain ⟨K, hK, hKM⟩ := (M : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hMi)
  let D : ℝ × E → E →L[ℝ] F := fun z =>
    (fderivWithin ℝ f (I ×ˢ C) z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : ∀ t ∈ I, ∀ q ∈ C, HasFDerivWithinAt (fun q => f (t, q)) (D (t, q)) C q := by
    intro t ht q hq
    have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (I ×ˢ C) (t, q)) (I ×ˢ C) (t, q) :=
      ((hf.differentiableOn one_ne_zero) (t, q) ⟨ht, hq⟩).hasFDerivWithinAt
    exact h1.comp q (hasFDerivAt_prodMk_right t q).hasFDerivWithinAt fun r hr => ⟨ht, hr⟩
  have hM' : M = D (t₀, p₀) := (uniqueDiffOn_convex hC hC' p₀ hp₀).eq hM (hD t₀ ht₀ p₀ hp₀)
  have hDc : ContinuousOn D (I ×ˢ C) := by
    have h1 := hf.continuousOn_fderivWithin hS le_rfl
    exact h1.clm_comp continuousOn_const
  have hKpos : (0 : ℝ) < K := hK
  have h2 := Metric.continuousOn_iff.1 hDc (t₀, p₀) ⟨ht₀, hp₀⟩ ((K : ℝ)⁻¹ / 2) (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := h2
  refine ⟨δ, hδ, fun t ht htδ q hq r hr e => ?_⟩
  have h3 := (hC.inter (convex_ball p₀ δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := M)
    (C := (K : ℝ)⁻¹ / 2) (fun x hx => (hD t ht x hx.1).mono inter_subset_left) (fun x hx => ?_) hq
    hr
  · simp only at e
    rw [e, sub_self, zero_sub, norm_neg] at h3
    have h4 := hKM.le_mul_dist r q
    have h5 : dist (M r) (M q) = ‖M (r - q)‖ := by rw [dist_eq_norm, map_sub]
    have h6 : dist r q ≤ K * ((K : ℝ)⁻¹ / 2 * ‖r - q‖) := by
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hKpos.le)
      exact h5.le.trans h3
    have h7 : K * ((K : ℝ)⁻¹ / 2 * ‖r - q‖) = ‖r - q‖ / 2 := by field_simp
    rw [h7, dist_eq_norm] at h6
    have h8 : ‖r - q‖ ≤ 0 := by linarith
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h8)).symm
  · rw [hM', ← dist_eq_norm]
    refine (hclose (t, x) ⟨ht, hx.1⟩ ?_).le
    exact max_lt htδ hx.2

end Family

/-- The kernel of a non-zero functional on the plane is a line. -/
theorem exists_forall_eq_smul {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ τ : ℂ, τ ≠ 0 ∧ L τ = 0 ∧ ∀ v, L v = 0 → ∃ c : ℝ, v = c • τ := by
  have hv : ∀ v : ℂ, L v = v.re * L 1 + v.im * L Complex.I := by
    intro v
    have h : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    refine (congrArg L h).trans ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨⟨-L Complex.I, L 1⟩, fun h => hL ?_, by rw [hv]; ring, fun v h => ?_⟩
  · have h1 : L 1 = 0 := congrArg Complex.im h
    have h2 : L Complex.I = 0 := by simpa using congrArg Complex.re h
    ext v
    rw [hv, h1, h2]
    simp
  · rw [hv] at h
    by_cases h1 : L 1 = 0
    · have h2 : L Complex.I ≠ 0 := fun h2 => hL (by
        ext v
        rw [hv, h1, h2]
        simp)
      have h3 : v.im = 0 := by
        rw [h1, mul_zero, zero_add] at h
        exact (mul_eq_zero.1 h).resolve_right h2
      refine ⟨-v.re / L Complex.I, ?_⟩
      apply Complex.ext
      · simp [h2]
      · simp [h1, h3]
    · refine ⟨v.im / L 1, ?_⟩
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        field_simp
        linarith
      · simp [h1]

/-- A curve in a convex region, the zeros of a function `g` with non-zero derivative at `p₀`, is
carried along by smooth maps.  Near `p₀` and a time at which the derivative at `p₀` is injective,
one linear functional is injective on the moved curve. -/
theorem exists_functional_near {C : Set ℂ} (hC : Convex ℝ C) (hC' : (interior C).Nonempty)
    {H : ℝ → ℂ → ℂ} (hH : ContDiffOn ℝ 1 (Function.uncurry H) (Icc 0 1 ×ˢ C)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {p₀ : ℂ} (hp₀ : p₀ ∈ C) {M : ℂ →L[ℝ] ℂ}
    (hM : HasFDerivWithinAt (H t₀) M C p₀) (hMi : Function.Injective M) {g : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg' : fderiv ℝ g p₀ ≠ 0) :
    ∃ l : ℂ →L[ℝ] ℝ, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < δ → ∀ q ∈ C ∩ ball p₀ δ,
      ∀ r ∈ C ∩ ball p₀ δ, g q = 0 → g r = 0 → l (H t q) = l (H t r) → q = r := by
  obtain ⟨τ, hτ, hτ0, hτs⟩ := exists_forall_eq_smul hg'
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ)
    (fun h => hτ (hMi (h.trans (map_zero M).symm)) : M τ ≠ 0)
  let f : ℝ × ℂ → ℝ × ℝ := fun z => (g z.2, l (H z.1 z.2))
  have hf : ContDiffOn ℝ 1 f (Icc 0 1 ×ˢ C) :=
    (hg.comp contDiff_snd).contDiffOn.prodMk (l.contDiff.comp_contDiffOn hH)
  have hfM : HasFDerivWithinAt (fun q => f (t₀, q)) ((fderiv ℝ g p₀).prod (l.comp M)) C p₀ :=
    ((hg.differentiable one_ne_zero p₀).hasFDerivAt.hasFDerivWithinAt).prodMk
      (l.hasFDerivAt.comp_hasFDerivWithinAt p₀ hM)
  have hinj : Function.Injective ((fderiv ℝ g p₀).prod (l.comp M)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := hτs v (congrArg Prod.fst hv)
    have h2 : l (M (c • τ)) = 0 := congrArg Prod.snd hv
    rw [map_smul, map_smul, smul_eq_mul] at h2
    rw [(mul_eq_zero.1 h2).resolve_right hl, zero_smul]
  obtain ⟨δ, hδ, h⟩ := exists_forall_injOn_of_contDiffOn (convex_Icc 0 1)
    (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩) hC hC' hf ht₀ hp₀ hfM hinj
  exact ⟨l, δ, hδ, fun t ht htδ q hq r hr hgq hgr e =>
    h t ht htδ hq hr (Prod.ext (hgq.trans hgr.symm) e)⟩

end ComparisonTheorems.AnnularIsotopy
