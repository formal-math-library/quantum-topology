/-
Coordinates along an immersed holomorphic curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.RiemannSurface.Similarity.Principle

/-!
# Coordinates along a holomorphic curve

Near a point of an immersed holomorphic curve in a space of dimension four there are coordinates,
two complex numbers, in which the curve is given by the vanishing of the second one and the almost
complex structure is the standard one along the curve.  For another holomorphic curve the second
coordinate solves a Cauchy–Riemann inequality, so its zeros have positive orders.

## Main definitions

* `EmbeddedContact.IsNormalMap K Φ b`: the map `Φ` is the inverse of such coordinates.

## Main results

* `EmbeddedContact.exists_isNormalMap`: there are such coordinates.
* `EmbeddedContact.IsNormalMap.eventually_eq_zero_or_hasOrder`: the order of the second coordinate.
-/

open Complex Filter Module Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder hasOrder_sub_pow hasOrder_zero_of_ne)
open CauchyTransform (dbar)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `Φ` is a diffeomorphism near `(b, 0)`, and along `ℂ × {0}` its derivatives are complex
linear for the structure `K`. -/
structure IsNormalMap (K : E → E →L[ℝ] E) (Φ : ℂ × ℂ → E) (b : ℂ) : Prop where
  contDiffAt_structure : ContDiffAt ℝ ∞ K (Φ (b, 0))
  eventually_contDiffAt : ∀ᶠ p in 𝓝 (b, 0), ContDiffAt ℝ ∞ Φ p
  isInvertible : (fderiv ℝ Φ (b, 0)).IsInvertible
  apply_fderiv : ∀ᶠ w in 𝓝 b, ∀ v, K (Φ (w, 0)) (fderiv ℝ Φ (w, 0) v) = fderiv ℝ Φ (w, 0) (I • v)

variable {K : E → E →L[ℝ] E} {b : ℂ}

section

variable {Φ : ℂ × ℂ → E} {a : ℂ} {f : ℂ → E} {F : ℂ → ℂ × ℂ}
  (h : IsNormalMap K Φ b) (hF : ContDiffAt ℝ ∞ F a) (hFa : F a = (b, 0))
  (hfF : ∀ᶠ z in 𝓝 a, f z = Φ (F z))
  (hf : ∀ᶠ z in 𝓝 a, fderiv ℝ f z 1 + K (f z) (fderiv ℝ f z I) = 0)
include h hF hFa hfF hf

/-- The second coordinate of a holomorphic curve solves a Cauchy–Riemann inequality. -/
theorem IsNormalMap.exists_norm_dbar_le :
    ∃ C, ∀ᶠ z in 𝓝 a, ‖dbar (fun z => (F z).2) z‖ ≤ C * ‖(F z).2‖ := by
  -- the structure in the coordinates
  let R : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun p =>
    (fderiv ℝ Φ p).inverse.comp ((K (Φ p)).comp (fderiv ℝ Φ p))
  have hΦ := h.eventually_contDiffAt.self_of_nhds
  have hΦ' : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (b, 0) := hΦ.fderiv_right (by simp)
  have hR : ContDiffAt ℝ 1 R (b, 0) :=
    ((h.isInvertible.contDiffAt_map_inverse.comp (b, 0) hΦ').clm_comp
      ((h.contDiffAt_structure.comp (b, 0) hΦ).clm_comp hΦ')).of_le (by simp)
  obtain ⟨C, t, ht, hLip⟩ := hR.exists_lipschitzOnWith
  obtain ⟨e₀, he₀⟩ := h.isInvertible
  have hinv : ∀ᶠ p in 𝓝 (b, (0 : ℂ)), (fderiv ℝ Φ p).IsInvertible :=
    hΦ'.continuousAt.eventually (he₀ ▸ e₀.nhds)
  have hc : Tendsto F (𝓝 a) (𝓝 (b, 0)) := hFa ▸ hF.continuousAt
  have hc1 : Tendsto (fun z => (F z).1) (𝓝 a) (𝓝 b) := (continuous_fst.tendsto _).comp hc
  have hc0 : Tendsto (fun z => ((F z).1, (0 : ℂ))) (𝓝 a) (𝓝 (b, 0)) :=
    hc1.prodMk_nhds tendsto_const_nhds
  have hFd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ F z :=
    ((hF.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt one_ne_zero
  have hΦd : ∀ᶠ p in 𝓝 (b, (0 : ℂ)), DifferentiableAt ℝ Φ p :=
    h.eventually_contDiffAt.mono fun _ h => h.differentiableAt (by simp)
  have hB : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ F z‖ < ‖fderiv ℝ F a‖ + 1 :=
    (hF.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)
  refine ⟨C * (‖fderiv ℝ F a‖ + 1), ?_⟩
  filter_upwards [hfF.eventually_nhds, hf, hFd, hc.eventually hΦd, hc.eventually hinv,
    hc0.eventually hinv, hc1.eventually h.apply_fderiv, hc.eventually_mem ht,
    hc0.eventually_mem ht, hB] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h11 (v : ℂ) : fderiv ℝ f z v = fderiv ℝ Φ (F z) (fderiv ℝ F z v) :=
    DFunLike.congr_fun ((h4.hasFDerivAt.comp z h3.hasFDerivAt).congr_of_eventuallyEq h1).fderiv v
  have h12 : fderiv ℝ F z 1 + R (F z) (fderiv ℝ F z I) = 0 := by
    apply h5.injective
    rw [map_add, map_zero]
    simp only [R, ContinuousLinearMap.comp_apply]
    rw [h5.self_apply_inverse, ← h11, ← h11, ← h1.self_of_nhds, h2]
  have h13 (v : ℂ × ℂ) : R ((F z).1, 0) v = I • v := by
    simp only [R, ContinuousLinearMap.comp_apply]
    rw [h7, h6.inverse_apply_self]
  have h14 : dbar (fun z => (F z).2) z = ((R ((F z).1, 0) - R (F z)) (fderiv ℝ F z I)).2 := by
    rw [sub_apply, h13, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h12, dbar, fderiv.snd h3,
      add_comm]
    rfl
  rw [h14]
  refine (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have h15 := hLip.norm_sub_le h9 h8
  have h16 : ‖((F z).1, (0 : ℂ)) - F z‖ = ‖(F z).2‖ := by simp [Prod.norm_def]
  rw [h16] at h15
  have h17 : ‖fderiv ℝ F z I‖ ≤ ‖fderiv ℝ F a‖ + 1 := by
    simpa using ((fderiv ℝ F z).le_opNorm I).trans (by simpa using h10.le)
  exact (mul_le_mul h15 h17 (norm_nonneg _) (by positivity)).trans_eq (mul_right_comm _ _ _)

/-- **The order of contact** of two holomorphic curves: the second coordinate of one of them
vanishes near the common point or has a positive order there. -/
theorem IsNormalMap.eventually_eq_zero_or_hasOrder :
    (∀ᶠ z in 𝓝 a, (F z).2 = 0) ∨ ∃ m : ℕ, 0 < m ∧ HasOrder (fun z => (F z).2) a m := by
  obtain ⟨C, hC⟩ := h.exists_norm_dbar_le hF hFa hfF hf
  refine (CauchyTransform.eventually_eq_zero_or_exists_pow
    ((hF.snd.of_le (m := 2) ENat.LEInfty.out).eventually (by simp)) hC).imp_right
      fun ⟨m, q, hq, hqc, hqm⟩ => ⟨m, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    exact hq (by simpa [hFa] using hqm.self_of_nhds.symm)
  · have h1 := (hasOrder_sub_pow a m).mul (hasOrder_zero_of_ne hqc hq)
    rw [add_zero] at h1
    exact h1.congr (eventually_nhdsWithin_of_eventually_nhds hqm)

end

/-- **Coordinates along a holomorphic curve** in a space of dimension four. -/
theorem exists_isNormalMap (hE : finrank ℝ E = 4) {g : ℂ → E} {V : Set ℂ}
    (hK : ∀ᶠ y in 𝓝 (g b), ContDiffAt ℝ ∞ K y) (hK2 : ∀ᶠ y in 𝓝 (g b), ∀ v, K y (K y v) = -v)
    (hg : HolomorphicCurve.IsHolomorphicOn K g V) (hV : V ∈ 𝓝 b) (hd : fderiv ℝ g b ≠ 0) :
    ∃ Φ : ℂ × ℂ → E, IsNormalMap K Φ b ∧ ∀ w, Φ (w, 0) = g w := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hgb : ContDiffAt ℝ ∞ g b := hg.1.contDiffAt hV
  -- a vector outside the tangent plane
  obtain ⟨n, hn⟩ : ∃ n, n ∉ (fderiv ℝ g b).range := by
    by_contra! h
    have h1 : (fderiv ℝ g b).range = ⊤ := eq_top_iff.2 fun n _ => h n
    have h2 := (fderiv ℝ g b).toLinearMap.finrank_range_le
    rw [show (fderiv ℝ g b).toLinearMap.range = ⊤ from h1, finrank_top, hE,
      finrank_real_complex] at h2
    omega
  let L (w : ℂ) : ℂ × ℂ →L[ℝ] E := (fderiv ℝ g w).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    ((reCLM.smulRight n + imCLM.smulRight (K (g w) n)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hL (w a c : ℂ) : L w (a, c) = fderiv ℝ g w a + (c.re • n + c.im • K (g w) n) := rfl
  let Φ (p : ℂ × ℂ) : E := g p.1 + (p.2.re • n + p.2.im • K (g p.1) n)
  have hΦ0 (w : ℂ) : Φ (w, 0) = g w := by simp [Φ]
  have hgw : ∀ᶠ w in 𝓝 b, ContDiffAt ℝ ∞ g w ∧ ContDiffAt ℝ ∞ (fun w => K (g w) n) w := by
    filter_upwards [eventually_mem_nhds_iff.2 hV, hgb.continuousAt.eventually hK] with w h1 h2
    exact ⟨hg.1.contDiffAt h1, (h2.comp w (hg.1.contDiffAt h1)).clm_apply contDiffAt_const⟩
  have hΦ : ∀ᶠ p in 𝓝 (b, (0 : ℂ)), ContDiffAt ℝ ∞ Φ p := by
    filter_upwards [(continuous_fst.tendsto (b, (0 : ℂ))).eventually hgw] with p hp
    exact (hp.1.comp p contDiffAt_fst).add
      (((reCLM.contDiff.comp contDiff_snd).contDiffAt.smul contDiffAt_const).add
        ((imCLM.contDiff.comp contDiff_snd).contDiffAt.smul (hp.2.comp p contDiffAt_fst)))
  have hΦL : ∀ᶠ w in 𝓝 b, fderiv ℝ Φ (w, 0) = L w := by
    filter_upwards [hgw] with w hw
    have h3 := (hw.1.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) (w, (0 : ℂ))
      hasFDerivAt_fst
    have h4 := (hw.2.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) (w, (0 : ℂ))
      hasFDerivAt_fst
    have h5 := (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := (w, 0))
    have h6 := (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := (w, 0))
    refine (h3.add ((h5.smul_const n).add (h6.smul h4))).fderiv.trans ?_
    ext v <;> simp [L]
  have hdg : ∀ᶠ w in 𝓝 b, ∀ a, fderiv ℝ g w (I * a) = K (g w) (fderiv ℝ g w a) := by
    filter_upwards [hV, hgb.continuousAt.eventually hK2] with w h1 h2 a
    exact hg.fderiv_mul_I h1 h2 a
  have hdb := hdg.self_of_nhds
  have hKb := hK2.self_of_nhds
  refine ⟨Φ, ⟨by rw [hΦ0]; exact hK.self_of_nhds, hΦ, ?_, ?_⟩, hΦ0⟩
  · rw [hΦL.self_of_nhds]
    have hi : Function.Injective (L b) := (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨a, c⟩ := v
      rw [hL] at hv
      have h1 (μ a : ℂ) : fderiv ℝ g b (μ * a) =
          μ.re • fderiv ℝ g b a + μ.im • K (g b) (fderiv ℝ g b a) := by
        rw [← hdb, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul, ← mul_assoc, ← add_mul,
          re_add_im]
      have hc : c = 0 := by
        by_contra hc
        have h2 : fderiv ℝ g b (conj c * a) = -(normSq c • n) := by
          rw [h1, conj_re, conj_im, eq_neg_of_add_eq_zero_left hv, normSq_apply]
          simp only [map_add, map_neg, map_smul, hKb]
          module
        refine hn ⟨-((normSq c)⁻¹ • (conj c * a)), ?_⟩
        rw [map_neg]
        refine (congrArg _ ((map_smul (fderiv ℝ g b) _ _).trans (congrArg _ h2))).trans ?_
        rw [smul_neg, neg_neg, inv_smul_smul₀ (normSq_pos.2 hc).ne']
      refine Prod.ext (by_contra fun ha => hd (ContinuousLinearMap.ext fun ζ => ?_)) hc
      have h2 : fderiv ℝ g b a = 0 := by simpa [hc] using hv
      rw [← div_mul_cancel₀ ζ ha, h1, h2]
      simp
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi
      (by simp [hE, finrank_real_complex])).toContinuousLinearEquiv, rfl⟩
  · filter_upwards [hΦL, hdg, hgb.continuousAt.eventually hK2] with w h1 h2 h3 v
    rw [hΦ0, h1]
    obtain ⟨a, c⟩ := v
    rw [Prod.smul_mk, hL, hL, smul_eq_mul, h2]
    simp only [map_add, map_smul, h3, smul_eq_mul, I_mul_re, I_mul_im]
    module

end EmbeddedContact
