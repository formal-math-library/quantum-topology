/-
Holomorphic curves in a flow box.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.BoxCurve
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Holomorphic curves in a flow box

In a flow box of the Reeb field the contact form is `dt + l`, where the one-form `l` does not depend
on `t`.  A holomorphic curve in the symplectisation is there a function `W`, the height and the time
`t`, and a holomorphic curve `Q` in the plane for complex structures that depend on the time.

## Main definitions

* `EmbeddedContact.IsFlowBox K Ψ l`: the coordinates `Ψ` are a flow box for the structure `K`.
* `EmbeddedContact.boxField K Ψ`: the complex structures on the plane.

## Main results

* `EmbeddedContact.IsFlowBox.exists_isFlowBoxCurve`: the functions `W` and `Q`.
-/

open Complex Filter Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace EmbeddedContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function is differentiable near the point. -/
theorem eventually_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → E}
    {x : V} (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

section Linear

variable {K : ℝ × E →L[ℝ] ℝ × E} {e : (ℝ × ℂ) ≃L[ℝ] E} {l : ℂ →L[ℝ] ℝ} {j : ℂ →L[ℝ] ℂ}

private theorem mk_eq_add (s t : ℝ) (a : ℂ) :
    ((s, e (t, a)) : ℝ × E) = s • (1, 0) + t • (0, e (1, 0)) + (0, e (0, a)) := by
  refine Prod.ext (by simp) ?_
  simp [← map_smul, ← map_add]

variable (hK : ∀ w, K (K w) = -w) (h1 : K (1, 0) = (0, e (1, 0)))
  (hl : ∀ a, (K (0, e (0, a))).1 = -l a) (hj : ∀ a, (e.symm (K (0, e (0, a))).2).2 = j a)
include hK h1 hl hj

/-- The structure of a symplectisation in a flow box, on the vectors of the plane. -/
theorem apply_plane_eq (a : ℂ) : K (0, e (0, a)) = (-l a, e (-l (j a), j a)) ∧ j (j a) = -a := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, K (0, e (0, a)) = (-l a, e (b, j a)) :=
    ⟨(e.symm (K (0, e (0, a))).2).1, Prod.ext (hl a) (by
      rw [← hj, Prod.mk.eta, e.apply_symm_apply])⟩
  have h2 : K (0, e (1, 0)) = (-1, 0) := by rw [← h1, hK]; simp
  have h3 : K (0, e (0, j a)) = (b, l a • e (1, 0) - e (0, a)) := by
    have h4 : K (-l a, e (b, j a)) = -(0, e (0, a)) := by rw [← hb, hK]
    rw [mk_eq_add, map_add, map_add, map_smul, map_smul, h1, h2] at h4
    rw [eq_sub_of_add_eq' h4]
    exact Prod.ext (by simp) (by simp; abel)
  refine ⟨?_, ?_⟩
  · rw [hb, ← neg_eq_iff_eq_neg.2 ((congrArg Prod.fst h3).symm.trans (hl (j a))), neg_neg]
  · rw [← hj (j a), h3]
    simp

/-- The structure of a symplectisation in a flow box. -/
theorem apply_flowBox_eq (s t : ℝ) (a : ℂ) :
    K (s, e (t, a)) = (-t - l a, e (s - l (j a), j a)) := by
  have h2 : K (0, e (1, 0)) = (-1, 0) := by rw [← h1, hK]; simp
  rw [mk_eq_add, map_add, map_add, map_smul, map_smul, h1, h2, (apply_plane_eq hK h1 hl hj a).1]
  refine Prod.ext (by simp [sub_eq_add_neg]) ?_
  simp [← map_smul, ← map_add, sub_eq_add_neg]

end Linear

/-- The coordinates `Ψ` are a *flow box* for the structure `K` of a symplectisation, in which the
contact form is `dt + l_q (dq)`: the line is turned to the direction of the first coordinate. -/
structure IsFlowBox (K : E → ℝ × E →L[ℝ] ℝ × E) (Ψ : ℝ × ℂ → E) (l : ℂ → ℂ →L[ℝ] ℝ) : Prop where
  contDiffAt_structure : ContDiffAt ℝ ∞ K (Ψ 0)
  apply_apply : ∀ᶠ y in 𝓝 (Ψ 0), ∀ w, K y (K y w) = -w
  contDiffAt : ContDiffAt ℝ ∞ Ψ 0
  isInvertible : (fderiv ℝ Ψ 0).IsInvertible
  contDiffAt_form : ContDiffAt ℝ ∞ l 0
  apply_line : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), K (Ψ p) (1, 0) = (0, fderiv ℝ Ψ p (1, 0))
  apply_plane : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), ∀ a, (K (Ψ p) (0, fderiv ℝ Ψ p (0, a))).1 = -l p.2 a
  apply_zero (a : ℂ) : K (Ψ 0) (0, fderiv ℝ Ψ 0 (0, a)) = (0, fderiv ℝ Ψ 0 (0, I * a))

variable {K : E → ℝ × E →L[ℝ] ℝ × E} {Ψ : ℝ × ℂ → E} {l : ℂ → ℂ →L[ℝ] ℝ} {F : ℂ → ℝ × E}
  {W Q : ℂ → ℂ} {ζ₀ : ℂ}

/-- The complex structures on the plane in a flow box. -/
def boxField (K : E → ℝ × E →L[ℝ] ℝ × E) (Ψ : ℝ × ℂ → E) (p : ℝ × ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ Ψ p).inverse.comp
    ((ContinuousLinearMap.snd ℝ ℝ E).comp ((K (Ψ p)).comp ((ContinuousLinearMap.inr ℝ ℝ E).comp
      ((fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))))))

namespace IsFlowBox

theorem contDiffAt_boxField (h : IsFlowBox K Ψ l) :
    ContDiffAt ℝ ∞ (boxField K Ψ) 0 := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) 0 := h.contDiffAt.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun p => (fderiv ℝ Ψ p).inverse) 0 :=
    h.isInvertible.contDiffAt_map_inverse.comp 0 h1
  exact contDiffAt_const.clm_comp (h2.clm_comp (contDiffAt_const.clm_comp
    ((h.contDiffAt_structure.comp 0 h.contDiffAt).clm_comp
      (contDiffAt_const.clm_comp (h1.clm_comp contDiffAt_const)))))

/-- The structure in a flow box near its centre. -/
theorem eventually_apply_eq (h : IsFlowBox K Ψ l) : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ),
    ∃ e : (ℝ × ℂ) ≃L[ℝ] E, (e : ℝ × ℂ →L[ℝ] E) = fderiv ℝ Ψ p ∧
      (∀ s t a, K (Ψ p) (s, e (t, a)) =
        (-t - l p.2 a, e (s - l p.2 (boxField K Ψ p a), boxField K Ψ p a))) ∧
      ∀ a, boxField K Ψ p (boxField K Ψ p a) = -a := by
  obtain ⟨e₀, he₀⟩ := h.isInvertible
  have h1 : ContinuousAt (fderiv ℝ Ψ) 0 :=
    (h.contDiffAt.fderiv_right (m := ∞) (by simp)).continuousAt
  filter_upwards [h1.eventually (he₀ ▸ e₀.nhds), h.contDiffAt.continuousAt.eventually h.apply_apply,
    h.apply_line, h.apply_plane] with p ⟨e, he⟩ h2 h3 h4
  rw [← he] at h3
  have h5 (a : ℂ) : (K (Ψ p) (0, e (0, a))).1 = -l p.2 a := by
    rw [← h4 a, ← he]
    rfl
  have h6 (a : ℂ) : (e.symm (K (Ψ p) (0, e (0, a))).2).2 = boxField K Ψ p a := by
    rw [boxField, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  exact ⟨e, he, fun s t a => apply_flowBox_eq h2 h3 h5 h6 s t a,
    fun a => (apply_plane_eq h2 h3 h5 h6 a).2⟩

/-- At the centre of a flow box the structure on the plane is the standard one. -/
theorem boxField_zero (h : IsFlowBox K Ψ l) (a : ℂ) : boxField K Ψ 0 a = I * a := by
  obtain ⟨e₀, he₀⟩ := h.isInvertible
  have h1 := h.apply_zero a
  rw [← he₀] at h1
  rw [boxField, ← he₀, ContinuousLinearMap.inverse_equiv]
  change (e₀.symm (K (Ψ 0) (0, e₀ (0, a))).2).2 = I * a
  rw [show K (Ψ 0) (0, e₀ (0, a)) = _ from h1]
  simp

/-- The differential of a curve in a flow box. -/
theorem eventually_fderiv_eq (h : IsFlowBox K Ψ l) (hW : ContDiffAt ℝ ∞ W ζ₀)
    (hQ : ContDiffAt ℝ ∞ Q ζ₀) (h0 : ((W ζ₀).im, Q ζ₀) = 0)
    (hF : ∀ᶠ ζ in 𝓝 ζ₀, F ζ = ((W ζ).re, Ψ ((W ζ).im, Q ζ))) :
    ∀ᶠ ζ in 𝓝 ζ₀, ∀ v, fderiv ℝ F ζ v = ((fderiv ℝ W ζ v).re,
      fderiv ℝ Ψ ((W ζ).im, Q ζ) ((fderiv ℝ W ζ v).im, fderiv ℝ Q ζ v)) := by
  have hp : ContinuousAt (fun ζ => ((W ζ).im, Q ζ)) ζ₀ :=
    (continuous_im.continuousAt.comp hW.continuousAt).prodMk hQ.continuousAt
  filter_upwards [eventually_differentiableAt hW, eventually_differentiableAt hQ,
    hp.eventually (h0 ▸ eventually_differentiableAt h.contDiffAt),
    eventually_eventually_nhds.2 hF] with ζ h1 h2 h3 h4 v
  exact DFunLike.congr_fun (((reCLM.hasFDerivAt.comp ζ h1.hasFDerivAt).prodMk
    (h3.hasFDerivAt.comp ζ ((imCLM.hasFDerivAt.comp ζ h1.hasFDerivAt).prodMk
      h2.hasFDerivAt))).congr_of_eventuallyEq h4).fderiv v

/-- **Holomorphic curves in a flow box.** -/
theorem exists_isFlowBoxCurve (h : IsFlowBox K Ψ l) (hF : ContDiffAt ℝ ∞ F ζ₀)
    (h0 : (F ζ₀).2 = Ψ 0) (hh : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ F ζ 1 + K (F ζ).2 (fderiv ℝ F ζ I) = 0) :
    ∃ W Q, IsFlowBoxCurve (boxField K Ψ) l W Q ζ₀ ∧ ((W ζ₀).im, Q ζ₀) = 0 ∧
      (∀ᶠ ζ in 𝓝 ζ₀, F ζ = ((W ζ).re, Ψ ((W ζ).im, Q ζ))) ∧
      ∃ G : E → ℝ × ℂ, ∀ ζ, ((W ζ).im, Q ζ) = G (F ζ).2 := by
  obtain ⟨e₀, he₀⟩ := h.isInvertible
  have hd : HasFDerivAt Ψ (e₀ : ℝ × ℂ →L[ℝ] E) 0 :=
    he₀ ▸ (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  let G := h.contDiffAt.localInverse hd (by simp)
  have hG : ContDiffAt ℝ ∞ G (F ζ₀).2 := h0 ▸ h.contDiffAt.to_localInverse hd (by simp)
  have hp : ContDiffAt ℝ ∞ (fun ζ => G (F ζ).2) ζ₀ := hG.comp ζ₀ hF.snd
  let W (ζ : ℂ) : ℂ := (F ζ).1 + (G (F ζ).2).1 * I
  let Q (ζ : ℂ) : ℂ := (G (F ζ).2).2
  have hW : ContDiffAt ℝ ∞ W ζ₀ := (ofRealCLM.contDiff.contDiffAt.comp ζ₀ hF.fst).add
    ((ofRealCLM.contDiff.contDiffAt.comp ζ₀ hp.fst).mul contDiffAt_const)
  have hQ : ContDiffAt ℝ ∞ Q ζ₀ := hp.snd
  have hpW (ζ : ℂ) : ((W ζ).im, Q ζ) = G (F ζ).2 := by simp [W, Q]
  have hp0 : ((W ζ₀).im, Q ζ₀) = 0 := by
    rw [hpW, h0]
    exact h.contDiffAt.localInverse_apply_image hd (by simp)
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, F ζ = ((W ζ).re, Ψ ((W ζ).im, Q ζ)) := by
    have h1 : ∀ᶠ y in 𝓝 (F ζ₀).2, Ψ (G y) = y :=
      h0 ▸ (h.contDiffAt.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
    filter_upwards [hF.continuousAt.snd.eventually h1] with ζ hζ
    rw [hpW]
    exact Prod.ext (by simp [W]) hζ.symm
  have heq : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ I = boxField K Ψ ((W ζ).im, Q ζ) (fderiv ℝ Q ζ 1) ∧
      fderiv ℝ W ζ 1 + I * fderiv ℝ W ζ I =
        l (Q ζ) (fderiv ℝ Q ζ I) - I * l (Q ζ) (fderiv ℝ Q ζ 1) := by
    have h1 : ContinuousAt (fun ζ => ((W ζ).im, Q ζ)) ζ₀ := by
      simpa only [hpW] using hp.continuousAt
    filter_upwards [hh, hev, h.eventually_fderiv_eq hW hQ hp0 hev,
      h1.eventually (hp0.symm ▸ h.eventually_apply_eq),
      hF.continuousAt.snd.eventually (h0.symm ▸ h.apply_apply)] with ζ h2 h3 h4 ⟨e, he, h5, _⟩ h6
    have h7 : K (F ζ).2 (fderiv ℝ F ζ 1) = fderiv ℝ F ζ I := by
      rw [eq_neg_of_add_eq_zero_left h2, map_neg, h6, neg_neg]
    rw [h3, h4, h4, ← he] at h7
    obtain ⟨h8, h9⟩ := Prod.mk.inj ((h5 _ _ _).symm.trans h7)
    obtain ⟨h10, h11⟩ := Prod.mk.inj (e.injective h9)
    rw [h11] at h10
    refine ⟨h11.symm, Complex.ext ?_ ?_⟩
    · simp [← h10]
    · simp [← h8, ← add_sub_assoc]
  exact ⟨W, Q, {
    contDiffAt := hW
    contDiffAt_base := hQ
    contDiffAt_field := hp0 ▸ h.contDiffAt_boxField
    contDiffAt_form := (show Q ζ₀ = 0 from congrArg Prod.snd hp0) ▸ h.contDiffAt_form
    apply_apply := hp0 ▸ h.eventually_apply_eq.mono fun p ⟨e, _, _, h1⟩ => h1
    pos := fun a ha => by
      rw [hp0, h.boxField_zero, mul_left_comm, ← normSq_eq_conj_mul_self]
      simpa using normSq_pos.2 ha
    equation_base := heq.mono fun _ h => h.1
    equation := heq.mono fun _ h => h.2 }, hp0, hev, G, hpW⟩

end IsFlowBox

end EmbeddedContact
