/-
The normal term of the equation near a closed orbit is symmetric.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Symmetry of the normal term

In coordinates near a closed orbit an invariant almost complex structure turns the direction of the
line to a vector field.  If this field is in the kernel of a closed two-form that is the area form
of the plane along the orbit, then its flow keeps the area to first order, and so the term of order
zero in the equation of the nearby curves is symmetric.

## Main result

* `EmbeddedContact.Ends.inner_normalTerm`: the symmetry.
-/

open Complex Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **The normal term is symmetric** if the field of the structure preserves an area. -/
theorem inner_normalTerm {θ : ℝ} (hK : DifferentiableAt ℝ K (θ, 0))
    (hsq : ∀ᶠ p in 𝓝 (θ, 0), ∀ v, K p (K p v) = -v) (h1 : K (θ, 0) (1, 0, 0) = (0, 1, 0))
    (h2 : ∀ h, K (θ, 0) (0, 0, h) = (0, 0, I * h)) {β : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : DifferentiableAt ℝ β (θ, 0)) (hd : extDeriv β (θ, 0) = 0)
    (hker : ∀ᶠ p in 𝓝 (θ, 0), ∀ v, β p ![(K p (1, 0, 0)).2, v] = 0)
    (harea : ∀ᶠ τ in 𝓝 θ, β (τ, 0) ![(0, 1), (0, I)] = 1) (v w : ℂ) :
    ⟪normalTerm K θ v, w⟫ = ⟪v, normalTerm K θ w⟫ := by
  let D (h : ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ := fderiv ℝ K (θ, 0) (0, h)
  let ζ (h : ℂ) : ℂ := (D h (1, 0, 0)).2.2
  -- the derivative of the field
  have h0 := hK.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℂ) (θ, (0 : ℂ)))
  have h3 (h : ℂ) : normalTerm K θ h = -(I * ζ h) := by
    have h3 := (hK.hasFDerivAt.clm_apply h0).unique ((hasFDerivAt_const (-(1, 0, 0)) _)
      |>.congr_of_eventuallyEq (hsq.mono fun p hp => hp (1, 0, 0)))
    have h4 : K (θ, 0) (D h (1, 0, 0)) + D h (0, 1, 0) = 0 := by
      simpa [h1] using DFunLike.congr_fun h3 (0, h)
    have h5 (u : ℝ × ℝ × ℂ) : (K (θ, 0) u).2.2 = I * u.2.2 := by
      have h5 : K (θ, 0) (0, 1, 0) = -(1, 0, 0) := h1 ▸ hsq.self_of_nhds (1, 0, 0)
      have h6 : u = u.1 • ((1, 0, 0) : ℝ × ℝ × ℂ) + u.2.1 • ((0, 1, 0) : ℝ × ℝ × ℂ) +
          ((0, 0, u.2.2) : ℝ × ℝ × ℂ) := by
        ext <;> simp
      conv_lhs => rw [h6, map_add, map_add, map_smul, map_smul, h1, h2, h5]
      simp
    change (D h (0, 1, 0)).2.2 = _
    rw [eq_neg_of_add_eq_zero_right h4, Prod.snd_neg, Prod.snd_neg, h5]
  -- the coefficients of the form
  have hb (u v : ℝ × ℂ) : DifferentiableAt ℝ (fun p => β p ![u, v]) (θ, 0) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ ![u, v]).differentiableAt.comp _ hβ
  have hr (p : ℝ × ℂ) (v : ℝ × ℂ) : β p ![(K p (1, 0, 0)).2, v] =
      (K p (1, 0, 0)).2.1 * β p ![(1, 0), v] + (K p (1, 0, 0)).2.2.re * β p ![(0, 1), v] +
        (K p (1, 0, 0)).2.2.im * β p ![(0, I), v] := by
    have h (u : ℝ × ℂ) : β p ![u, v] =
        u.1 * β p ![(1, 0), v] + u.2.re * β p ![(0, 1), v] + u.2.im * β p ![(0, I), v] := by
      have h : u = u.1 • ((1, 0) : ℝ × ℂ) + u.2.re • ((0, 1) : ℝ × ℂ) +
          u.2.im • ((0, I) : ℝ × ℂ) := by
        ext <;> simp
      conv_lhs => rw [h]
      simp only [ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
        smul_eq_mul]
    exact h _
  have h4 (h : ℂ) : (ζ h).re = -fderiv ℝ (fun p => β p ![(1, 0), (0, I)]) (θ, 0) (0, h) ∧
      (ζ h).im = fderiv ℝ (fun p => β p ![(1, 0), (0, 1)]) (θ, 0) (0, h) := by
    have h6 := hker.self_of_nhds
    have h7 (v : ℝ × ℂ) := ((((h0.snd.fst.mul (hb (1, 0) v).hasFDerivAt).add
      ((reCLM.hasFDerivAt.comp _ h0.snd.snd).mul (hb (0, 1) v).hasFDerivAt)).add
        ((imCLM.hasFDerivAt.comp _ h0.snd.snd).mul (hb (0, I) v).hasFDerivAt)).congr_of_eventuallyEq
          (f₁ := fun _ => 0) (hker.mono fun p hp => (hp v).symm.trans (hr p v))).unique
            (hasFDerivAt_const 0 _)
    have h8 (v : ℝ × ℂ) : β (θ, 0) ![(1, 0), v] = 0 := by simpa [h1] using h6 v
    have h9 (v : ℝ × ℂ) : β (θ, 0) ![v, v] = 0 :=
      (β (θ, 0)).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
    have h10 : β (θ, 0) ![(0, I), (0, 1)] = -1 := by
      rw [← harea.self_of_nhds]
      exact (congrArg (β (θ, 0)) (funext fun i => by fin_cases i <;> rfl)).trans
        ((β (θ, 0)).toAlternatingMap.map_swap ![(0, 1), (0, I)] (zero_ne_one' (Fin 2)))
    have h11 := DFunLike.congr_fun (h7 (0, I)) (0, h)
    have h12 := DFunLike.congr_fun (h7 (0, 1)) (0, h)
    simp [h1, h8, h9, h10, harea.self_of_nhds] at h11 h12
    exact ⟨eq_neg_of_add_eq_zero_right h11, (add_neg_eq_zero.1 h12).symm⟩
  have h5 : (ζ 1).re + (ζ I).im = 0 := by
    have h5 := extDeriv_apply hβ ![(1, 0), (0, 1), (0, I)]
    rw [hd, Fin.sum_univ_three] at h5
    have h6 : fderiv ℝ (fun p => β p ![(0, 1), (0, I)]) (θ, 0) (1, 0) = 0 := by
      have h6 := (hb (0, 1) (0, I)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))
      exact (h6.congr_of_eventuallyEq (f₁ := fun _ => 1)
        (harea.mono fun τ hτ => hτ.symm)).unique (hasDerivAt_const θ 1)
    have h7 : Fin.removeNth 1 ![((1, 0) : ℝ × ℂ), (0, 1), (0, I)] = ![(1, 0), (0, I)] :=
      funext fun i => by fin_cases i <;> rfl
    have h8 : Fin.removeNth 2 ![((1, 0) : ℝ × ℂ), (0, 1), (0, I)] = ![(1, 0), (0, 1)] :=
      funext fun i => by fin_cases i <;> rfl
    simp [h6, h7, h8] at h5
    rw [(h4 1).1, (h4 I).2]
    exact h5.symm
  have h6 (v : ℂ) : normalTerm K θ v = v.re • normalTerm K θ 1 + v.im • normalTerm K θ I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h6 v, h6 w, h3, h3]
  simp only [Complex.inner, real_smul, map_add, map_mul, map_neg, conj_ofReal, conj_I, add_re,
    mul_re, neg_re, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im, mul_im, neg_im, add_im]
  linear_combination (w.re * v.im - v.re * w.im) * h5

end EmbeddedContact.Ends
