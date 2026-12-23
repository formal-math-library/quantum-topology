/-
Moser's isotopy for two-forms whose difference decays exponentially.
-/
import Canon.Lemmas.Analysis.FlowDecay
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Moser's isotopy with exponential decay

Forms of degree two on a finite-dimensional normed space are fields of bilinear maps.  Let `Ω₀`
and `β` be closed, let `α` be a primitive of `β`, and suppose that `e^{-ℓ} Ω₀` is bounded and
uniformly nondegenerate on a set `S`, while `e^{-ℓ} β` and `e^{-ℓ} α` decay as `e^{-ε ℓ}` with all
derivatives.  Where `ℓ` is large the forms `Ω₀ + t β`, `0 ≤ t ≤ 1`, are nondegenerate, the field
`Z_t` with `(Ω₀ + t β) (Z_t, ·) = -α`, cut off outside `S`, decays in the same way, and its flow
carries `Ω₀ + β` back to `Ω₀` along the points of a smaller set.

## Main results

* `MoserDecay.pullback_flow_eq`: Moser's identity along a flow.
* `MoserDecay.exists_field`: the cut-off field.
* `MoserDecay.exists_isotopy`: the isotopy and its bounds.
-/

open Set Filter LipschitzFlow
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 3

namespace MoserDecay

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω₀ β : X → X →L[ℝ] X →L[ℝ] ℝ} {α : X → X →L[ℝ] ℝ}

/-- The derivative of an antisymmetric field of forms is antisymmetric. -/
theorem fderiv_swap {B : X → X →L[ℝ] X →L[ℝ] ℝ} (hB : Differentiable ℝ B)
    (ha : ∀ x a b, B x b a = -B x a b) (x h a b : X) :
    fderiv ℝ B x h b a = -fderiv ℝ B x h a b := by
  have h1 :=
    ((hB x).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const a x)
  have h2 :=
    ((hB x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  simpa using DFunLike.congr_fun (h1.unique ((h2.neg).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ha y a b))) h

/-- In a flow of a field with last component one the last coordinate is time. -/
theorem flow_snd {Z : X × ℝ → X} {Θ : ℝ → X × ℝ → X × ℝ} (h0 : ∀ p, Θ 0 p = p)
    (hΘ : ∀ p, IsSol (fun _ q => (Z q, (1 : ℝ))) fun t => Θ t p) (t : ℝ) (p : X × ℝ) :
    (Θ t p).2 = p.2 + t := by
  have hd : ∀ s, HasDerivAt (fun s => (Θ s p).2 - s) 0 s := fun s => by
    have h := ((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt s (hΘ p s)).sub
      (hasDerivAt_id s)
    simpa [Pi.sub_def] using h
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp [h0] at h
  linarith

/-- **Moser's identity.**  If the field `Z_t` solves `(Ω₀ + t β) (Z_t, ·) = -α` near the orbit of
`x`, with `Ω₀` and `β` closed and `dα = β`, then its time-one map pulls `Ω₀ + β` back to `Ω₀`
at `x`. -/
theorem pullback_flow_eq (hΩ : ContDiff ℝ ∞ Ω₀) (hβ : ContDiff ℝ ∞ β) (hα : ContDiff ℝ ∞ α)
    (hΩa : ∀ x a b, Ω₀ x b a = -Ω₀ x a b) (hβa : ∀ x a b, β x b a = -β x a b)
    (hΩc : ∀ x a b c,
      fderiv ℝ Ω₀ x a b c + fderiv ℝ Ω₀ x b c a + fderiv ℝ Ω₀ x c a b = 0)
    (hβc : ∀ x a b c, fderiv ℝ β x a b c + fderiv ℝ β x b c a + fderiv ℝ β x c a b = 0)
    (hdα : ∀ x a b, fderiv ℝ α x a b - fderiv ℝ α x b a = β x a b)
    {Z : X × ℝ → X} (hZ : ContDiff ℝ ∞ Z) {Θ : ℝ → X × ℝ → X × ℝ}
    (hsm : ContDiff ℝ ∞ fun q : ℝ × (X × ℝ) => Θ q.1 q.2) (h0 : ∀ p, Θ 0 p = p)
    (hΘ : ∀ p, IsSol (fun _ q => (Z q, (1 : ℝ))) fun t => Θ t p) (x : X)
    (hZe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝 (Θ t (x, 0)).1,
      Ω₀ y (Z (y, t)) + t • β y (Z (y, t)) = -α y) (a b : X) :
    (Ω₀ (Θ 1 (x, 0)).1 + β (Θ 1 (x, 0)).1) (fderiv ℝ (fun y => (Θ 1 (y, 0)).1) x a)
      (fderiv ℝ (fun y => (Θ 1 (y, 0)).1) x b) = Ω₀ x a b := by
  set y : ℝ → X := fun t => (Θ t (x, 0)).1 with hy
  have htime : ∀ t, Θ t (x, 0) = (y t, t) := fun t =>
    Prod.ext rfl (by simpa using flow_snd h0 hΘ t (x, 0))
  set D : X → ℝ → X := fun a t => (fderiv ℝ (Θ t) (x, 0) (a, 0)).1 with hD
  have hdiff : ∀ t p, DifferentiableAt ℝ (Θ t) p := fun t p =>
    (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
  -- the derivatives of the flow do not move time
  have hD2 : ∀ a t, fderiv ℝ (Θ t) (x, 0) (a, 0) = (D a t, 0) := fun a t => by
    refine Prod.ext rfl ?_
    have h1 := (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp (x, (0 : ℝ))
      (hdiff t (x, 0)).hasFDerivAt
    have h2 : HasFDerivAt (fun p => (Θ t p).2) (ContinuousLinearMap.snd ℝ X ℝ) (x, (0 : ℝ)) := by
      rw [show (fun p => (Θ t p).2) = fun p : X × ℝ => p.2 + t from funext (flow_snd h0 hΘ t)]
      exact (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.add_const t
    simpa using DFunLike.congr_fun (h1.unique h2) (a, 0)
  have hZd : ∀ t, HasFDerivAt (fun z => Z (z, t))
      ((fderiv ℝ Z (y t, t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) (y t) := fun t =>
    (hZ.differentiable (by simp) (y t, t)).hasFDerivAt.comp (y t)
      (hasFDerivAt_prodMk_left (y t) t)
  have hv : ContDiff ℝ ∞ fun q : X × ℝ => (Z q, (1 : ℝ)) := hZ.prodMk contDiff_const
  have hy' : ∀ t, HasDerivAt y (Z (y t, t)) t := fun t => by
    have h : HasDerivAt y (Z (Θ t (x, 0))) t :=
      (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp_hasDerivAt t (hΘ (x, 0) t)
    rwa [htime t] at h
  have hD' : ∀ a t, HasDerivAt (D a) (fderiv ℝ Z (y t, t) (D a t, 0)) t := fun a t => by
    have h := (FlowDecay.hasDerivAt_fderiv_flow hv hsm hΘ t (x, 0)).clm_apply
      (hasDerivAt_const t (a, (0 : ℝ)))
    have h' := (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp_hasDerivAt t h
    rw [((hZ.differentiable (by simp) (Θ t (x, 0))).hasFDerivAt.prodMk
      (hasFDerivAt_const (1 : ℝ) (Θ t (x, 0)))).fderiv] at h'
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero, hD2,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst'] at h'
    rw [htime t] at h'
    exact h'
  set f : ℝ → ℝ := fun t =>
    Ω₀ (y t) (D a t) (D b t) + t * β (y t) (D a t) (D b t) with hf
  have hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 t := by
    intro t ht
    have hΩd := (hΩ.differentiable (by simp) (y t)).hasFDerivAt
    have hβd := (hβ.differentiable (by simp) (y t)).hasFDerivAt
    have hαd := (hα.differentiable (by simp) (y t)).hasFDerivAt
    have h1 := ((hΩd.comp_hasDerivAt t (hy' t)).clm_apply (hD' a t)).clm_apply (hD' b t)
    have h2 := (hasDerivAt_id t).mul
      (((hβd.comp_hasDerivAt t (hy' t)).clm_apply (hD' a t)).clm_apply (hD' b t))
    refine (h1.add h2).congr_deriv ?_
    -- the equation of the field, differentiated at time `t`
    have hg := ((hΩd.clm_apply (hZd t)).add ((hβd.clm_apply (hZd t)).const_smul t)).add hαd
    have hg0 : HasFDerivAt
        (fun z => Ω₀ z (Z (z, t)) + t • β z (Z (z, t)) + α z) (0 : X →L[ℝ] X →L[ℝ] ℝ) (y t) :=
      (hasFDerivAt_const (0 : X →L[ℝ] ℝ) (y t)).congr_of_eventuallyEq
        ((hZe t ht).mono fun z hz => by simp [hz])
    have hG := hg.unique hg0
    have e1 := DFunLike.congr_fun (DFunLike.congr_fun hG (D a t)) (D b t)
    have e2 := DFunLike.congr_fun (DFunLike.congr_fun hG (D b t)) (D a t)
    have cΩ := hΩc (y t) (Z (y t, t)) (D a t) (D b t)
    have cβ := hβc (y t) (Z (y t, t)) (D a t) (D b t)
    have sΩ := fderiv_swap (hΩ.differentiable (by simp)) hΩa (y t) (D a t) (Z (y t, t)) (D b t)
    have sβ := fderiv_swap (hβ.differentiable (by simp)) hβa (y t) (D a t) (Z (y t, t)) (D b t)
    have aΩ := hΩa (y t) (fderiv ℝ Z (y t, t) (D b t, 0)) (D a t)
    have aβ := hβa (y t) (fderiv ℝ Z (y t, t) (D b t, 0)) (D a t)
    have hd := hdα (y t) (D a t) (D b t)
    simp at e1 e2 ⊢
    linear_combination e1 - e2 + cΩ + t * cβ - sΩ - t * sβ + aΩ + t * aβ - hd
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    (right_mem_Icc.2 zero_le_one)
  have hDf : ∀ a, D a 1 = fderiv ℝ (fun y => (Θ 1 (y, 0)).1) x a := fun a => by
    have h := (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp x
      ((hdiff 1 (x, 0)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (0 : ℝ)))
    rw [show (fun y => (Θ 1 (y, 0)).1) = fun y => (ContinuousLinearMap.fst ℝ X ℝ) (Θ 1 (y, 0))
      from rfl]
    exact (DFunLike.congr_fun h.fderiv a).symm
  have hD0 : ∀ a, D a 0 = a := fun a => by
    simp [hD, show Θ 0 = id from funext h0]
  simpa [hf, hy, h0, hD0, hDf] using hc

variable [FiniteDimensional ℝ X] {ℓ : X →L[ℝ] ℝ} {e : X} {χ : X → ℝ} {S V : Set X} {ε δ : ℝ}

/-- A map into the dual with a lower bound is invertible. -/
theorem isInvertible_of_le_norm {L : X →L[ℝ] X →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ≤ ‖L u‖) : L.IsInvertible := by
  have hinj : Function.Injective (L : X →ₗ[ℝ] X →L[ℝ] ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hu' : L u = 0 := hu
    have := h u
    rw [hu', norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc)
  have hdim : Module.finrank ℝ X = Module.finrank ℝ (X →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := X)).symm.trans
      (LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (X →L[ℝ] ℝ)).finrank_eq
  exact ⟨(LinearMap.linearEquivOfInjective (L : X →ₗ[ℝ] X →L[ℝ] ℝ) hinj
    hdim).toContinuousLinearEquiv, ContinuousLinearMap.ext fun u => rfl⟩

/-- **The field.**  Cut off by `χ` and moved out far along `ℓ`, the solution of
`(Ω₀ + t β) (Z_t, ·) = -α` is smooth, decays with all derivatives and keeps the translation
invariance of the forms. -/
theorem exists_field (hε : 0 < ε) (hΩ : ContDiff ℝ ∞ Ω₀) (hβ : ContDiff ℝ ∞ β)
    (hα : ContDiff ℝ ∞ α) (hχ : ContDiff ℝ ∞ χ) (hΩe : ∀ x, Ω₀ (x + e) = Ω₀ x)
    (hβe : ∀ x, β (x + e) = β x) (hαe : ∀ x, α (x + e) = α x) (hχe : ∀ x, χ (x + e) = χ x)
    (he : ℓ e = 0)
    (hΩb : ∀ N, DerivBoundOn N (fun _ => 1) (fun x => Real.exp (-ℓ x) • Ω₀ x) S)
    (hnd : ∃ c > 0, ∀ x ∈ S, ∀ u, c * ‖u‖ ≤ ‖Real.exp (-ℓ x) • Ω₀ x u‖)
    (hβb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • β x) S)
    (hαb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • α x) S)
    (hχb : ∀ N, DerivBoundOn N (fun _ => 1) χ Set.univ)
    (hχS : ∀ x, 0 < ℓ x → x ∉ S → χ =ᶠ[𝓝 x] 0) :
    ∃ (Z : X × ℝ → X) (s₀ : ℝ), 0 < s₀ ∧ ContDiff ℝ ∞ Z ∧
      (∀ N, DerivBoundOn N (FlowDecay.weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ))) Z univ) ∧
      (∀ p : X × ℝ, Z (p.1 + e, p.2) = Z p) ∧
      ∀ y ∈ S, s₀ ≤ ℓ y → χ y = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        Ω₀ y (Z (y, t)) + t • β y (Z (y, t)) = -α y := by
  obtain ⟨c, hc, hnd⟩ := hnd
  set ex : X → ℝ := fun x => Real.exp (-ℓ x)
  have hex : ContDiff ℝ ∞ ex := ℓ.contDiff.neg.exp
  have hex' : ∀ x, ex (x + e) = ex x := fun x => by simp [ex, he]
  -- a bounded function which is the identity on the times in use
  let bmp : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  set lam : ℝ → ℝ := fun t => bmp t * t
  have hlam : ContDiff ℝ ∞ lam := bmp.contDiff.mul contDiff_id
  have hlamb : ∀ N, DerivBoundOn N (fun _ => 1) lam univ := fun N =>
    .of_hasCompactSupport hlam bmp.hasCompactSupport.mul_right univ
  have hlamid : ∀ t ∈ Icc (0 : ℝ) 1, lam t = t := fun t ht => by
    simp [lam, bmp.one_of_mem_closedBall (show t ∈ Metric.closedBall (0 : ℝ) bmp.rIn by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, bmp]
      constructor <;> linarith [ht.1, ht.2])]
  obtain ⟨L, hL⟩ := (hlamb 0).exists_norm_le
  obtain ⟨C₀, hC₀⟩ := (hΩb 0).exists_norm_le
  obtain ⟨C₁, hC₁0, hC₁⟩ := (hβb 0).exists_le fun x _ => FlowDecay.weight_nonneg ε ℓ x
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 0 (mem_univ 0))
  -- beyond `s₁` the forms are nondegenerate
  obtain ⟨s₁, hs₁, hsmall⟩ : ∃ s₁ : ℝ, 1 ≤ s₁ ∧ L * C₁ * Real.exp (-ε * s₁) ≤ c / 2 := by
    have h : Tendsto (fun s : ℝ => L * C₁ * Real.exp (-ε * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hε))).const_mul (L * C₁)
    exact ((eventually_ge_atTop (1 : ℝ)).and (h.eventually_le_const (half_pos hc))).exists
  set S' : Set (X × ℝ) := {p | p.1 ∈ S ∧ s₁ ≤ ℓ p.1}
  set A : X × ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun p =>
    ex p.1 • Ω₀ p.1 + lam p.2 • ex p.1 • β p.1
  have hA : ContDiff ℝ ∞ A := ((hex.comp contDiff_fst).smul (hΩ.comp contDiff_fst)).add
    ((hlam.comp contDiff_snd).smul ((hex.comp contDiff_fst).smul (hβ.comp contDiff_fst)))
  set T : Set (X →L[ℝ] X →L[ℝ] ℝ) := {M | ‖M‖ ≤ C₀ + c / 2} ∩
    ⋂ u : X, {M | c / 2 * ‖u‖ ≤ ‖M u‖}
  set U : Set (X →L[ℝ] X →L[ℝ] ℝ) := range ((↑) : (X ≃L[ℝ] (X →L[ℝ] ℝ)) → _)
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen
  have hTU : T ⊆ U := fun M hM =>
    isInvertible_of_le_norm (half_pos hc) (mem_iInter.1 hM.2)
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (Metric.isBounded_closedBall (x := 0) (r := C₀ + c / 2) |>.subset
        fun M hM => mem_closedBall_zero_iff.2 hM.1)
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun u => isClosed_le continuous_const
        ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) u).continuous.norm))
  have hAT : MapsTo A S' T := by
    rintro p ⟨hpS, hps⟩
    have hbd : ‖lam p.2 • ex p.1 • β p.1‖ ≤ c / 2 := by
      have h1 : ‖ex p.1 • β p.1‖ ≤ C₁ * FlowDecay.weight ε ℓ p.1 := by
        simpa [norm_iteratedFDeriv_zero] using hC₁ 0 le_rfl p.1 hpS
      have h2 : FlowDecay.weight ε ℓ p.1 ≤ Real.exp (-ε * s₁) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [le_max_left (ℓ p.1) 0]
      rw [norm_smul]
      refine le_trans ?_ hsmall
      rw [mul_assoc L]
      exact mul_le_mul (by simpa using hL p.2 (mem_univ _))
        (h1.trans (mul_le_mul_of_nonneg_left h2 hC₁0)) (norm_nonneg _) hL0
    refine ⟨(norm_add_le _ _).trans (add_le_add ((hC₀ p.1 hpS).trans_eq (mul_one _)) hbd),
      mem_iInter.2 fun u => ?_⟩
    rw [mem_ofPred_eq]
    have h1 : c * ‖u‖ ≤ ‖(ex p.1 • Ω₀ p.1) u‖ := hnd p.1 hpS u
    have h2 := ((lam p.2 • ex p.1 • β p.1).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hbd (norm_nonneg u))
    have h3 := norm_le_norm_add_norm_sub' ((ex p.1 • Ω₀ p.1) u) (A p u)
    have h4 : (ex p.1 • Ω₀ p.1) u - A p u = -((lam p.2 • ex p.1 • β p.1) u) := by simp [A]
    rw [h4, norm_neg] at h3
    linarith
  set O : Set (X × ℝ) := A ⁻¹' U
  have hO : IsOpen O := hU.preimage hA.continuous
  have hSO : S' ⊆ O := fun p hp => hTU (hAT hp)
  -- the cut-off
  set ψ : X → ℝ := fun x => Real.smoothTransition (ℓ x - s₁) * χ x
  have hst : ContDiff ℝ ∞ fun x => Real.smoothTransition (ℓ x - s₁) :=
    Real.smoothTransition.contDiff.comp (ℓ.contDiff.sub contDiff_const)
  have hψ : ContDiff ℝ ∞ ψ := hst.mul hχ
  set Z : X × ℝ → X := fun p => -ψ p.1 • (A p).inverse (ex p.1 • α p.1)
  have hinv : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse U := fun M hM =>
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hM).contDiffWithinAt
  have hAi : ContDiffOn ℝ ∞ (fun p => (A p).inverse) O :=
    hinv.comp hA.contDiffOn fun p hp => hp
  have hZO : ContDiffOn ℝ ∞ Z O := (hψ.neg.comp contDiff_fst).contDiffOn.smul
    (hAi.clm_apply ((hex.smul hα).comp contDiff_fst).contDiffOn)
  have hψ0 : ∀ p : X × ℝ, p ∉ S' → Z =ᶠ[𝓝 p] 0 := by
    intro p hp
    have h0 : ψ =ᶠ[𝓝 p.1] 0 := by
      rcases lt_or_ge (ℓ p.1) s₁ with h | h
      · filter_upwards [(isOpen_lt ℓ.continuous continuous_const).mem_nhds h] with x hx
        simp [ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt hx))]
      · filter_upwards [hχS p.1 (by linarith) fun hS => hp ⟨hS, h⟩] with x hx
        simp [ψ, hx]
    filter_upwards [continuous_fst.continuousAt.eventually h0] with q hq
    simp [Z, hq]
  have hZc : ContDiff ℝ ∞ Z := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ S'
    · exact hZO.contDiffAt (hO.mem_nhds (hSO hp))
    · exact contDiffAt_const.congr_of_eventuallyEq (hψ0 p hp)
  refine ⟨Z, s₁ + 1, by linarith, hZc, fun N => ?_, fun p => ?_, ?_⟩
  · -- the bounds
    set w := FlowDecay.weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ))
    have hw0 : ∀ p ∈ S', 0 ≤ w p := fun p _ => FlowDecay.weight_nonneg _ _ p
    have hw1 : ∀ p ∈ S', w p ≤ 1 * (1 : ℝ) := fun p _ => by
      simpa using FlowDecay.weight_le_one hε.le _ p
    have h1 : ∀ x ∈ (univ : Set X), (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
    have hfst : ∀ M, DerivBoundOn M (fun _ => 1) (fderiv ℝ (Prod.fst : X × ℝ → X)) S' := fun M =>
      DerivBoundOn.fderiv_clm (ContinuousLinearMap.fst ℝ X ℝ) S'
    have hst1 : DerivBoundOn N (fun _ => 1) Real.smoothTransition univ := by
      refine (DerivBoundOn.of_fderiv ⟨1, fun t _ => ?_⟩ (.of_hasCompactSupport
        ((Real.smoothTransition.contDiff (n := ⊤)).fderiv_right (m := ∞) (by simp))
        (HasCompactSupport.intro isCompact_Icc (K := Icc (0 : ℝ) 1) fun t ht => ?_)
          univ)).mono_order N.le_succ
      · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg t), mul_one]
        exact Real.smoothTransition.le_one t
      · rcases not_and_or.1 ht with h | h
        · rw [(show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) from (gt_mem_nhds
            (not_le.1 h)).mono fun s hs => Real.smoothTransition.zero_of_nonpos
              (le_of_lt hs)).fderiv_eq]
          exact (hasFDerivAt_const (0 : ℝ) t).fderiv
        · rw [(show Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) from (lt_mem_nhds
            (not_le.1 h)).mono fun s hs => Real.smoothTransition.one_of_one_le
              (le_of_lt hs)).fderiv_eq]
          exact (hasFDerivAt_const (1 : ℝ) t).fderiv
    have hst2 : DerivBoundOn N (fun _ => 1) (fun x => Real.smoothTransition (ℓ x - s₁)) univ :=
      DerivBoundOn.comp isOpen_univ Subset.rfl isOpen_univ Subset.rfl
        Real.smoothTransition.contDiff.contDiffOn
        (ℓ.contDiff.sub contDiff_const).contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
        (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp) hst1 (by
          rw [show fderiv ℝ (fun x => ℓ x - s₁) = fun _ => ℓ from
            funext fun x => (ℓ.hasFDerivAt.sub_const s₁).fderiv]
          exact DerivBoundOn.const _ _)
    have hψb : DerivBoundOn N (fun _ => 1) ψ univ :=
      (DerivBoundOn.bilinear isOpen_univ Subset.rfl (ContinuousLinearMap.mul ℝ ℝ) hst.contDiffOn
        hχ.contDiffOn h1 h1 hst2 (hχb N)).mono_weight (fun _ _ => by norm_num) (K := 1)
        fun _ _ => by norm_num
    have hψ' : DerivBoundOn N (fun _ => 1) (fun p : X × ℝ => -ψ p.1) S' :=
      DerivBoundOn.clm (E := X × ℝ) hO hSO (-ContinuousLinearMap.id ℝ ℝ)
        (hψ.comp contDiff_fst).contDiffOn
        (DerivBoundOn.comp hO hSO isOpen_univ Subset.rfl hψ.contDiffOn contDiff_fst.contDiffOn
          (mapsTo_univ _ _) (mapsTo_univ _ _) h1 (K := 1) (fun _ _ => by simp) hψb (hfst N))
    have hfS : MapsTo (Prod.fst : X × ℝ → X) S' S := fun p hp => hp.1
    have hΩ' : ∀ M, DerivBoundOn M (fun _ => 1) (fun p : X × ℝ => ex p.1 • Ω₀ p.1) S' := fun M =>
      DerivBoundOn.comp hO hSO isOpen_univ (subset_univ S) (hex.smul hΩ).contDiffOn
        contDiff_fst.contDiffOn (mapsTo_univ _ _) hfS (fun _ _ => zero_le_one) (K := 1)
        (fun _ _ => by simp) (hΩb M) (hfst M)
    have hβ' : ∀ M, DerivBoundOn M w (fun p : X × ℝ => ex p.1 • β p.1) S' := fun M =>
      DerivBoundOn.comp hO hSO isOpen_univ (subset_univ S) (hex.smul hβ).contDiffOn
        contDiff_fst.contDiffOn (mapsTo_univ _ _) hfS (fun y _ => FlowDecay.weight_nonneg ε ℓ y)
        (K := 1) (fun p _ => le_of_eq (one_mul (w p)).symm) (hβb M) (hfst M)
    have hα' : DerivBoundOn N w (fun p : X × ℝ => ex p.1 • α p.1) S' :=
      DerivBoundOn.comp hO hSO isOpen_univ (subset_univ S) (hex.smul hα).contDiffOn
        contDiff_fst.contDiffOn (mapsTo_univ _ _) hfS (fun y _ => FlowDecay.weight_nonneg ε ℓ y)
        (K := 1) (fun p _ => le_of_eq (one_mul (w p)).symm) (hαb N) (hfst N)
    have hlam' : ∀ M, DerivBoundOn M (fun _ => 1) (fun p : X × ℝ => lam p.2) S' := fun M =>
      DerivBoundOn.comp hO hSO isOpen_univ Subset.rfl hlam.contDiffOn contDiff_snd.contDiffOn
        (mapsTo_univ _ _) (mapsTo_univ _ _) (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
        (hlamb M) (DerivBoundOn.fderiv_clm (ContinuousLinearMap.snd ℝ X ℝ) S')
    have hAb : ∀ M, DerivBoundOn M (fun _ => 1) A S' := fun M =>
      DerivBoundOn.add hO hSO ((hex.smul hΩ).comp contDiff_fst).contDiffOn
        ((hlam.comp contDiff_snd).smul ((hex.smul hβ).comp contDiff_fst)).contDiffOn (hΩ' M)
        ((DerivBoundOn.bilinear hO hSO (ContinuousLinearMap.lsmul ℝ ℝ)
          (hlam.comp contDiff_snd).contDiffOn ((hex.smul hβ).comp contDiff_fst).contDiffOn
          (fun _ _ => zero_le_one) hw0 (hlam' M) (hβ' M)).mono_weight
          (fun p hp => mul_nonneg zero_le_one (hw0 p hp)) (K := 1)
          fun p hp => by simpa using hw1 p hp)
    have hAib : DerivBoundOn N (fun _ => 1) (fun p => (A p).inverse) S' :=
      DerivBoundOn.comp hO hSO hU hTU hinv hA.contDiffOn (fun p hp => hp) hAT
        (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
        (DerivBoundOn.of_isCompact hU hinv hTc hTU) (hAb (N + 1)).fderiv
    have hW : DerivBoundOn N w (fun p => (A p).inverse (ex p.1 • α p.1)) S' :=
      (DerivBoundOn.bilinear hO hSO (ContinuousLinearMap.id ℝ ((X →L[ℝ] ℝ) →L[ℝ] X)) hAi
        ((hex.smul hα).comp contDiff_fst).contDiffOn (fun _ _ => zero_le_one) hw0 hAib
        hα').mono_weight (fun p hp => mul_nonneg zero_le_one (hw0 p hp)) (K := 1) fun p _ => le_rfl
    have hZb : DerivBoundOn N w Z S' :=
      (DerivBoundOn.bilinear hO hSO (ContinuousLinearMap.lsmul ℝ ℝ)
        (hψ.neg.comp contDiff_fst).contDiffOn
        (hAi.clm_apply ((hex.smul hα).comp contDiff_fst).contDiffOn)
        (fun _ _ => zero_le_one) hw0 hψ' hW).mono_weight
        (fun p hp => mul_nonneg zero_le_one (hw0 p hp)) (K := 1) fun p _ => le_rfl
    exact hZb.of_eventuallyEq_zero (fun p _ => FlowDecay.weight_nonneg _ _ p)
      fun p _ hp => hψ0 p hp
  · simp only [Z, ψ, A, map_add, he, add_zero, hex', hΩe, hβe, hαe, hχe]
  · intro y hy hys hχ1 t ht
    have hinvA : (A (y, t)).IsInvertible := hSO (show (y, t) ∈ S' from ⟨hy, by linarith⟩)
    have hψ1 : ψ y = 1 := by
      simp [ψ, hχ1, Real.smoothTransition.one_of_one_le (show 1 ≤ ℓ y - s₁ by linarith)]
    have h : A (y, t) (Z (y, t)) = -(ex y • α y) := by
      simp [Z, hψ1, hinvA.self_apply_inverse]
    refine smul_right_injective (X →L[ℝ] ℝ) (Real.exp_ne_zero (-ℓ y)) ?_
    simpa [A, hlamid t ht, ex, smul_add, smul_comm t] using h

/-- **Moser's isotopy with decay.** -/
theorem exists_isotopy (Ω₀ β : X → X →L[ℝ] X →L[ℝ] ℝ) (α : X → X →L[ℝ] ℝ) (ℓ : X →L[ℝ] ℝ)
    (e : X) (χ : X → ℝ) (S V : Set X) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hΩ : ContDiff ℝ ∞ Ω₀) (hβ : ContDiff ℝ ∞ β) (hα : ContDiff ℝ ∞ α) (hχ : ContDiff ℝ ∞ χ)
    (hΩa : ∀ x a b, Ω₀ x b a = -Ω₀ x a b) (hβa : ∀ x a b, β x b a = -β x a b)
    (hΩc : ∀ x a b c,
      fderiv ℝ Ω₀ x a b c + fderiv ℝ Ω₀ x b c a + fderiv ℝ Ω₀ x c a b = 0)
    (hβc : ∀ x a b c, fderiv ℝ β x a b c + fderiv ℝ β x b c a + fderiv ℝ β x c a b = 0)
    (hdα : ∀ x a b, fderiv ℝ α x a b - fderiv ℝ α x b a = β x a b)
    (hΩe : ∀ x, Ω₀ (x + e) = Ω₀ x) (hβe : ∀ x, β (x + e) = β x) (hαe : ∀ x, α (x + e) = α x)
    (hχe : ∀ x, χ (x + e) = χ x) (he : ℓ e = 0)
    (hΩb : ∀ N, DerivBoundOn N (fun _ => 1) (fun x => Real.exp (-ℓ x) • Ω₀ x) S)
    (hnd : ∃ c > 0, ∀ x ∈ S, ∀ u, c * ‖u‖ ≤ ‖Real.exp (-ℓ x) • Ω₀ x u‖)
    (hβb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • β x) S)
    (hαb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Real.exp (-ℓ x) • α x) S)
    (hχb : ∀ N, DerivBoundOn N (fun _ => 1) χ Set.univ)
    (hχS : ∀ x, 0 < ℓ x → x ∉ S → χ =ᶠ[𝓝 x] 0)
    (hχ1 : ∀ x ∈ V, ∀ y, ‖y - x‖ ≤ δ → χ y = 1) :
    ∃ (Φ : ℝ → X → X) (C T : ℝ), ContDiff ℝ ∞ (fun p : ℝ × X => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u x, Φ u (x + e) = Φ u x + e) ∧
      (∀ u, Function.Injective (Φ u)) ∧ (∀ u x, Function.Injective (fderiv ℝ (Φ u) x)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖Φ u x - x‖ ≤ C * FlowDecay.weight ε ℓ x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ N,
        DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => Φ u x - x) univ) ∧
      ∀ x ∈ V, T ≤ ℓ x → ∀ a b, (Ω₀ (Φ 1 x) + β (Φ 1 x)) (fderiv ℝ (Φ 1) x a)
        (fderiv ℝ (Φ 1) x b) = Ω₀ x a b := by
  obtain ⟨Z, s₀, hs₀, hZ, hZb, hZe, hZeq⟩ := exists_field (e := e) hε hΩ hβ hα hχ hΩe hβe hαe
    hχe he hΩb hnd hβb hαb hχb hχS
  set ℓ' := ℓ.comp (ContinuousLinearMap.fst ℝ X ℝ) with hℓ'
  set v : X × ℝ → X × ℝ := fun q => (Z q, 1)
  set c : X × ℝ := (0, 1)
  have hv : ContDiff ℝ ∞ v := hZ.prodMk contDiff_const
  have hvb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ') (fun q => v q - c) univ := fun N => by
    refine (DerivBoundOn.clm isOpen_univ Subset.rfl (ContinuousLinearMap.inl ℝ X ℝ)
      hZ.contDiffOn (hZb N)).congr_eventuallyEq fun q _ => Eventually.of_forall fun r => ?_
    simp [v, c]
  have hℓc : ℓ' c = 0 := by simp [hℓ', c]
  obtain ⟨Θ, hsm, h0, hΘ, hgrp⟩ := FlowDecay.exists_flow hv hε.le hvb
  obtain ⟨C, hC0, hC⟩ := FlowDecay.exists_norm_flow_sub_le hv hε.le hℓc hvb h0 hΘ
  obtain ⟨K, -, hK, -, -⟩ := FlowDecay.exists_lipschitz_bound hv hε.le hvb
  set Φ : ℝ → X → X := fun u x => (Θ u (x, 0)).1
  have hΦ : ∀ u x, Θ u (x, 0) = (Φ u x, u) := fun u x =>
    Prod.ext rfl (by simpa using flow_snd h0 hΘ u (x, 0))
  set G : ℝ → X → X := fun u y => (Θ (-u) (y, u)).1
  have hGΦ : ∀ u x, G u (Φ u x) = x := fun u x => by
    simp only [G, ← hΦ u x, ← hgrp, neg_add_cancel, h0]
  have hΦs : ContDiff ℝ ∞ fun p : ℝ × X => Φ p.1 p.2 :=
    (hsm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u => hΦs.comp (contDiff_const.prodMk contDiff_id)
  have hGu : ∀ u, ContDiff ℝ ∞ (G u) := fun u =>
    (hsm.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).fst
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖Φ u x - x‖ ≤ C * FlowDecay.weight ε ℓ x :=
    fun u hu x => by
      refine le_trans ?_ (hC (x, 0) u hu)
      refine le_trans (le_of_eq ?_) (norm_fst_le _)
      simp [Φ, c]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, ∀ s, T₁ ≤ s → C * Real.exp (-ε * s) < δ := by
    have h : Tendsto (fun s : ℝ => C * Real.exp (-ε * s)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hε))).const_mul C
    exact eventually_atTop.1 (h.eventually_lt_const hδ)
  refine ⟨Φ, C, max T₁ (s₀ + ‖ℓ‖ * δ), hΦs, fun x => by simp [Φ, h0], fun u x => ?_,
    fun u => (show Function.LeftInverse (G u) (Φ u) from hGΦ u).injective, fun u x => ?_, hbd,
    fun u _ N => ?_, fun x hxV hxT a b => ?_⟩
  · -- invariance under the translation
    have hshift : IsSol (fun _ => v) fun t => Θ t (x, 0) + (e, 0) := fun t => by
      have h : v (Θ t (x, 0) + (e, 0)) = v (Θ t (x, 0)) := by
        simp only [v, Prod.mk.injEq, and_true]
        simpa [Prod.add_def] using hZe (Θ t (x, 0))
      simpa [h] using (hΘ (x, 0) t).add_const ((e, 0) : X × ℝ)
    have h := congrFun ((hΘ (x + e, 0)).eq_of_eq (fun _ => hK) hshift (s := 0) (by simp [h0])) u
    simpa [Φ] using congrArg Prod.fst h
  · have h : (fderiv ℝ (G u) (Φ u x)).comp (fderiv ℝ (Φ u) x) = ContinuousLinearMap.id ℝ X := by
      rw [← fderiv_comp x ((hGu u).differentiable (by simp) _) ((hΦu u).differentiable (by simp) _),
        show G u ∘ Φ u = id from funext (hGΦ u), fderiv_id]
    exact Function.LeftInverse.injective (g := fderiv ℝ (G u) (Φ u x)) fun a =>
      DFunLike.congr_fun h a
  · -- the bounds: the time `u` map is the time-one map of `u` times the field
    have hvu : ∀ M, DerivBoundOn M (FlowDecay.weight ε ℓ') (fun q => u • v q - u • c) univ :=
      fun M => (DerivBoundOn.clm isOpen_univ Subset.rfl
        (u • ContinuousLinearMap.id ℝ (X × ℝ)) (hv.sub contDiff_const).contDiffOn
        (hvb M)).congr_eventuallyEq fun q _ => Eventually.of_forall fun r => by
          simp [smul_sub]
    have hsmu : ContDiff ℝ ∞ fun q : ℝ × (X × ℝ) => Θ (u * q.1) q.2 :=
      hsm.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    have hΘu : ∀ q, IsSol (fun _ r => u • v r) fun t => Θ (u * t) q := fun q t => by
      simpa [Function.comp_def] using
        (hΘ q (u * t)).scomp t ((hasDerivAt_id t).const_mul u)
    have h1' := FlowDecay.derivBoundOn_flow_one_sub N (v := fun q => u • v q) (c := u • c)
      (hv.const_smul u) hε.le (by simp [hℓc]) hvu hsmu (fun q => by simp [h0]) hΘu
    simp only [mul_one] at h1'
    have hin : fderiv ℝ (fun x : X => (x, (0 : ℝ))) = fun _ => ContinuousLinearMap.inl ℝ X ℝ :=
      funext fun x => (hasFDerivAt_prodMk_left x (0 : ℝ)).fderiv
    have hd : ContDiff ℝ ∞ fun q : X × ℝ => Θ u q - q - u • c :=
      ((hsm.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_id).sub contDiff_const
    have h1 : DerivBoundOn N (FlowDecay.weight ε ℓ)
        (fun x => Θ u (x, 0) - (x, 0) - u • c) univ :=
      DerivBoundOn.comp isOpen_univ Subset.rfl isOpen_univ Subset.rfl hd.contDiffOn
        (contDiff_id.prodMk contDiff_const).contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
        (fun y _ => FlowDecay.weight_nonneg ε ℓ' y) (K := 1)
        (fun x _ => le_of_eq (one_mul (FlowDecay.weight ε ℓ x)).symm)
        h1' (by rw [hin]; exact DerivBoundOn.const _ _)
    refine (DerivBoundOn.clm isOpen_univ Subset.rfl (ContinuousLinearMap.fst ℝ X ℝ)
      (hd.comp (contDiff_id.prodMk contDiff_const)).contDiffOn h1).congr_eventuallyEq
        fun x _ => Eventually.of_forall fun y => ?_
    simp [Φ, c]
  · refine pullback_flow_eq hΩ hβ hα hΩa hβa hΩc hβc hdα hZ hsm h0 hΘ x (fun t ht => ?_) a b
    have hx0 : 0 ≤ ℓ x := by
      nlinarith [(le_max_right T₁ (s₀ + ‖ℓ‖ * δ)).trans hxT, norm_nonneg ℓ]
    have hnear : ‖(Θ t (x, 0)).1 - x‖ < δ := by
      refine (hbd t ht x).trans_lt ?_
      simpa [FlowDecay.weight, max_eq_left hx0] using hT₁ (ℓ x) ((le_max_left _ _).trans hxT)
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
      hnear] with y hy
    have hy' : ‖y - x‖ ≤ δ := le_of_lt hy
    have hℓy : s₀ ≤ ℓ y := by
      have h := (abs_le.1 ((ℓ.le_opNorm (y - x)).trans
        (mul_le_mul_of_nonneg_left hy' (norm_nonneg ℓ)))).1
      rw [map_sub] at h
      linarith [(le_max_right T₁ (s₀ + ‖ℓ‖ * δ)).trans hxT]
    have hχy := hχ1 x hxV y hy'
    have hyS : y ∈ S := by
      by_contra hyS
      simpa [hχy] using (hχS y (by linarith) hyS).eq_of_nhds
    exact hZeq y hyS hℓy hχy t ht

end MoserDecay
