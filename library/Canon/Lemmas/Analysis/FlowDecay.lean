/-
Flows of fields that tend exponentially to a constant along a conserved coordinate.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.DerivBound
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Flows of fields with exponentially decaying deviation from a constant

Let `ℓ` be a linear form vanishing on a vector `c` and let `v = c + Y`, each derivative of the
smooth field `Y` being bounded by a multiple of the weight `exp (-ε max (ℓ x) 0)`.  Then the
deviation of the time-one map of the flow of `v` from the translation by `c` has the same bounds.

The derivative of the flow in the initial point solves the linearised equation, so it is read off
the flow of a field on pairs of a point and an endomorphism; cut off in the endomorphism, this
field again has the form `c + Y`, and the bounds follow by induction on the order.

## Main results

* `FlowDecay.hasDerivAt_fderiv_flow`: the linearised equation along a smooth flow.
* `FlowDecay.exists_flow`: fields with bounded deviation have smooth flows.
* `FlowDecay.exists_norm_flow_sub_le`: the bound on the deviation up to time one.
* `FlowDecay.derivBoundOn_flow_one_sub`: the bounds on all derivatives at time one.
-/

open Set Filter LipschitzFlow
open scoped ContDiff Topology NNReal

namespace FlowDecay

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight `exp (-ε max (ℓ x) 0)`. -/
noncomputable def weight (ε : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) : ℝ :=
  Real.exp (-ε * max (ℓ x) 0)

theorem weight_nonneg (ε : ℝ) (ℓ : E →L[ℝ] ℝ) (x : E) : 0 ≤ weight ε ℓ x := (Real.exp_pos _).le

theorem weight_le_one {ε : ℝ} (hε : 0 ≤ ε) (ℓ : E →L[ℝ] ℝ) (x : E) : weight ε ℓ x ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [le_max_right (ℓ x) 0])

/-- Moving a point by at most `r` changes the weight by a bounded factor. -/
theorem weight_le_mul {ε : ℝ} (hε : 0 ≤ ε) (ℓ : E →L[ℝ] ℝ) {x y : E} {r : ℝ}
    (h : |ℓ x - ℓ y| ≤ r) : weight ε ℓ x ≤ Real.exp (ε * r) * weight ε ℓ y := by
  rw [weight, weight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := (abs_le.1 h).1
  have h2 : max (ℓ y) 0 ≤ max (ℓ x) 0 + r :=
    max_le (by linarith [le_max_left (ℓ x) 0])
      (by linarith [le_max_right (ℓ x) 0, (abs_nonneg (ℓ x - ℓ y)).trans h])
  nlinarith

/-- The derivative of a smooth flow in the initial point solves the linearised equation. -/
theorem hasDerivAt_fderiv_flow {v : E → E} (hv : ContDiff ℝ ∞ v) {Θ : ℝ → E → E}
    (hsm : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2)
    (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) (t : ℝ) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (Θ s) x)
      ((fderiv ℝ v (Θ t x)).comp (fderiv ℝ (Θ t) x)) t := by
  set P : ℝ × E → E := fun p => Θ p.1 p.2 with hP
  have hd : Differentiable ℝ P := hsm.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ P) :=
    (hsm.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsl : ∀ s y, HasFDerivAt (Θ s)
      ((fderiv ℝ P (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := fun s y =>
    (hd (s, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  have htime : ∀ s y, fderiv ℝ P (s, y) (1, 0) = v (Θ s y) := fun s y => by
    have h := (hd (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact h.unique (hΘ y s)
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ P (s, x))
      (fderiv ℝ (fderiv ℝ P) (t, x) (1, 0)) t :=
    (hd' (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 : HasDerivAt (fun s : ℝ => (fderiv ℝ P (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ P) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    simpa using h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
  rw [show (fun s => fderiv ℝ (Θ s) x) = fun s : ℝ =>
    (fderiv ℝ P (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) from funext fun s => (hsl s x).fderiv]
  refine h2.congr_deriv ?_
  ext h
  have hsym : fderiv ℝ (fderiv ℝ P) (t, x) (1, 0) (0, h) =
      fderiv ℝ (fderiv ℝ P) (t, x) (0, h) (1, 0) :=
    (hsm.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)).eq
      (1, 0) (0, h)
  have h3 : HasFDerivAt (fun y => fderiv ℝ P (t, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
        ((fderiv ℝ (fderiv ℝ P) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
      ((hd' (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have h4 := DFunLike.congr_fun (h3.unique (((hv.differentiable (by simp) _).hasFDerivAt.comp x
    (hsl t x)).congr_of_eventuallyEq (Eventually.of_forall fun y => htime t y))) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hsym]
  rw [(hsl t x).fderiv]
  simpa using h4

variable {v : E → E} {c : E} {ℓ : E →L[ℝ] ℝ} {ε : ℝ}

/-- A field with bounded deviation from a constant is bounded and Lipschitz. -/
theorem exists_lipschitz_bound (hv : ContDiff ℝ ∞ v) (hε : 0 ≤ ε)
    (hb : ∀ N, DerivBoundOn N (weight ε ℓ) (fun x => v x - c) univ) :
    ∃ K C : ℝ≥0, LipschitzWith K v ∧ (∀ x, ‖v x‖ ≤ C) ∧
      ∀ x, ‖v x - c‖ ≤ C * weight ε ℓ x := by
  obtain ⟨C, hC0, hC⟩ := (hb 1).exists_le fun x _ => weight_nonneg ε ℓ x
  have h0 : ∀ x, ‖v x - c‖ ≤ C * weight ε ℓ x := fun x => by
    simpa [norm_iteratedFDeriv_zero] using hC 0 zero_le_one x (mem_univ x)
  refine ⟨⟨C, hC0⟩, ⟨C + ‖c‖, by positivity⟩,
    lipschitzWith_of_nnnorm_fderiv_le (hv.differentiable (by simp)) fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have h := hC 1 le_rfl x (mem_univ x)
    rw [norm_iteratedFDeriv_one, fderiv_sub_const] at h
    exact NNReal.coe_le_coe.1 (h.trans (mul_le_of_le_one_right hC0 (weight_le_one hε ℓ x)))
  · have h := (h0 x).trans (mul_le_of_le_one_right hC0 (weight_le_one hε ℓ x))
    have := norm_le_norm_add_norm_sub' (v x) c
    show ‖v x‖ ≤ C + ‖c‖
    linarith
  · exact (h0 x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg c))
      (weight_nonneg ε ℓ x))

/-- Such a field has a smooth flow. -/
theorem exists_flow [FiniteDimensional ℝ E] (hv : ContDiff ℝ ∞ v) (hε : 0 ≤ ε)
    (hb : ∀ N, DerivBoundOn N (weight ε ℓ) (fun x => v x - c) univ) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ x, IsSol (fun _ => v) fun t => Θ t x) ∧ ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := by
  obtain ⟨K, C, hK, hC, -⟩ := exists_lipschitz_bound hv hε hb
  obtain ⟨Θ, h1, h2, h3, h4⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hv hK hC
  exact ⟨Θ, h1, h2, fun x t => h3 t x, h4⟩

/-- Up to time one the flow differs from the translation by a multiple of the weight. -/
theorem exists_norm_flow_sub_le (hv : ContDiff ℝ ∞ v) (hε : 0 ≤ ε) (hℓc : ℓ c = 0)
    (hb : ∀ N, DerivBoundOn N (weight ε ℓ) (fun x => v x - c) univ) {Θ : ℝ → E → E}
    (h0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ‖Θ t x - x - t • c‖ ≤ C * weight ε ℓ x := by
  obtain ⟨K, C, -, -, hC⟩ := exists_lipschitz_bound hv hε hb
  refine ⟨C * Real.exp (ε * (‖ℓ‖ * C)), by positivity, fun x => ?_⟩
  set g : ℝ → E := fun t => Θ t x - x - t • c with hg
  have hd : ∀ t, HasDerivAt g (v (Θ t x) - c) t := fun t => by
    simpa [hg, Pi.sub_def] using ((hΘ x t).sub_const x).sub ((hasDerivAt_id t).smul_const c)
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hmv : ∀ r : ℝ, 0 ≤ r → (∀ s ∈ Ico (0 : ℝ) 1, ‖v (Θ s x) - c‖ ≤ r) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ r := by
    intro r hr h t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt)
      h t ht
    rw [hg0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_of_le_one_right hr ht.2)
  have hC1 : ∀ s ∈ Ico (0 : ℝ) 1, ‖v (Θ s x) - c‖ ≤ C := fun s _ =>
    (hC _).trans (mul_le_of_le_one_right C.coe_nonneg (weight_le_one hε ℓ _))
  refine hmv _ (mul_nonneg (by positivity) (weight_nonneg ε ℓ x)) fun s hs => (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (weight_le_mul hε ℓ ?_) C.coe_nonneg
  have h1 : ℓ (Θ s x) - ℓ x = ℓ (g s) := by simp [hg, hℓc]
  rw [h1, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hmv C C.coe_nonneg hC1 s (Ico_subset_Icc_self hs))
      (norm_nonneg _))

/-- The derivatives of the flow up to time one are bounded by `exp K`. -/
theorem norm_fderiv_flow_le {K : ℝ≥0} (hK : LipschitzWith K v) (hv : ContDiff ℝ ∞ v)
    {Θ : ℝ → E → E} (hsm : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) (x : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (Θ t) x‖ ≤ Real.exp K := by
  have hder := fun s => hasDerivAt_fderiv_flow hv hsm hΘ s x
  have h1 : ‖fderiv ℝ (Θ 0) x‖ ≤ 1 := by
    rw [show Θ 0 = id from funext h0, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (continuous_iff_continuousAt.2 fun s => (hder s).continuousAt).continuousOn
    (fun s _ => (hder s).hasDerivWithinAt) h1 (K := K) (ε := 0) (fun s _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0, one_mul, sub_zero] at h
  exact h.trans (Real.exp_le_exp.2 (mul_le_of_le_one_right K.coe_nonneg ht.2))

/-- The field on pairs of a point and an endomorphism given by the linearised equation, cut off
in the endomorphism, deviates from a constant as the original field does. -/
theorem derivBoundOn_prolonged (hv : ContDiff ℝ ∞ v)
    (hb : ∀ N, DerivBoundOn N (weight ε ℓ) (fun x => v x - c) univ)
    {ρ : (E →L[ℝ] E) → E →L[ℝ] E} (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ) (M : ℕ) :
    DerivBoundOn M (weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))))
      (fun p : E × (E →L[ℝ] E) => (v p.1, (fderiv ℝ v p.1).comp (ρ p.2)) - (c, 0)) univ := by
  set w' := weight ε (ℓ.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) with hw'
  have hw0 : ∀ p ∈ (univ : Set (E × (E →L[ℝ] E))), (0 : ℝ) ≤ w' p := fun p _ =>
    weight_nonneg _ _ p
  have hwp : ∀ p ∈ (univ : Set (E × (E →L[ℝ] E))), weight ε ℓ p.1 ≤ 1 * w' p := fun p _ =>
    le_of_eq (one_mul (w' p)).symm
  have hfst : DerivBoundOn M (fun _ => 1)
      (fderiv ℝ (Prod.fst : E × (E →L[ℝ] E) → E)) univ :=
    DerivBoundOn.fderiv_clm (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)) univ
  have hsnd : DerivBoundOn M (fun _ => 1)
      (fderiv ℝ (Prod.snd : E × (E →L[ℝ] E) → E →L[ℝ] E)) univ :=
    DerivBoundOn.fderiv_clm (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)) univ
  have hY : ContDiff ℝ ∞ fun x => v x - c := hv.sub contDiff_const
  have hD : ContDiff ℝ ∞ (fderiv ℝ fun x => v x - c) := hY.fderiv_right (by simp)
  have h1 : DerivBoundOn M w' (fun p => v p.1 - c) univ :=
    DerivBoundOn.comp (v := weight ε ℓ) isOpen_univ Subset.rfl isOpen_univ Subset.rfl
      hY.contDiffOn contDiff_fst.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun y _ => weight_nonneg ε ℓ y) hwp (hb M) hfst
  have h2 : DerivBoundOn M w' (fun p => fderiv ℝ (fun x => v x - c) p.1) univ :=
    DerivBoundOn.comp (v := weight ε ℓ) isOpen_univ Subset.rfl isOpen_univ Subset.rfl
      hD.contDiffOn contDiff_fst.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun y _ => weight_nonneg ε ℓ y) hwp (hb (M + 1)).fderiv hfst
  have h3 : DerivBoundOn M (fun _ => 1) (fun p : E × (E →L[ℝ] E) => ρ p.2) univ :=
    DerivBoundOn.comp (v := fun _ => 1) isOpen_univ Subset.rfl isOpen_univ Subset.rfl
      hρ.contDiffOn contDiff_snd.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
      (DerivBoundOn.of_hasCompactSupport hρ hρs univ) hsnd
  have hY' : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] E) => fderiv ℝ (fun x => v x - c) p.1 :=
    hD.comp contDiff_fst
  have h4 : DerivBoundOn M w'
      (fun p : E × (E →L[ℝ] E) => (fderiv ℝ (fun x => v x - c) p.1).comp (ρ p.2)) univ :=
    (DerivBoundOn.bilinear isOpen_univ Subset.rfl (ContinuousLinearMap.compL ℝ E E E)
      hY'.contDiffOn (hρ.comp contDiff_snd).contDiffOn hw0 (fun _ _ => zero_le_one) h2
      h3).mono_weight (fun p hp => mul_nonneg (hw0 p hp) zero_le_one) (K := 1)
      fun p _ => le_of_eq (mul_comm _ _)
  have hc1 : ContDiff ℝ ∞ fun p : E × (E →L[ℝ] E) => v p.1 - c := hY.comp contDiff_fst
  have hc2 : ContDiff ℝ ∞
      fun p : E × (E →L[ℝ] E) => (fderiv ℝ (fun x => v x - c) p.1).comp (ρ p.2) :=
    hY'.clm_comp (hρ.comp contDiff_snd)
  have h5 := DerivBoundOn.clm isOpen_univ Subset.rfl
    (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)) hc1.contDiffOn h1
  have h6 := DerivBoundOn.clm isOpen_univ Subset.rfl
    (ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)) hc2.contDiffOn h4
  refine (DerivBoundOn.add isOpen_univ Subset.rfl
    ((ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)).contDiff.comp hc1).contDiffOn
    ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] E)).contDiff.comp hc2).contDiffOn
    h5 h6).congr_eventuallyEq fun p _ => Eventually.of_forall fun q => ?_
  simp [fderiv_sub_const]

/-- **All derivatives of the time-one map.**  The deviation of the time-one map from the
translation by `c` has the bounds of the deviation of the field from `c`. -/
theorem derivBoundOn_flow_one_sub (N : ℕ) : ∀ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : E → E} {c : E} {ℓ : E →L[ℝ] ℝ} {ε : ℝ},
    ContDiff ℝ ∞ v → 0 ≤ ε → ℓ c = 0 →
    (∀ M, DerivBoundOn M (weight ε ℓ) (fun x => v x - c) univ) →
    ∀ {Θ : ℝ → E → E}, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) → (∀ x, Θ 0 x = x) →
      (∀ x, IsSol (fun _ => v) fun t => Θ t x) →
      DerivBoundOn N (weight ε ℓ) (fun x => Θ 1 x - x - c) univ := by
  induction N with
  | zero =>
    intro E _ _ _ v c ℓ ε hv hε hℓc hb Θ _ h0 hΘ
    obtain ⟨C, -, hC⟩ := exists_norm_flow_sub_le hv hε hℓc hb h0 hΘ
    exact .of_norm_le ⟨C, fun x _ => by simpa using hC x 1 (right_mem_Icc.2 zero_le_one)⟩
  | succ N ih =>
    intro E _ _ _ v c ℓ ε hv hε hℓc hb Θ hsm h0 hΘ
    obtain ⟨K, _, hK, -, -⟩ := exists_lipschitz_bound hv hε hb
    let χ : ContDiffBump (0 : E →L[ℝ] E) :=
      ⟨Real.exp K, Real.exp K + 1, Real.exp_pos _, lt_add_one _⟩
    -- the endomorphism, cut off outside the values of the derivatives of the flow
    set ρ : (E →L[ℝ] E) → E →L[ℝ] E := fun B => χ B • B with hρ
    have hρc : ContDiff ℝ ∞ ρ := χ.contDiff.smul contDiff_id
    have hρs : HasCompactSupport ρ := χ.hasCompactSupport.smul_right
    -- the prolonged field
    set W : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun p =>
      (v p.1, (fderiv ℝ v p.1).comp (ρ p.2)) with hW
    have hWc : ContDiff ℝ ∞ W := (hv.comp contDiff_fst).prodMk
      (((hv.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp (hρc.comp contDiff_snd))
    set ℓ' : E × (E →L[ℝ] E) →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.fst ℝ E _) with hℓ'
    have hY : ContDiff ℝ ∞ fun x => v x - c := hv.sub contDiff_const
    have hWb : ∀ M, DerivBoundOn M (weight ε ℓ') (fun p => W p - (c, 0)) univ :=
      fun M => derivBoundOn_prolonged hv hb hρc hρs M
    have hℓc' : ℓ' (c, 0) = 0 := by simp [hℓ', hℓc]
    obtain ⟨Ψ, hΨsm, hΨ0, hΨ, -⟩ := exists_flow hWc hε hWb
    obtain ⟨K', _, hK', -, -⟩ := exists_lipschitz_bound hWc hε hWb
    -- it carries the derivative of the flow
    have hder : ∀ x, fderiv ℝ (Θ 1) x = (Ψ 1 (x, ContinuousLinearMap.id ℝ E)).2 := by
      intro x
      have hsol : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => (Θ s x, fderiv ℝ (Θ s) x))
          (W (Θ s x, fderiv ℝ (Θ s) x)) s := fun s hs => by
        have h1 : ρ (fderiv ℝ (Θ s) x) = fderiv ℝ (Θ s) x := by
          rw [hρ]
          simp [χ.one_of_mem_closedBall
            (show fderiv ℝ (Θ s) x ∈ Metric.closedBall 0 χ.rIn by
              simpa using norm_fderiv_flow_le hK hv hsm h0 hΘ x hs)]
        simp only [hW, h1]
        exact (hΘ x s).prodMk (hasDerivAt_fderiv_flow hv hsm hΘ s x)
      have huniq := ODE_solution_unique (v := fun _ => W) (a := 0) (b := 1) (fun _ => hK')
        (f := fun s => (Θ s x, fderiv ℝ (Θ s) x))
        (g := fun s => Ψ s (x, ContinuousLinearMap.id ℝ E))
        (fun s hs => (hsol s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hsol s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s _ => (hΨ _ s).continuousAt.continuousWithinAt)
        (fun s _ => (hΨ _ s).hasDerivWithinAt)
        (by simp [h0, hΨ0, show Θ 0 = id from funext h0, fderiv_id])
        (right_mem_Icc.2 zero_le_one)
      exact congrArg Prod.snd huniq
    obtain ⟨C, -, hC⟩ := exists_norm_flow_sub_le hv hε hℓc hb h0 hΘ
    refine .of_fderiv ⟨C, fun x _ => by simpa using hC x 1 (right_mem_Icc.2 zero_le_one)⟩ ?_
    set ι : E → E × (E →L[ℝ] E) := fun x => (x, ContinuousLinearMap.id ℝ E)
    have hιd : fderiv ℝ ι = fun _ => ContinuousLinearMap.inl ℝ E (E →L[ℝ] E) :=
      funext fun x => (hasFDerivAt_prodMk_left x (ContinuousLinearMap.id ℝ E)).fderiv
    have hΨ1 : ContDiff ℝ ∞ fun p => Ψ 1 p - p - (c, 0) :=
      ((hΨsm.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_id).sub contDiff_const
    have h1 : DerivBoundOn N (weight ε ℓ) (fun x => Ψ 1 (ι x) - ι x - (c, 0)) univ :=
      DerivBoundOn.comp isOpen_univ Subset.rfl isOpen_univ Subset.rfl hΨ1.contDiffOn
        (contDiff_id.prodMk contDiff_const).contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
        (fun y _ => weight_nonneg ε ℓ' y) (K := 1)
        (fun x _ => le_of_eq (one_mul (weight ε ℓ x)).symm)
        (ih hWc hε hℓc' hWb hΨsm hΨ0 hΨ) (by rw [hιd]; exact DerivBoundOn.const _ _)
    refine (DerivBoundOn.clm isOpen_univ Subset.rfl (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))
      (hΨ1.comp (contDiff_id.prodMk contDiff_const)).contDiffOn h1).congr_eventuallyEq
        fun x _ => Eventually.of_forall fun y => ?_
    have hd : DifferentiableAt ℝ (Θ 1) y :=
      (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
    rw [fderiv_sub_const, fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id, hder]
    simp

end FlowDecay
