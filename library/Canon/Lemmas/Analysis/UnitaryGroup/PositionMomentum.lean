import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslation

/-!
# The groups of position and momentum, by their operators

A unitary group is determined by its derivative on a dense set that another group with the same
derivatives preserves. So the unitary groups of position and momentum are the only ones whose
generators are, on Schwartz functions, the multiplication by `x_i` and `(2 π i)⁻¹ ∂/∂x_i`.

## Main results

* `UnitaryGroup.eq_of_hasDerivAt`
* `Schrodinger.eq_positionGroup_iff`
* `Schrodinger.eq_momentumGroup_iff`
-/

open MeasureTheory Complex
open scoped ContDiff SchwartzMap InnerProductSpace

noncomputable section

namespace UnitaryGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U V : ℝ → H →L[ℂ] H}

/-- A vector of the orbit of a differentiable one is differentiable along the group. -/
theorem hasDerivAt_apply_apply (hU : UnitaryGroup U) {x z : H}
    (h : HasDerivAt (fun t => U t x) z 0) (s : ℝ) :
    HasDerivAt (fun t => U t (U s x)) (U s z) 0 := by
  have h2 := ((U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simpa [Function.comp_def, hU.apply_apply, add_comm] using! h2

/-- Two unitary groups with the same derivatives on a dense set that one preserves are equal. -/
theorem eq_of_hasDerivAt (hU : UnitaryGroup U) (hV : UnitaryGroup V) {D : Set H} (hD : Dense D)
    (hinv : ∀ t, ∀ x ∈ D, V t x ∈ D)
    (h : ∀ x ∈ D, ∃ z, HasDerivAt (fun t => U t x) z 0 ∧ HasDerivAt (fun t => V t x) z 0) :
    U = V := by
  refine funext fun t => ContinuousLinearMap.coeFn_injective
    ((U t).continuous.ext_on hD (V t).continuous fun x hx => ?_)
  obtain ⟨z, hz, hz'⟩ := h x hx
  have hconst (s : ℝ) : HasDerivAt (fun s => ⟪U s x, V s x⟫_ℂ) 0 s := by
    refine ((hU.hasDerivAt_apply hz s).inner ℂ (hV.hasDerivAt_apply hz' s)).congr_deriv ?_
    obtain ⟨w, hw, hw'⟩ := h (V s x) (hinv s x hx)
    rw [← hw'.unique (hV.hasDerivAt_apply_apply hz' s)]
    have h0 := (hU.hasDerivAt_apply_apply hz s).inner ℂ hw
    simp only [hU.inner_map, hU.zero_apply] at h0
    exact h0.unique (hasDerivAt_const _ _)
  have h1 := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
    (fun s => (hconst s).deriv) t 0
  simp only [hU.zero_apply, hV.zero_apply] at h1
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_sub_self, hU.inner_map, hV.inner_map,
    ← inner_conj_symm (V t x), h1, inner_conj_symm]
  ring

end UnitaryGroup

namespace Schrodinger

variable {I : Type*} [Fintype I] {U : ℝ → L2 I →L[ℂ] L2 I}

/-- The phase-translation groups are determined by their derivatives on Schwartz functions. -/
theorem eq_phase_translation_iff {φ : (I → ℝ) →L[ℝ] ℝ} {v : I → ℝ} {c : ℝ} (hc : φ v = 2 * c)
    (hU : UnitaryGroup U) :
    (U = fun t => phase ⟨fun x => t * φ x + t ^ 2 * c, by fun_prop⟩ * translation (t • v)) ↔
      ∀ f g : 𝓢(I → ℝ, ℂ), (∀ x, g x = Complex.I * φ x * f x + fderiv ℝ f x v) →
        HasDerivAt (fun t => U t (f.toLp 2)) (g.toLp 2 : L2 I) 0 := by
  constructor
  · rintro rfl f g hg
    exact hasDerivAt_phase_translation hc f g hg
  intro h
  refine hU.eq_of_hasDerivAt (unitaryGroup_phase_translation φ v c hc)
    (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (I → ℝ))) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) (fun t a ⟨k, hk, hk₁, hk₂⟩ => ?_) fun a ⟨k, hk, hk₁, hk₂⟩ => ?_
  · refine ⟨_, coeFn_phase_translation a k hk t, ?_, ?_⟩
    · exact (hk₁.comp_homeomorph (Homeomorph.addRight (t • v))).mul_left
    · exact (contDiff_exp.comp ((ofRealCLM.contDiff.comp
        ((contDiff_const.mul φ.contDiff).add contDiff_const)).mul contDiff_const)).mul
        (hk₂.comp (by fun_prop))
  · have ha : (hk₁.toSchwartzMap hk₂).toLp 2 volume = a :=
      Lp.ext (((hk₁.toSchwartzMap hk₂).coeFn_toLp 2 volume).trans hk.symm)
    have hg₁ : HasCompactSupport fun x => Complex.I * φ x * k x + fderiv ℝ k x v :=
      hk₁.mul_left.add (hk₁.fderiv_apply ℝ v)
    have hg₂ : ContDiff ℝ ∞ fun x => Complex.I * φ x * k x + fderiv ℝ k x v :=
      ((contDiff_const.mul (ofRealCLM.contDiff.comp φ.contDiff)).mul hk₂).add
        ((hk₂.fderiv_right (by simp)).clm_apply contDiff_const)
    let g := hg₁.toSchwartzMap hg₂
    have hg (x : I → ℝ) : g x = Complex.I * φ x * hk₁.toSchwartzMap hk₂ x +
        fderiv ℝ (hk₁.toSchwartzMap hk₂) x v := rfl
    rw [← ha]
    exact ⟨_, h _ g hg, hasDerivAt_phase_translation hc _ g hg⟩

/-- **The position operator.** A unitary group is the one of the position `q_i` exactly when its
generator is the multiplication by `x_i` on Schwartz functions. -/
theorem eq_positionGroup_iff (i : I) (hU : UnitaryGroup U) :
    U = positionGroup i ↔ ∀ f g : 𝓢(I → ℝ, ℂ), (∀ x, g x = x i * f x) →
      (f.toLp 2 volume, g.toLp 2 volume) ∈ (UnitaryGroup.generator U).graph := by
  have e : (fun t : ℝ => phase ⟨fun x => t * ContinuousLinearMap.proj (R := ℝ) i x + t ^ 2 * 0,
      by fun_prop⟩ * translation (t • (0 : I → ℝ))) = positionGroup i := by
    ext t f : 2
    refine Lp.ext ?_
    filter_upwards [coeFn_phase_translation (φ := .proj i) (v := (0 : I → ℝ)) (c := 0) f f .rfl t,
      coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f] with x h₁ h₂
    rw [h₁, positionGroup, h₂]
    simp
  have hI (g : 𝓢(I → ℝ, ℂ)) (c : ℂ) : (c • g).toLp 2 volume = c • g.toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).map_smul c g
  rw [← e, eq_phase_translation_iff (by simp) hU]
  refine ⟨fun h f g hg => (UnitaryGroup.mem_graph_generator _ _).2 ?_, fun h f g hg => ?_⟩
  · rw [← hI]
    exact h f _ fun x => by simp [hg, mul_assoc]
  · have := (UnitaryGroup.mem_graph_generator _ _).1 (h f (-Complex.I • g) fun x => by
      simp [hg, ← mul_assoc])
    rwa [← hI, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at this

/-- **The momentum operator.** A unitary group is the one of the momentum `p_i` exactly when its
generator is `(2 π i)⁻¹ ∂/∂x_i` on Schwartz functions. -/
theorem eq_momentumGroup_iff [DecidableEq I] (i : I) (hU : UnitaryGroup U) :
    U = momentumGroup i ↔ ∀ f : 𝓢(I → ℝ, ℂ),
      (f.toLp 2 volume, (2 * Real.pi * Complex.I)⁻¹ •
        (LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : I → ℝ) f).toLp 2 volume) ∈
          (UnitaryGroup.generator U).graph := by
  have e : (fun t : ℝ => phase ⟨fun x => t * (0 : (I → ℝ) →L[ℝ] ℝ) x + t ^ 2 * 0, by fun_prop⟩ *
      translation (t • Pi.single i (1 / (2 * Real.pi)))) = momentumGroup i := by
    ext t f : 2
    refine Lp.ext ?_
    filter_upwards [coeFn_phase_translation (φ := (0 : (I → ℝ) →L[ℝ] ℝ)) (c := 0)
        (v := Pi.single i (1 / (2 * Real.pi))) f f .rfl t,
      coeFn_translation (Pi.single i (t / (2 * Real.pi))) f] with x h₁ h₂
    rw [h₁, momentumGroup, h₂, ← Pi.single_smul, smul_eq_mul, mul_one_div]
    simp
  have hI (f : 𝓢(I → ℝ, ℂ)) : ((1 / (2 * Real.pi) : ℂ) • LineDeriv.lineDerivOp
      (Pi.single i (1 : ℝ) : I → ℝ) f).toLp 2 volume = Complex.I • (2 * Real.pi * Complex.I)⁻¹ •
        (LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : I → ℝ) f).toLp 2 volume := by
    refine ((SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (I → ℝ))).map_smul _ _).trans ?_
    rw [smul_smul, mul_inv_rev, mul_inv_cancel_left₀ Complex.I_ne_zero, one_div]
    rfl
  have hd (f : 𝓢(I → ℝ, ℂ)) (x : I → ℝ) : ((1 / (2 * Real.pi) : ℂ) • LineDeriv.lineDerivOp
      (Pi.single i (1 : ℝ) : I → ℝ) f) x = Complex.I * (0 : (I → ℝ) →L[ℝ] ℝ) x * f x +
        fderiv ℝ f x (Pi.single i (1 / (2 * Real.pi))) := by
    have hs : (Pi.single i (1 / (2 * Real.pi)) : I → ℝ) =
        (1 / (2 * Real.pi)) • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul]
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [← e, eq_phase_translation_iff (by simp) hU]
  refine ⟨fun h f => (UnitaryGroup.mem_graph_generator _ _).2 ?_, fun h f g hg => ?_⟩
  · rw [← hI]
    exact h f _ (hd f)
  · obtain rfl := SchwartzMap.ext fun x => (hg x).trans (hd f x).symm
    rw [hI]
    exact (UnitaryGroup.mem_graph_generator _ _).1 (h f)

end Schrodinger

end
