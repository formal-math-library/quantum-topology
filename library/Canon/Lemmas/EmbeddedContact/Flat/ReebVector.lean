/-
The Reeb vector in coordinates near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# The Reeb vector in a contact tube

In coordinates near a closed orbit in which the contact form is `(1 - H) dt + (x dy - y dx) / 2` the
Reeb field has the direction of `∂/∂t + i ∇H`.

## Main results

* `EmbeddedContact.Flat.IsContactTube.bijective_mfderiv`: the coordinates are local diffeomorphisms.
* `EmbeddedContact.Flat.IsContactTube.isReebVector`: the Reeb vector.
-/

open Complex Filter Manifold3 Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {H : ℝ × ℂ → ℝ}

/-- The one-form `(1 - H) dt + (x dy - y dx) / 2`. -/
def tubeForm (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ) (0 : Fin 1)
    ((1 - H p) • ContinuousLinearMap.fst ℝ ℝ ℂ +
      (2 : ℝ)⁻¹ • (innerSL ℝ (I * p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

theorem tubeForm_apply (H : ℝ × ℂ → ℝ) (p v : ℝ × ℂ) :
    tubeForm H p ![v] = (1 - H p) * v.1 + ⟪I * p.2, v.2⟫ / 2 := by
  rw [div_eq_inv_mul]
  rfl

theorem contDiff_tubeForm (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (tubeForm H) := by
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp ?_
  exact ((contDiff_const.sub hH).smul contDiff_const).add (((innerSL ℝ).contDiff.comp
    (contDiff_const.mul contDiff_snd)).clm_comp contDiff_const |>.const_smul (2 : ℝ)⁻¹)

/-- The derivative of this form is `dx ∧ dy - dH ∧ dt`. -/
theorem extDeriv_tubeForm (hH : ContDiff ℝ ∞ H) (p u v : ℝ × ℂ) :
    Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (M := ℝ × ℂ) (tubeForm H) p ![u, v] =
      fderiv ℝ H p v * u.1 - fderiv ℝ H p u * v.1 + ⟪I * u.2, v.2⟫ := by
  have hd (v u : ℝ × ℂ) : fderiv ℝ (fun q => tubeForm H q ![v]) p u =
      -fderiv ℝ H p u * v.1 + ⟪I * u.2, v.2⟫ / 2 := by
    have h1 := ((hH.differentiable (by simp) p).hasFDerivAt.const_sub 1).mul_const v.1
    have h2 : HasFDerivAt (fun q : ℝ × ℂ => I * q.2) (I • ContinuousLinearMap.snd ℝ ℝ ℂ) p :=
      hasFDerivAt_snd.const_mul I
    have h3 := h1.fun_add ((h2.inner ℝ (hasFDerivAt_const v.2 p)).mul_const (2 : ℝ)⁻¹)
    rw [funext fun q => tubeForm_apply H q v]
    simp only [div_eq_mul_inv]
    rw [h3.fderiv]
    simp [mul_comm]
  rw [Manifold.extDeriv_oneForm_apply ((contDiff_tubeForm hH).differentiable (by simp) p), hd, hd]
  have : ⟪I * v.2, u.2⟫ = -⟪I * u.2, v.2⟫ := by
    simp [Complex.inner]
    ring
  rw [this]
  ring

theorem inner_gradient (hH : ContDiff ℝ ∞ H) (p : ℝ × ℂ) (v : ℂ) :
    ⟪gradient (fun w => H (p.1, w)) p.2, v⟫ = fderiv ℝ H p (0, v) := by
  have h1 : HasFDerivAt (fun w => H (p.1, w)) ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
      p.2 := (hH.differentiable (by simp) p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [gradient, InnerProductSpace.toDual_symm_apply, h1.fderiv]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ}
  {Ψ : ℝ × ℂ → M}

theorem inner_I_mul_I_mul (z w : ℂ) : ⟪I * z, I * w⟫ = ⟪z, w⟫ := by simp [Complex.inner]

/-- The derivative of the one-form in the coordinates. -/
theorem IsContactTube.extDeriv_apply (h : IsContactTube α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (hα : DifferentiableWithinAt ℝ (Manifold.formInChartB (𝓡 3) (Ψ p) α) (Set.range (𝓡 3))
      (extChartAt (𝓡 3) (Ψ p) (Ψ p))) (u v : ℝ × ℂ) :
    Manifold.extDeriv (𝓡 3) α (Ψ p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p v] =
      fderiv ℝ H p v * u.1 - fderiv ℝ H p u * v.1 + ⟪I * u.2, v.2⟫ := by
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have h1 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (M := ℝ × ℂ) (tubeForm H) p =
      Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ α) p :=
    Manifold.extDeriv_congr_of_eventuallyEq <| by
      filter_upwards [hopen.mem_nhds hp] with q hq
      refine ContinuousAlternatingMap.ext_fin_one (E := ℝ × ℂ) (G := ℝ) fun v => ?_
      refine (tubeForm_apply H q v).trans ((h.form_apply q v hq).symm.trans ?_)
      exact congrArg (α (Ψ q)) (funext fun i => by fin_cases i; rfl)
  have h2 := Manifold.extDeriv_pullback_apply (x := p)
    (by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact h.contMDiffOn.contMDiffAt (hopen.mem_nhds hq)) hα
  rw [← extDeriv_tubeForm h.contDiff, h1, h2]
  exact congrArg (Manifold.extDeriv (𝓡 3) α (Ψ p)) (funext fun i => by fin_cases i <;> rfl)

/-- The coordinates are a local diffeomorphism where the form is a contact form. -/
theorem IsContactTube.bijective_mfderiv (h : IsContactTube α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (hα : DifferentiableWithinAt ℝ (Manifold.formInChartB (𝓡 3) (Ψ p) α) (Set.range (𝓡 3))
      (extChartAt (𝓡 3) (Ψ p) (Ψ p)))
    (h0 : 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 ≠ 0) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p) := by
  set g := gradient (fun w => H (p.1, w)) p.2 with hg
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
  have hinj : Function.Injective D.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 (w : ℂ) : ⟪v.1 • g + I * v.2, w⟫ = 0 := by
      have h2 := (h.extDeriv_apply hp hα v (0, w)).symm.trans
        (ContinuousAlternatingMap.map_coord_zero _ 0 hv)
      rw [← inner_gradient h.contDiff, ← hg] at h2
      rw [inner_add_left, real_inner_smul_left]
      linarith
    have h2 := inner_self_eq_zero.1 (h1 _)
    have h3 : v.2 = v.1 • (I * g) := by
      rw [real_smul] at h2 ⊢
      linear_combination -I * h2 + v.2 * I_mul_I
    have h4 : (1 - H p) * v.1 + ⟪I * p.2, v.2⟫ / 2 = 0 := (h.form_apply p v hp).symm.trans
      (ContinuousAlternatingMap.map_coord_zero _ 0 hv)
    rw [h3, real_inner_smul_right, inner_I_mul_I_mul] at h4
    have h5 : v.1 = 0 := (mul_eq_zero.1 (by linarith)).resolve_right h0
    rw [h5, zero_smul] at h3
    exact Prod.ext h5 h3
  exact ⟨hinj, (D.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- **The Reeb vector in a contact tube.** -/
theorem IsContactTube.isReebVector (h : IsContactTube α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    {c : ℝ} (hc : c = 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2) (h0 : c ≠ 0) :
    IsReebVector α (Ψ p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
      (c⁻¹ • (1, I * gradient (fun w => H (p.1, w)) p.2))) := by
  set g := gradient (fun w => H (p.1, w)) p.2 with hg
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p
  have hV : c⁻¹ • ((1 : ℝ), I * g) = (c⁻¹, c⁻¹ • (I * g)) := by simp
  change IsReebVector α (Ψ p) (D (c⁻¹ • ((1 : ℝ), I * g)))
  rw [hV]
  refine ⟨(h.form_apply p _ hp).trans ?_, fun w => ?_⟩
  · simp only [real_inner_smul_right, inner_I_mul_I_mul]
    field_simp
    linarith
  by_cases hα : DifferentiableWithinAt ℝ (Manifold.formInChartB (𝓡 3) (Ψ p) α) (Set.range (𝓡 3))
      (extChartAt (𝓡 3) (Ψ p) (Ψ p))
  · obtain ⟨w, rfl⟩ := (h.bijective_mfderiv hp hα (hc ▸ h0)).2 w
    refine (h.extDeriv_apply hp hα _ w).trans ?_
    have hsplit (v : ℝ × ℂ) : fderiv ℝ H p v = v.1 * fderiv ℝ H p (1, 0) + ⟪g, v.2⟫ := by
      have hv : v = v.1 • (1, 0) + (0, v.2) := by ext <;> simp
      rw [inner_gradient h.contDiff, ← smul_eq_mul, ← map_smul, ← map_add, ← hv]
    have hgI : ⟪g, I * g⟫ = 0 := by
      simp [Complex.inner]
      ring
    have hII : I * c⁻¹ • (I * g) = -(c⁻¹ • g) := by
      rw [mul_smul_comm, ← mul_assoc, I_mul_I, neg_one_mul, smul_neg]
    rw [hsplit (c⁻¹, c⁻¹ • (I * g)), hsplit w, hII, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, hgI]
    ring
  · rw [Manifold.extDeriv_of_not_differentiableWithinAt hα]
    rfl

end EmbeddedContact.Flat
