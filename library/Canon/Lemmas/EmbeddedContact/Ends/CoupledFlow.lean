/-
The spectral flow of coupled equations of loops in the plane.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CoupledLoops
import Canon.Lemmas.EmbeddedContact.Ends.EllipticFlow
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance
import Canon.Lemmas.SpectralFlow.FiniteSum
import Canon.Lemmas.SpectralFlow.Scaling

/-!
# Turning on the coupling of loops

The spectral flow of the operators of closed orbits, when a coupling by complex conjugations grows
from zero to a large number, is minus the sum of the Conley-Zehnder indices.

## Main results

* `EmbeddedContact.Ends.isSpectralFlow_coupledOperator_sigma`: the flow of several orbits.
* `EmbeddedContact.Ends.exists_isSpectralFlow_coupled_elliptic`: elliptic orbits, multiplicity.
* `EmbeddedContact.Ends.exists_isSpectralFlow_coupled_one`: an orbit of multiplicity one.
-/

open Complex Manifold3 Module Set SpectralFlow
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The flow of several orbits. -/
theorem isSpectralFlow_coupledOperator_sigma {ι : Type*} [Fintype ι] {n : ι → ℕ} {l : ι → ℝ}
    {k : ∀ i, Fin (n i) → ℝ} {S : (i : ι) × Fin (n i) → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ s, IsSymmetricLoop (S s)) {r : ℝ → ℝ} {N : ι → ℤ}
    (h : ∀ i, IsSpectralFlow (fun t => (coupledOperator (fun _ => l i) (k i) Fin.rev
      (fun j => hS ⟨i, j⟩) (r t)).toPMap ⊤) 0 1 (N i)) :
    IsSpectralFlow (fun t => (coupledOperator (fun s => l s.1) (fun s => k s.1 s.2)
      (fun s => ⟨s.1, s.2.rev⟩) hS (r t)).toPMap ⊤) 0 1 (∑ i, N i) := by
  let U : (∀ i, PiLp 2 fun _ : Fin (n i) => loops) ≃ₗ[ℝ]
      PiLp 2 fun _ : (i : ι) × Fin (n i) => loops :=
    { toFun x := WithLp.toLp 2 fun s => x s.1 s.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun y := fun i => WithLp.toLp 2 fun j => y ⟨i, j⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact IsSpectralFlow.of_comp_eq U (fun t x => rfl) (IsSpectralFlow.pi zero_le_one h)

section Single

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ} {c : ℝ}

/-- The operator of a loop is injective if and only if the linear flow fixes no vector. -/
theorem forall_loopOperator_eq_zero_iff (hS : IsSymmetricLoop S)
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) :
    (∀ f, loopOperator hS f = 0 → f = 0) ↔ ∀ v, Φ 1 v = v → v = 0 := by
  have h1 := finrank_ker_loopOperator hS h0 hΦ
  have h2 := (regularOperator_loopOperator hS).finiteDimensional_ker_sub 0
  rw [zero_smul, sub_zero] at h2
  rw [← LinearMap.ker_eq_bot', ← Submodule.finrank_eq_zero, h1, Submodule.finrank_eq_zero,
    Submodule.eq_bot_iff]
  rfl

theorem IsSymmetricLoop.add_smul_conj (hS : IsSymmetricLoop S) (c : ℝ) :
    IsSymmetricLoop fun t => S t + c • (conjCLE : ℂ →L[ℝ] ℂ) where
  contDiff := hS.contDiff.add contDiff_const
  periodic t := by simp only [hS.periodic t]
  inner_apply t v w := by
    have h : ⟪conj v, w⟫ = ⟪v, conj w⟫ := by simp [Complex.inner, mul_comm]
    rw [_root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right, hS.inner_apply,
      _root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (fun x => _ + c * x) h

/-- The index of the flow of a multiple of the conjugation. -/
theorem conleyZehnderIndex_conj (hc : 0 < c) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (c • (conjCLE : ℂ →L[ℝ] ℂ)).comp (Φ t)) t) :
    conleyZehnderIndex Φ 1 = 0 := by
  have hS : IsSymmetricLoop fun _ : ℝ => c • (conjCLE : ℂ →L[ℝ] ℂ) := by
    have h1 : IsSymmetricLoop fun _ : ℝ => (0 : ℂ →L[ℝ] ℂ) :=
      ⟨contDiff_const, fun _ => rfl, fun _ _ _ => by simp⟩
    simpa using h1.add_smul_conj c
  let e (z : ℂ) : loops := ⟨fun _ => z, contDiff_const, fun _ => rfl⟩
  have h1 (z : ℂ) (hz : z ≠ 0) {μ : ℝ} (h : -(c * conj z) = μ * z) :=
    two_mul_le_conleyZehnderIndex hS h0 hΦ (e := e z)
      (fun h => hz (congrFun (congrArg Subtype.val h) 0)) (μ := μ) (Subtype.ext (funext fun t => by
        rw [loopOperator_apply]
        simpa [e] using h)) (φ := fun _ => arg z / (2 * Real.pi)) continuous_const
      (fun t => by
        have := norm_mul_exp_arg_mul_I z
        push_cast
        rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
        exact this.symm) (k := 0) (by simp)
  refine le_antisymm ?_ ?_
  · exact (h1 I I_ne_zero (μ := c) (by simp)).2 hc
  · exact (h1 1 one_ne_zero (μ := -c) (by simp)).1 (neg_lt_zero.2 hc)

/-- The conjugation of loops with a large factor has index zero. -/
theorem exists_conleyZehnderIndex_add_conj (hS : IsSymmetricLoop S) : ∃ C₀ : ℝ, ∀ C, C₀ ≤ C →
    ∀ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ →
      (∀ t, HasDerivAt Φ (I • (S t + C • (conjCLE : ℂ →L[ℝ] ℂ)).comp (Φ t)) t) →
        conleyZehnderIndex Φ 1 = 0 ∧ ∀ v, Φ 1 v = v → v = 0 := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_loopProd_le hS.contDiff hS.periodic
  refine ⟨B + 1, fun C hC Φ h0 hΦ => ?_⟩
  have hC0 : 0 < C := by linarith
  have hSu (u : ℝ) : IsSymmetricLoop fun t => u • S t + C • (conjCLE : ℂ →L[ℝ] ℂ) := by
    have e1 : IsSymmetricLoop fun t => u • S t := ⟨(contDiff_const (c := u)).smul hS.contDiff,
      fun t => by simp only [hS.periodic t], fun t v w => by
        rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
          hS.inner_apply]⟩
    exact e1.add_smul_conj C
  have hinj (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (f) (hf : loopOperator (hSu u) f = 0) : f = 0 := by
    have e1 : loopOperator (hSu u) f = -(loopI (loopDeriv f) + C • loopConj f) -
        u • loopProd hS.contDiff hS.periodic f := Subtype.ext <| funext fun t => by
      rw [loopOperator_apply]
      change -I * deriv (f : ℝ → ℂ) t - (u • S t ((f : ℝ → ℂ) t) + C • conj ((f : ℝ → ℂ) t)) =
        -(I * deriv (f : ℝ → ℂ) t + C • conj ((f : ℝ → ℂ) t)) - u • S t ((f : ℝ → ℂ) t)
      ring
    have e2 : C * ‖f‖ ≤ ‖loopI (loopDeriv f) + C • loopConj f‖ := by
      have e3 := inner_loopI_loopDeriv_loopConj f f
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_add_sq_real, real_inner_smul_right,
        self_eq_neg.1 e3, norm_smul, norm_loopConj, Real.norm_of_nonneg hC0.le]
      linarith [sq_nonneg ‖loopI (loopDeriv f)‖]
    rw [hf, eq_comm, sub_eq_zero, neg_eq_iff_eq_neg] at e1
    rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg hu.1] at e2
    have e4 := mul_le_of_le_one_left (norm_nonneg (loopProd hS.contDiff hS.periodic f)) hu.2
    exact norm_le_zero_iff.1 (by nlinarith [hB f, norm_nonneg f])
  obtain ⟨Ψ, hΨ0, hΨ⟩ :=
    exists_linearFlow (S := fun _ => C • (conjCLE : ℂ →L[ℝ] ℂ)) continuous_const
  have h1 (t) : HasDerivAt Ψ (I • ((0 : ℝ) • S t + C • (conjCLE : ℂ →L[ℝ] ℂ)).comp (Ψ t)) t :=
    (hΨ t).congr_deriv (by ext1; simp)
  have h2 (t) : HasDerivAt Φ (I • ((1 : ℝ) • S t + C • (conjCLE : ℂ →L[ℝ] ℂ)).comp (Φ t)) t :=
    (hΦ t).congr_deriv (by ext1; simp)
  have h3 := (forall_loopOperator_eq_zero_iff (hSu 1) h0 h2).1 (hinj 1 (by simp))
  have hc := hS.contDiff.continuous
  have h4 := isSpectralFlow_loopOperator hSu (by fun_prop) hΨ0 h1
    ((forall_loopOperator_eq_zero_iff (hSu 0) hΨ0 h1).1 (hinj 0 (by simp))) h0 h2 h3
  have h5 := h4.eq_zero_of_forall_eigenspace_zero fun u hu => by
    rw [eigenspace_toPMap, End.eigenspace_zero]
    exact LinearMap.ker_eq_bot'.2 (hinj u hu)
  rw [conleyZehnderIndex_conj hC0 hΨ0 hΨ] at h5
  exact ⟨by linarith, h3⟩

end Single

section Tube

variable {d : ℕ} {l : ℝ} {k : Fin d → ℝ} {S : Fin d → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ j, IsSymmetricLoop (S j))

/-- The flow of the operators without the factor `l⁻¹`. -/
private theorem exists_isSpectralFlow_of_neg_smul (hl : 0 < l) (hk : ∀ j, 0 < k j ∧ k j.rev = k j)
    (h0 : ∀ j f, loopOperator (hS j) f = 0 → f = 0) {n : ℤ} {C₀ : ℝ}
    (h : ∀ C, C₀ ≤ C → IsSpectralFlow (fun t =>
      (-l • coupledOperator (fun _ => l) k Fin.rev hS (t * C)).toPMap ⊤) 0 1 n) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → IsSpectralFlow (fun t =>
      (coupledOperator (fun _ => l) k Fin.rev hS (t * C)).toPMap ⊤) 0 1 (-n) := by
  obtain ⟨k₀, M, hk₀, hM⟩ := exists_le_norm_coupledOperator (l := fun _ => l) hS
    (τ := Fin.rev) Fin.rev_involutive (fun _ => rfl) (fun j => (hk j).2) fun j => (hk j).1
  refine ⟨max C₀ (max 0 ((M + 1) / k₀)), fun C hC => ?_⟩
  have h1 := (h C ((le_max_left _ _).trans hC)).neg_smul_family (inv_pos.2 hl) (fun f hf => ?_)
    fun f hf => ?_
  · simp only [smul_smul, neg_mul_neg, inv_mul_cancel₀ hl.ne', one_smul] at h1
    exact h1
  · refine eq_zero_of_coupledOperator_zero hS (l := fun _ => l) (k := k) (τ := Fin.rev)
      (fun _ => hl.ne') h0 ?_
    rw [zero_mul] at hf
    exact (smul_eq_zero.1 hf).resolve_left (neg_ne_zero.2 hl.ne')
  · rw [one_mul] at hf
    have h2 := hM C f ((le_max_left _ _).trans ((le_max_right _ _).trans hC))
    rw [(smul_eq_zero.1 hf).resolve_left (neg_ne_zero.2 hl.ne'), norm_zero] at h2
    have h3 := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
    rw [div_le_iff₀ hk₀] at h3
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg f])

/-- **The flow of an elliptic orbit with multiplicity.** -/
theorem exists_isSpectralFlow_coupled_elliptic (hl : 0 < l) (hk : ∀ j, 0 < k j ∧ k j.rev = k j)
    {θ : ℝ} (hθ : ∀ k ∈ Finset.Icc 1 d, ∀ n : ℤ, k * θ ≠ n)
    (hSθ : ∀ j t z, S j t z = (2 * Real.pi * ((d : ℝ) - j) * θ : ℝ) * z)
    (h0 : ∀ j f, loopOperator (hS j) f = 0 → f = 0) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → IsSpectralFlow (fun t =>
      (coupledOperator (fun _ => l) k Fin.rev hS (t * C)).toPMap ⊤) 0 1
        (-∑ k ∈ Finset.Icc 1 d, (2 * ⌊k * θ⌋ + 1)) := by
  obtain ⟨C₀, h⟩ := exists_isSpectralFlow_elliptic hθ hk
  refine exists_isSpectralFlow_of_neg_smul hS hl hk h0 (C₀ := C₀ / l) fun C hC =>
    h (l * C) ((div_le_iff₀' hl).1 hC) _ fun u f j t => ?_
  have h1 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  rw [LinearMap.smul_apply, PiLp.smul_apply, coupledOperator_apply, Submodule.coe_smul,
    Pi.smul_apply, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Submodule.coe_smul,
    Pi.smul_apply, Pi.smul_apply, loopOperator_apply, loopConj_apply, hSθ]
  simp only [real_smul]
  push_cast
  field_simp
  ring

/-- **The flow of an orbit of multiplicity one.** -/
theorem exists_isSpectralFlow_coupled_one {S : Fin 1 → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ j, IsSymmetricLoop (S j)) {k : Fin 1 → ℝ} (hl : 0 < l) (hk : 0 < k 0)
    {Φ : ℝ → ℂ →L[ℝ] ℂ} (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S 0 t).comp (Φ t)) t) (hn : ∀ v, Φ 1 v = v → v = 0) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → IsSpectralFlow (fun t =>
      (coupledOperator (fun _ => l) k Fin.rev hS (t * C)).toPMap ⊤) 0 1
        (-conleyZehnderIndex Φ 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_conleyZehnderIndex_add_conj (hS 0)
  have hj (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  refine exists_isSpectralFlow_of_neg_smul hS hl (fun j => by rw [hj j.rev, hj j]; exact ⟨hk, rfl⟩)
    (fun j => ?_) (C₀ := C₀ / (l * k 0)) fun C hC => ?_
  · rw [hj j]
    exact (forall_loopOperator_eq_zero_iff (hS 0) h0 hΦ).2 hn
  · have hc := (hS 0).contDiff.continuous
    have h1 (u : ℝ) := (hS 0).add_smul_conj (u * (l * k 0 * C))
    obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_linearFlow
      (S := fun t => S 0 t + (1 * (l * k 0 * C)) • (conjCLE : ℂ →L[ℝ] ℂ)) (by fun_prop)
    have h2 := hC₀ (l * k 0 * C) ((div_le_iff₀' (mul_pos hl hk)).1 hC) Ψ hΨ0
      (fun t => by simpa only [one_mul] using hΨ t)
    have h3 := isSpectralFlow_loopOperator h1 (by fun_prop) h0
      (fun t => (hΦ t).congr_deriv (by ext1; simp)) hn hΨ0 hΨ h2.2
    rw [h2.1, sub_zero] at h3
    let U : loops ≃ₗ[ℝ] PiLp 2 fun _ : Fin 1 => loops :=
      { toFun f := WithLp.toLp 2 fun _ => f
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun y := y 0
        left_inv _ := rfl
        right_inv y := PiLp.ext fun j => by rw [hj j] }
    refine h3.of_comp_eq U fun t f => PiLp.ext fun j => Subtype.ext <| funext fun s => ?_
    obtain rfl := hj j
    change -l • ((t * C * k 0) • conj ((f : ℝ → ℂ) s) - l⁻¹ • (loopOperator (hS 0) f : ℝ → ℂ) s) =
      (loopOperator (h1 t) f : ℝ → ℂ) s
    rw [loopOperator_apply, loopOperator_apply]
    change _ = _ - (S 0 s ((f : ℝ → ℂ) s) + (t * (l * k 0 * C)) • conj ((f : ℝ → ℂ) s))
    have h4 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
    simp only [real_smul]
    push_cast
    field_simp
    ring

end Tube

end EmbeddedContact.Ends
