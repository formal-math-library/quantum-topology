/-
Linear changes of coordinates near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.Manifold3.ConleyZehnder

/-!
# Linear changes of coordinates near a closed orbit

Coordinates near a closed orbit in which the contact form is `(1 - H) dt + (x dy - y dx) / 2` keep
this property under a periodic family of linear maps of determinant one. The new function `H` is the
old one minus a quadratic term.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_comp`: the change of coordinates.
-/

open Complex Filter Manifold3 Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ}
  {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- A linear map multiplies the area form by its determinant. -/
theorem inner_I_mul_map (A : ℂ →L[ℝ] ℂ) (z w : ℂ) : ⟪I * A z, A w⟫ = A.det * ⟪I * z, w⟫ := by
  have h (z w : ℂ) : ⟪I * z, w⟫ = cross z w := by
    simp [Complex.inner, cross_eq]
    ring
  rw [h, h]
  exact cross_map A.toLinearMap z w

/-- The derivative of `(t, z) ↦ (t, U t z)`. -/
theorem exists_hasFDerivAt_linearChange {U : ℝ → ℂ →L[ℝ] ℂ} (hU : ContDiff ℝ ∞ U) (p : ℝ × ℂ) :
    ∃ L : ℝ × ℂ →L[ℝ] ℝ × ℂ, HasFDerivAt (fun q : ℝ × ℂ => (q.1, U q.1 q.2)) L p ∧
      ∀ v, L v = (v.1, v.1 • deriv U p.1 p.2 + U p.1 v.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => U q.1) _ p :=
    (hU.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))
  exact ⟨_, HasFDerivAt.prodMk (hasFDerivAt_fst (𝕜 := ℝ)) (h1.clm_apply hasFDerivAt_snd),
    fun v => by simp [add_comm]⟩

/-- Periodic families of linear maps of determinant one take contact tubes to contact tubes. -/
theorem IsContactTube.exists_comp (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    {U : ℝ → ℂ →L[ℝ] ℂ} (hU : ContDiff ℝ ∞ U) (hp : Function.Periodic U T)
    (hd : ∀ t, (U t).det = 1) :
    ∃ ρ', IsContactTube α T ρ' (fun p => Ψ (p.1, U p.1 p.2))
      fun p => H (p.1, U p.1 p.2) - ⟪I * U p.1 p.2, deriv U p.1 p.2⟫ / 2 := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT.ne' hU.continuous).exists_norm_le
  have hC0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hρ {t : ℝ} {z : ℂ} (hz : ‖z‖ < ρ / max C 1) : ‖U t z‖ < ρ := by
    rw [lt_div_iff₀ hC0, mul_comm] at hz
    exact ((U t).le_of_opNorm_le ((hC _ (Set.mem_range_self t)).trans (le_max_left C 1))
      z).trans_lt hz
  have hinj (t : ℝ) : Function.Injective (U t) := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h1 := inner_I_mul_map (U t) z (I * z)
    rw [hz, mul_zero, inner_zero_left, hd, one_mul] at h1
    exact (mul_eq_zero.1 (inner_self_eq_zero.1 h1.symm)).resolve_left I_ne_zero
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, U p.1 p.2) :=
    contDiff_fst.prodMk ((hU.comp contDiff_fst).clm_apply contDiff_snd)
  have hU' : ContDiff ℝ ∞ (deriv U) := (contDiff_infty_iff_deriv.1 hU).2
  refine ⟨ρ / max C 1, div_pos h.radius_pos hC0, ?_, fun p q hp hq => ?_, ?_, fun t z => ?_,
    fun p v hz => ?_, fun t => ?_, fun t => ?_⟩
  · exact h.contMDiffOn.comp hL.contMDiff.contMDiffOn fun p hp => hρ hp
  · rw [h.eq_iff _ _ (hρ hp) (hρ hq)]
    refine and_congr_left fun ⟨k, hk⟩ => ?_
    have h1 : U q.1 = U p.1 := by rw [hk, (‹Function.Periodic U T›.int_mul k) p.1]
    simp only [h1, (hinj p.1).eq_iff]
  · exact (h.contDiff.comp hL).sub (((contDiff_const.mul ((hU.comp contDiff_fst).clm_apply
      contDiff_snd)).inner ℝ ((hU'.comp contDiff_fst).clm_apply contDiff_snd)).div_const 2)
  · have h1 : deriv U (t + T) = deriv U t := by rw [← deriv_comp_add_const, funext hp]
    simp only [hp t, h1, h.periodic]
  · obtain ⟨L, hL, hv⟩ := exists_hasFDerivAt_linearChange hU p
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => Ψ (p.1, U p.1 p.2)) p _ :=
      HasMFDerivAt.comp p ((h.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop)
        continuous_const).mem_nhds (hρ hz))).mdifferentiableAt (by simp)).hasMFDerivAt
          hL.hasMFDerivAt
    rw [h1.mfderiv]
    refine (h.form_apply (p.1, U p.1 p.2) (L v) (hρ hz)).trans ?_
    rw [hv, inner_add_right, real_inner_smul_right, inner_I_mul_map, hd]
    ring
  · simp [h.apply_zero]
  · obtain ⟨L, hL, hv⟩ := exists_hasFDerivAt_linearChange hU (t, 0)
    obtain ⟨L', hL', -⟩ := exists_hasFDerivAt_linearChange hU' (t, 0)
    have h1 : HasFDerivAt H (0 : ℝ × ℂ →L[ℝ] ℝ) (t, U t 0) := by
      rw [map_zero, ← h.fderiv_zero t]
      exact (h.contDiff.differentiable (by simp) _).hasFDerivAt
    have h2 := (h1.comp (t, (0 : ℂ)) hL).fun_sub
      (((hL.snd.const_mul I).inner ℝ hL'.snd).mul_const (2 : ℝ)⁻¹)
    simp only [div_eq_mul_inv]
    refine h2.fderiv.trans ?_
    ext v <;> simp

end EmbeddedContact.Flat
