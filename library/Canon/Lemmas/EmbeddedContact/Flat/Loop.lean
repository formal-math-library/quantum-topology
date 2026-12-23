/-
The linearised Reeb flow of a nondegenerate contact form has no periodic solutions.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Framed

/-!
# The linearised flow of a nondegenerate contact form

## Main result

* `EmbeddedContact.Flat.IsContactTube.isNondegenerateLoop`: in coordinates near a closed orbit of a
  nondegenerate contact form the linearised flow has no periodic solutions.
-/

open Complex Manifold3 Set
open scoped ContDiff Manifold

namespace EmbeddedContact.Flat

/-- Solutions of a periodic linear equation are given by its flow. -/
theorem eq_linearFlow {T : ℝ} (hT : T ≠ 0) {B : ℝ → ℂ →L[ℝ] ℂ} (hB : Continuous B)
    (hp : Function.Periodic B T) {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v) (I * B t (Φ t v)) t) {w : ℝ → ℂ}
    (hw : ∀ t, HasDerivAt w (I * B t (w t)) t) (t : ℝ) : w t = Φ t (w 0) := by
  obtain ⟨K, hK⟩ := (hp.isBounded_of_continuous hT hB).exists_norm_le
  have h (t : ℝ) : HasDerivAt (fun t => w t - Φ t (w 0)) (I * B t (w t - Φ t (w 0))) t :=
    ((hw t).sub (hΦ t (w 0))).congr_deriv (by rw [map_sub, mul_sub])
  have h1 := BoundedLinearEquation.norm_le h (M := K) (fun t => by
    rw [norm_mul, norm_I, one_mul]
    exact (B t).le_of_opNorm_le (hK _ (mem_range_self t)) _) t
  rw [hΦ0, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The linearised flow of a nondegenerate contact form.** -/
theorem IsContactTube.isNondegenerateLoop [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {T ρ : ℝ} (hT : 0 < T) {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) : IsNondegenerateLoop T (hessian H) where
  contDiff := contDiff_hessian h.contDiff
  periodic := periodic_hessian h.periodic
  inner_right t v w := (inner_hessian_right h.contDiff t v w).symm
  eq_zero k hk w hw hp := by
    obtain ⟨Φ, hΦ0, hΦ⟩ := exists_linearFlow h.contDiff
    have h1 := eq_linearFlow hT.ne' (contDiff_hessian h.contDiff).continuous
      (periodic_hessian h.periodic) hΦ0
      (fun t v => by simpa only [gradient_quadraticPart h.contDiff] using hΦ t v) hw
    have h2 : w 0 = 0 := h.eq_zero_of_isNondegenerateReeb hα hn hT hΦ0 hΦ hk
      ((h1 _).symm.trans (by simpa using hp 0))
    exact funext fun t => (h1 t).trans (by rw [h2, map_zero]; rfl)

end EmbeddedContact.Flat
