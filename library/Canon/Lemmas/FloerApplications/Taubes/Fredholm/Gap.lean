/-
Periodic potentials become nondegenerate by small shifts.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator

/-!
# A gap beside zero

A periodic solution of `i ξ' + A ξ = c ξ` is an eigenvector of the operator `-i d/dt - A` on loops
for the number `-c`.  This operator has finitely many eigenvalues in each bounded interval, so the
potential `A - c` is nondegenerate for all small `c ≠ 0`.

## Main results

* `FarFloer.Taubes.exists_nondegenerate_sub`: small shifts are nondegenerate.
-/

open Set SpectralFlow EmbeddedContact.Ends
open scoped ContDiff RealInnerProductSpace

namespace FarFloer.Taubes

variable {A : ℝ → ℂ →L[ℝ] ℂ}

/-- Small shifts of a symmetric periodic potential are nondegenerate. -/
theorem exists_nondegenerate_sub (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1)
    (hs : ∀ t v w, ⟪A t v, w⟫ = ⟪v, A t w⟫) : ∃ ε > 0, ∀ c : ℝ, c ≠ 0 → |c| ≤ ε →
      IsNondegeneratePotential fun t => A t - c • .id ℝ ℂ := by
  have hS : IsSymmetricLoop A := ⟨hA, hp, hs⟩
  have hw := (regularOperator_loopOperator hS).finiteDimensional_spectralSubspace (-1) 1
  have hF := (finite_setOf_eigenspace_ne_bot ((loopOperator hS).toPMap ⊤) (Icc (-1) 1)).subset
    (sdiff_subset (t := {0}))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl 0 fun h => h.2 rfl
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun c hc hcε ξ hξ hξp hξe => ?_⟩
  have hd (t : ℝ) : HasDerivAt ξ ((Complex.I • (A t - c • .id ℝ ℂ)) (ξ t)) t := by
    refine (hξ t).hasDerivAt.congr_deriv ?_
    have h := congrArg (Complex.I * ·) (hξe t)
    simp only [mul_add, mul_zero, ← mul_assoc, Complex.I_mul_I] at h
    rw [smul_apply, smul_eq_mul]
    linear_combination -h
  have hsm : ContDiff ℝ ∞ ξ := contDiff_of_hasDerivAt_clm
    ((hA.sub contDiff_const).const_smul Complex.I) hd
  by_contra hne
  let e : loops := ⟨ξ, hsm, hξp⟩
  have he : loopOperator hS e = (-c) • e := by
    refine Subtype.ext (funext fun t => ?_)
    have h : Complex.I * deriv ξ t + (A t (ξ t) - c • ξ t) = 0 := hξe t
    have h' : ((-c) • e : loops).1 t = -(c • ξ t) := neg_smul c (ξ t)
    rw [loopOperator_apply, h']
    linear_combination -h
  have hcb : -c ∈ Metric.ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, norm_neg, Real.norm_eq_abs]
    linarith [hcε.trans (min_le_left _ _)]
  refine hball hcb ⟨⟨⟨?_, ?_⟩, ?_⟩, fun h => hc (neg_eq_zero.1 h)⟩
  · linarith [(abs_le.1 (hcε.trans (min_le_right _ _))).2]
  · linarith [(abs_le.1 (hcε.trans (min_le_right _ _))).1]
  · exact (Submodule.ne_bot_iff _).2 ⟨e, mem_eigenspace_toPMap_iff.2 he,
      fun h => hne (congrArg Subtype.val h)⟩

end FarFloer.Taubes
