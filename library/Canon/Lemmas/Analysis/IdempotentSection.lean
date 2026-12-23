/-
Fixed vectors along a smooth family of projections.
-/
import Canon.Lemmas.Analysis.LineSolutionKernel

/-!
# Fixed vectors along a family of projections

The ranges of a smooth family `p` of idempotents over the line are carried to one another by the
solutions of `u' = (p' p - p p') u`, so a vector of one of them extends to a smooth family.

## Main results

* `LinearEquationLine.exists_contDiff_apply_eq_self`: the family of vectors.
-/

open scoped ContDiff

noncomputable section

namespace LinearEquationLine

/-- **Sections of a line of projections.**  A non-zero vector fixed by one member of a smooth family
of idempotents belongs to a smooth family of non-zero fixed vectors. -/
theorem exists_contDiff_apply_eq_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ℝ → V →L[ℝ] V} (hp : ContDiff ℝ ∞ p)
    (hpp : ∀ s, p s * p s = p s) {s₀ : ℝ} {v : V} (hv : p s₀ v = v) (hv0 : v ≠ 0) :
    ∃ n : ℝ → V, ContDiff ℝ ∞ n ∧ (∀ s, p s (n s) = n s) ∧ ∀ s, n s ≠ 0 := by
  have hd : ∀ s, HasDerivAt p (deriv p s) s := fun s =>
    (hp.differentiable (by simp) s).hasDerivAt
  have hp' : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.1 hp).2
  have h1 : ∀ s, deriv p s * p s + p s * deriv p s = deriv p s := fun s =>
    ((hd s).mul (hd s)).unique ((hd s).congr_of_eventuallyEq (.of_forall fun s => hpp s))
  have h2 : ∀ s, p s * deriv p s * p s = 0 := fun s => by
    have h := congrArg (fun a => p s * a * p s) (h1 s)
    simp only [mul_add, add_mul] at h
    rw [← mul_assoc, ← mul_assoc, hpp, mul_assoc (p s * deriv p s), hpp] at h
    exact add_eq_right.1 h
  obtain ⟨Φ, Ψ, hΦs, hΨs, hΦΨ, hΦ, hΨ⟩ :=
    exists_fundamental (A := fun s => deriv p s * p s - p s * deriv p s)
      ((hp'.mul hp).sub (hp.mul hp'))
  have hΨΦ : ∀ s, Ψ s * Φ s = 1 := fun s => ContinuousLinearMap.coe_injective
    (mul_eq_one_comm.1 (congrArg (fun L : V →L[ℝ] V => (L : Module.End ℝ V)) (hΦΨ s)))
  -- the family is constant in the moving frame
  have hc : ∀ s, HasDerivAt (fun s => Ψ s * p s * Φ s) 0 s := fun s => by
    refine (((hΨ s).mul (hd s)).mul (hΦ s)).congr_deriv ?_
    calc (-(Ψ s * (deriv p s * p s - p s * deriv p s)) * p s + Ψ s * deriv p s) * Φ s +
          Ψ s * p s * ((deriv p s * p s - p s * deriv p s) * Φ s)
        = Ψ s * (deriv p s - deriv p s * (p s * p s) - p s * p s * deriv p s +
          p s * deriv p s * p s + p s * deriv p s * p s) * Φ s := by noncomm_ring
      _ = Ψ s * (deriv p s - (deriv p s * p s + p s * deriv p s)) * Φ s := by
        rw [h2, hpp]
        noncomm_ring
      _ = 0 := by rw [h1, sub_self, mul_zero, zero_mul]
  have hcon : ∀ s, Ψ s * p s * Φ s = Ψ s₀ * p s₀ * Φ s₀ := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt) (fun s => (hc s).deriv) s s₀
  have hv' : Φ s₀ (Ψ s₀ v) = v := DFunLike.congr_fun (hΦΨ s₀) v
  refine ⟨fun s => Φ s (Ψ s₀ v), hΦs.clm_apply contDiff_const, fun s => ?_, fun s h => hv0 ?_⟩
  · have h3 : p s * Φ s = Φ s * (Ψ s₀ * p s₀ * Φ s₀) := by
      rw [← hcon s, ← mul_assoc, ← mul_assoc, hΦΨ, one_mul]
    have h4 : p s (Φ s (Ψ s₀ v)) = Φ s (Ψ s₀ (p s₀ (Φ s₀ (Ψ s₀ v)))) :=
      DFunLike.congr_fun h3 (Ψ s₀ v)
    rwa [hv', hv] at h4
  · have h5 : Ψ s (Φ s (Ψ s₀ v)) = Ψ s₀ v := DFunLike.congr_fun (hΨΦ s) _
    rw [← hv', ← h5, show Φ s (Ψ s₀ v) = 0 from h, map_zero, map_zero]

end LinearEquationLine
