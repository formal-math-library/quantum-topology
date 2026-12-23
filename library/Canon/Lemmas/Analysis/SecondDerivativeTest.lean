import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The second derivative test in dimension one

* `SecondDerivative.isLocalMin_or_isLocalMax_of_finrank_eq_one`: on a normed space of dimension
  one, a point where the derivative vanishes and the second derivative is a non-degenerate
  bilinear form is a local minimum, with positive semi-definite second derivative, or a local
  maximum, with negative definite second derivative.  No regularity is assumed beyond the
  existence of the derivatives in the statement.
-/

open Filter Topology

namespace SecondDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative test on a normed space of dimension one: at a point where the
derivative vanishes and the second derivative is a non-degenerate bilinear form, the function
has a local minimum, with positive semi-definite second derivative, or a local maximum, with
negative definite second derivative. -/
theorem isLocalMin_or_isLocalMax_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) {g : E → ℝ}
    {c : E} (hg : DifferentiableAt ℝ g c) (h0 : fderiv ℝ g c = 0)
    (hB : ∀ u : E, u ≠ 0 → ∃ v : E, fderiv ℝ (fderiv ℝ g) c u v ≠ 0) :
    (IsLocalMin g c ∧ ∀ u : E, 0 ≤ fderiv ℝ (fderiv ℝ g) c u u) ∨
      (IsLocalMax g c ∧ ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ g) c u u < 0) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨e, he, hspan⟩ := finrank_eq_one_iff'.1 hE
  have hBe : fderiv ℝ (fderiv ℝ g) c e e ≠ 0 := by
    obtain ⟨v, hv⟩ := hB e he
    obtain ⟨s, rfl⟩ := hspan v
    intro h
    exact hv (by rw [map_smul, h, smul_zero])
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) c := by
    by_contra hnd
    exact hBe (by simp [fderiv_zero_of_not_differentiableAt hnd])
  have hsq : ∀ s : ℝ, fderiv ℝ (fderiv ℝ g) c (s • e) (s • e) =
      s ^ 2 * fderiv ℝ (fderiv ℝ g) c e e := by
    intro s
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  -- the coordinate on the line through `c` directed by `e`
  let L : ℝ ≃L[ℝ] E := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ E e)
    ⟨fun s t hst => smul_left_injective ℝ he hst, fun w => hspan w⟩).toContinuousLinearEquiv
  have hL : ∀ t : ℝ, L t = t • e := fun t => rfl
  have hline : HasDerivAt (fun t : ℝ => c + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add c
  have hderiv : deriv (fun t : ℝ => g (c + t • e)) = fun t => fderiv ℝ g (c + t • e) e := by
    funext t
    have h1 : (fun t : ℝ => g (c + t • e)) = (fun y : E => g (c + y)) ∘ L := rfl
    rw [← fderiv_apply_one_eq_deriv, h1, L.comp_right_fderiv, fderiv_comp_add_left]
    simp [hL]
  have hd0 : deriv (fun t : ℝ => g (c + t • e)) 0 = 0 := by
    rw [hderiv]
    simp [h0]
  have hdd : deriv (deriv fun t : ℝ => g (c + t • e)) 0 = fderiv ℝ (fderiv ℝ g) c e e := by
    rw [hderiv]
    have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) c) (c + (0 : ℝ) • e) := by
      simpa using hdiff.hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ g (c + t • e))
        (fderiv ℝ (fderiv ℝ g) c e) 0 :=
      h2.comp_hasDerivAt (0 : ℝ) hline
    have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ g (c + t • e) e)
        (fderiv ℝ (fderiv ℝ g) c e e) 0 := by
      have h5 := h3.clm_apply (hasDerivAt_const (0 : ℝ) e)
      simpa using h5
    exact h4.deriv
  have hcont : ContinuousAt (fun t : ℝ => g (c + t • e)) 0 := by
    have h3 : ContinuousAt g (c + (0 : ℝ) • e) := by simpa using hg.continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => c + t • e) h3 hline.continuousAt
  -- back from the line to the space
  have hback : (fun t : ℝ => g (c + t • e)) ∘ (fun y : E => L.symm (y - c)) = g := by
    funext y
    simp only [Function.comp_apply]
    rw [← hL, L.apply_symm_apply, add_sub_cancel]
  have hψ : ContinuousAt (fun y : E => L.symm (y - c)) c := by fun_prop
  have hψc : (fun y : E => L.symm (y - c)) c = 0 := by simp
  rcases lt_or_gt_of_ne hBe with hneg | hpos
  · right
    refine ⟨?_, fun u hu => ?_⟩
    · have h4 : IsLocalMax (fun t : ℝ => g (c + t • e)) ((fun y : E => L.symm (y - c)) c) := by
        rw [hψc]
        exact isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg) hd0 hcont
      have h5 := IsLocalMax.comp_continuous (g := fun y : E => L.symm (y - c)) (b := c) h4 hψ
      rwa [hback] at h5
    · obtain ⟨s, rfl⟩ := hspan u
      have hs : s ≠ 0 := fun h => hu (by rw [h, zero_smul])
      rw [hsq]
      exact mul_neg_of_pos_of_neg (by positivity) hneg
  · left
    refine ⟨?_, fun u => ?_⟩
    · have h4 : IsLocalMin (fun t : ℝ => g (c + t • e)) ((fun y : E => L.symm (y - c)) c) := by
        rw [hψc]
        exact isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hd0 hcont
      have h5 := IsLocalMin.comp_continuous (g := fun y : E => L.symm (y - c)) (b := c) h4 hψ
      rwa [hback] at h5
    · obtain ⟨s, rfl⟩ := hspan u
      rw [hsq]
      positivity

end SecondDerivative
