/-
The gradient inequality for gradients of degree two.
-/
import Canon.Lemmas.Analysis.GradientInequality.Hilbert

/-!
# The gradient inequality for gradients of degree two

A polynomial map of degree two from a Banach space to a Hilbert space that contains it is a
gradient if its derivative is symmetric at every point.  The function is then a polynomial of degree
three, and the inequality of Łojasiewicz and Simon holds for it.

## Main results

* `SpectralFlow.CompactResolvent.exists_isLittleO_quadratic`: the function and the inequality.
* `SpectralFlow.CompactResolvent.exists_abs_sub_le_quadratic`: the same on a subspace.
-/

open Asymptotics Filter
open scoped RealInnerProductSpace Topology

namespace SpectralFlow.CompactResolvent

/-- **The gradient inequality for a gradient of degree two.** -/
theorem exists_isLittleO_quadratic {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {j : X →L[ℝ] H} {G : X → H} {a : H} {L : X →L[ℝ] H} {Q : X →L[ℝ] X →L[ℝ] H}
    (hG : ∀ x, G x = a + L x + Q x x)
    (hs : ∀ x v w, ⟪L v + Q x v + Q v x, j w⟫ = ⟪j v, L w + Q x w + Q w x⟫) {x₀ : X}
    (h0 : G x₀ = 0) (hT : CompactResolvent j (L + Q x₀ + Q.flip x₀)) :
    ∃ f : X → ℝ, (∀ x, HasFDerivAt f (innerSL ℝ (G x) ∘L j) x) ∧
      (fun x => f x - f x₀) =o[𝓝 x₀] G := by
  obtain rfl : G = fun x => a + L x + Q x x := funext hG
  have hL (v w : X) : ⟪L v, j w⟫ = ⟪j v, L w⟫ := by simpa using hs 0 v w
  have hQ (v w : X) : ⟪Q v w + Q w v, j v⟫ = 2 * ⟪Q v v, j w⟫ := by
    have h1 := hs v w v
    rw [add_assoc, add_assoc, inner_add_left, inner_add_right, hL, add_right_inj, ← two_smul ℝ,
      real_inner_smul_right, real_inner_comm (Q v v)] at h1
    exact h1
  let f : X → ℝ := fun x => ⟪a, j x⟫ + 1 / 2 * ⟪L x, j x⟫ + 1 / 3 * ⟪Q x x, j x⟫
  have hf (x : X) : HasFDerivAt f (innerSL ℝ (a + L x + Q x x) ∘L j) x := by
    have h1 := j.hasFDerivAt (x := x)
    have h2 := (((hasFDerivAt_const a x).inner ℝ h1).add
      ((L.hasFDerivAt.inner ℝ h1).const_mul (1 / 2))).add
        (((Q.hasFDerivAt.clm_apply (hasFDerivAt_id x)).inner ℝ h1).const_mul (1 / 3))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h3 := hQ x w
    have h4 : ⟪L w, j x⟫ = ⟪L x, j w⟫ := (hL w x).trans (real_inner_comm _ _)
    simp [inner_add_left] at h3 ⊢
    linarith
  have hd : HasFDerivAt (fun x => a + L x + Q x x) (L + Q x₀ + Q.flip x₀) x₀ := by
    refine ((L.hasFDerivAt.const_add a).add
      (Q.hasFDerivAt.clm_apply (hasFDerivAt_id x₀))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w => by simp [add_assoc]
  have hQa : ContDiff ℝ ⊤ fun x => Q x x := Q.contDiff.clm_apply contDiff_id
  have hGa : ContDiff ℝ ⊤ fun x => a + L x + Q x x := (contDiff_const.add L.contDiff).add hQa
  have hfa : ContDiff ℝ ⊤ f := ((contDiff_const.inner ℝ j.contDiff).add
    (contDiff_const.mul (L.contDiff.inner ℝ j.contDiff))).add
      (contDiff_const.mul (hQa.inner ℝ j.contDiff))
  exact ⟨f, hf, isLittleO_gradient hfa.contDiffAt.analyticAt hGa.contDiffAt.analyticAt
    (.of_forall hf) h0 (hd.fderiv ▸ hT)⟩

/-- The gradient inequality on a subspace, for instance on the smooth elements. -/
theorem exists_abs_sub_le_quadratic {X H V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] X) {j : X →L[ℝ] H} {a : H} {L : X →L[ℝ] H}
    {Q : X →L[ℝ] X →L[ℝ] H} (hL : CompactResolvent j L)
    (hs : ∀ x v w, ⟪Q x v + Q v x, j w⟫ = ⟪j v, Q x w + Q w x⟫) {v₀ : V}
    (h0 : a + L (J v₀) + Q (J v₀) (J v₀) = 0) (hc : IsCompactOperator (Q (J v₀) + Q.flip (J v₀))) :
    ∃ f : V → ℝ, (∀ v w (s : ℝ), HasDerivAt (fun s : ℝ => f (v + s • w))
      ⟪a + L (J (v + s • w)) + Q (J (v + s • w)) (J (v + s • w)), j (J w)⟫ s) ∧
      ∀ ε > 0, ∃ ρ > 0, ∀ v, ‖J (v - v₀)‖ ≤ ρ →
        |f v - f v₀| ≤ ε * ‖a + L (J v) + Q (J v) (J v)‖ := by
  obtain ⟨f, hf, hfo⟩ := exists_isLittleO_quadratic (a := a) (x₀ := J v₀) (fun _ => rfl)
    (fun x v w => by rw [add_assoc, add_assoc, inner_add_left, inner_add_right, hL.symm, hs])
    h0 (by rw [add_assoc]; exact hL.add hc fun v w => hs _ v w)
  refine ⟨fun v => f (J v), fun v w s => ?_, fun ε hε => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => J (v + s • w)) (J w) s := by
      simpa using ((hasDerivAt_id s).smul_const (J w)).const_add (J v)
    exact (hf _).comp_hasDerivAt s h1
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hfo.def hε)
    refine ⟨δ / 2, half_pos hδ, fun v hv => h ?_⟩
    rw [dist_eq_norm, ← map_sub]
    linarith

end SpectralFlow.CompactResolvent
