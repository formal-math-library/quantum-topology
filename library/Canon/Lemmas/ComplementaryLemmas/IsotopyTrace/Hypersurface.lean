import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local equations of parametrised hypersurfaces

A set that is near a point `G e₀` the image under a local diffeomorphism `G` of the zeros of a
linear form is near this point the zero set of a smooth function with nonzero differential.

## Main result

* `ComplementaryLemmas.exists_equation_of_parametrisation`: the equation.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComplementaryLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The equation of a parametrised hypersurface.** Let `G` be smooth with invertible differential
at `e₀`. If a set `S` consists near `G e₀` of the points `G e` with `e` near `e₀` and `l e = 0`,
then it is there the zero set of a smooth function with nonzero differential. -/
theorem exists_equation_of_parametrisation {G : E → F} (hG : ContDiff ℝ ∞ G) {e₀ : E}
    (hG' : Function.Bijective (fderiv ℝ G e₀)) {l : E →L[ℝ] ℝ} (hl : l ≠ 0) {S : Set F}
    (h₁ : ∀ᶠ e in 𝓝 e₀, l e = 0 → G e ∈ S)
    (h₂ : ∀ J ∈ 𝓝 e₀, ∀ᶠ q in 𝓝 (G e₀), q ∈ S → ∃ e ∈ J, l e = 0 ∧ G e = q) :
    ∃ (V : Set F) (g : F → ℝ), IsOpen V ∧ G e₀ ∈ V ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ V, fderiv ℝ g q ≠ 0) ∧ S ∩ V = {q ∈ V | g q = 0} := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let A : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ G e₀ : E →ₗ[ℝ] F) hG').toContinuousLinearEquiv
  have hA : HasFDerivAt G (A : E →L[ℝ] F) e₀ :=
    (hG.differentiable (by simp) e₀).hasFDerivAt
  let e := (hG.contDiffAt (x := e₀)).toOpenPartialHomeomorph G hA (by simp)
  have hsource : e₀ ∈ e.source :=
    (hG.contDiffAt (x := e₀)).mem_toOpenPartialHomeomorph_source hA (by simp)
  have htarget : G e₀ ∈ e.target :=
    (hG.contDiffAt (x := e₀)).image_mem_toOpenPartialHomeomorph_target hA (by simp)
  have hcoe : ∀ x, e x = G x := fun x => rfl
  have hsymm : e.symm (G e₀) = e₀ := e.left_inv hsource
  have hcont : Tendsto e.symm (𝓝 (G e₀)) (𝓝 e₀) := by
    simpa only [hsymm] using (e.continuousAt_symm htarget).tendsto
  have hinv : ∀ᶠ x in 𝓝 e₀, ∃ B : E ≃L[ℝ] F, (B : E →L[ℝ] F) = fderiv ℝ G x :=
    (hG.continuous_fderiv (by simp)).continuousAt.eventually (ContinuousLinearEquiv.nhds A)
  have hsm : ∀ᶠ q in 𝓝 (G e₀), ContDiffAt ℝ ∞ (fun q => l (e.symm q)) q := by
    filter_upwards [e.open_target.mem_nhds htarget, hcont.eventually hinv] with q hq ⟨B, hB⟩
    refine l.contDiff.contDiffAt.comp q (e.contDiffAt_symm hq (f₀' := B) ?_ hG.contDiffAt)
    rw [hB]
    exact (hG.differentiable (by simp) _).hasFDerivAt
  obtain ⟨g, hg, hgl⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hsm
  have hg0 : fderiv ℝ g (G e₀) ≠ 0 := fun h0 => hl (by
    have h1 : HasFDerivAt (fun q => l (e.symm q)) (0 : F →L[ℝ] ℝ) (G e₀) :=
      (h0 ▸ (hg.differentiable (by simp) _).hasFDerivAt).congr_of_eventuallyEq hgl.symm
    have h2 : HasFDerivAt (fun x => l (e.symm (e x))) ((0 : F →L[ℝ] ℝ) ∘L (A : E →L[ℝ] F)) e₀ :=
      h1.comp e₀ hA
    have h3 : HasFDerivAt (fun x => l (e.symm (e x))) l e₀ :=
      l.hasFDerivAt.congr_of_eventuallyEq (by
        filter_upwards [e.open_source.mem_nhds hsource] with x hx
        rw [e.left_inv hx])
    rw [h3.unique h2, ContinuousLinearMap.zero_comp])
  have key : ∀ᶠ q in 𝓝 (G e₀), fderiv ℝ g q ≠ 0 ∧ (q ∈ S ↔ g q = 0) := by
    filter_upwards [(hg.continuous_fderiv (by simp)).continuousAt.eventually_ne hg0, hgl,
      e.open_target.mem_nhds htarget, hcont.eventually h₁,
      h₂ _ (e.open_source.mem_nhds hsource)] with q hq1 hq2 hq3 hq4 hq5
    refine ⟨hq1, fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨x, hx, hx0, rfl⟩ := hq5 hq
      rw [hq2, ← hcoe, e.left_inv hx, hx0]
    · have h := hq4 (hq2.symm.trans hq)
      rwa [← hcoe, e.right_inv hq3] at h
  obtain ⟨V, hV, hVo, hV0⟩ := mem_nhds_iff.1 key
  exact ⟨V, g, hVo, hV0, hg, fun q hq => (hV hq).1,
    Set.ext fun q => ⟨fun h => ⟨h.2, (hV h.2).2.1 h.1⟩, fun h => ⟨(hV h.1).2.2 h.2, h.1⟩⟩⟩

end ComplementaryLemmas
