/-
Heegaard diagrams with a complex structure read on a copy of the surface.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric

/-!
# Diagrams on a biholomorphic copy of their surface

A complex structure `ι : S → M` on a Heegaard surface followed by a biholomorphism `σ : S₀ → S`
is again one, as velocities of curves are multiplied by non-zero complex numbers and the sign of
a frame is kept.  So a diagram with a complex structure may be read on any copy of its surface.

## Main results

* `FloerAnalysis.INV.velocity_comp`: velocities under a biholomorphism.
* `FloerAnalysis.INV.isComplexHeegaardDiagram_comp`: the diagram on the copy.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer Set

namespace FloerAnalysis.INV

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (σ : S₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)

omit [RiemannSurface S₀] [RiemannSurface S] in
/-- A velocity that does not vanish is multiplied by the derivative. -/
theorem velocity_comp {c : Circle → S₀} (hc : Continuous c) {s : Circle}
    (hv : velocity c s ≠ 0) :
    velocity (σ ∘ c) s = Transport.derivFactor σ (c s) * velocity c s := by
  have hd : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 :=
    differentiableAt_of_deriv_ne_zero hv
  have hr : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    (hc.comp (continuous_const.mul Circle.exp.continuous)).continuousAt
  have h := Transport.hasFDerivAt_chart_comp
    (σ.mdifferentiable (by simp) (c s)) (r := fun θ : ℝ => c (s * Circle.exp θ)) (z₀ := 0)
    (by simp) hr hd.hasDerivAt.hasFDerivAt
  exact h.hasDerivAt.deriv.trans (by simp [velocity])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- A complex structure on a Heegaard surface read on a copy. -/
theorem isSurfaceComplexStructure_comp (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure o g H₁ H₂ (ι ∘ σ) where
  isHeegaardSplitting := h.isHeegaardSplitting
  isEmbedding := h.isEmbedding.comp σ.toHomeomorph.isEmbedding
  contMDiff := h.contMDiff.comp (Transport.realMap σ).contMDiff
  injective_mfderiv x := by
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (ι ∘ Transport.realMap σ) x)
    rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      ((Transport.realMap σ).contMDiff.mdifferentiable (by simp) _)]
    exact (h.injective_mfderiv _).comp (ModuliTransport.mfderiv_injective _ x)
  range_eq := by rw [(show Function.Surjective σ from σ.surjective).range_comp, h.range_eq]
  frame c c' s t ε hc hc' hx := by
    have hs : σ (c s) = σ (c' t) := by
      obtain ⟨-, -, -, -, -, ψ, -, -, -, h0, h0', -⟩ := hx
      exact h.isEmbedding.injective (h0.symm.trans h0')
    have hι := h.isEmbedding.comp σ.toHomeomorph.isEmbedding
    have hcc : Continuous c := hι.continuous_iff.2 hx.2.1.continuous
    have hcc' : Continuous c' := hι.continuous_iff.2 hx.2.2.1.continuous
    have hd : Transport.derivFactor σ (c s) ≠ 0 := Transport.derivFactor_ne_zero σ _
    have h1 := h.frame (σ ∘ c) (σ ∘ c') s t ε
      (by rw [velocity_comp σ hcc hc]; exact mul_ne_zero hd hc)
      (by rw [velocity_comp σ hcc' hc']; exact mul_ne_zero (Transport.derivFactor_ne_zero σ _) hc')
      hx
    rw [velocity_comp σ hcc hc, velocity_comp σ hcc' hc', ← σ.injective hs, map_mul,
      mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul,
      mul_left_comm] at h1
    exact pos_of_mul_pos_right h1 (Complex.normSq_nonneg _)

variable {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- A diagram with a complex structure read on a copy of its surface. -/
theorem isComplexHeegaardDiagram_comp (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsComplexHeegaardDiagram o g k H₁ H₂ α β w (ι ∘ σ) :=
  { h with complexStructure := isSurfaceComplexStructure_comp σ h.complexStructure }

end FloerAnalysis.INV
