/-
Transverse meetings give non-degenerate connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.PairSplit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.ConeKernel

/-!
# Non-degeneracy from a cone

An exact cone which has the Hessian at a connection for its roll-up, and an injective finite part
between spaces of equal dimensions, leaves only parallel functions in the kernel of the Hessian:
the connection is non-degenerate.

## Main results

* `FarTopology.InstantonClosed.Casson.isNondegenerate_of_cone`.
-/

open Module InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [FiniteDimensional ℝ F₀] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [FiniteDimensional ℝ F₃] {P : PerturbationFamily e} {π : P.Element} {A : Form M}

/-- **A connection under an exact cone with injective finite part is non-degenerate.** -/
theorem isNondegenerate_of_cone (hA : IsConnection A)
    (c : ConeData (functionFields e) (formFields e) F₀ F₁ F₂ F₃)
    (hcH : ∀ u, splitFields e (hessianEnd P π hA u) = c.hessian (splitFields e u))
    (hex : c.IsExact) (hT : Function.Injective c.corner)
    (hdim : finrank ℝ (F₂ × F₀) = finrank ℝ (F₁ × F₃)) : IsNondegenerate P π A := by
  intro u hu hH
  set v := ofPair e u hu
  have hv : hessianEnd P π hA v = 0 := toPair_injective <| by
    rw [toPair_hessianEnd, toPair_ofPair, hH, map_zero]
  obtain ⟨h2, hd⟩ := hex.snd_eq_zero_of_hessian_eq_zero hT hdim
    (y := splitFields e v) (by rw [← hcH, hv, map_zero])
  simp only [splitFields_apply] at h2 hd
  have hgd : gaugeEnd hA (functionProj v) = c.d (functionProj v) := by
    have h := hcH v
    rw [splitFields_hessianEnd, splitFields_apply, ConeData.hessian_apply, h2] at h
    simpa using congrArg Prod.snd h
  refine ⟨?_, ?_⟩
  · have h : (toPair (formProj v : PairFields e)).2 = 0 := by simp [h2]
    simpa [formProj, toPair_formPart, v] using h
  · have h : (toPair (gaugeEnd hA (functionProj v) : PairFields e)).2 = 0 := by simp [hgd, hd]
    rwa [gaugeEnd_functionProj, toPair_ofPair] at h

end FarTopology.InstantonClosed.Casson

end
