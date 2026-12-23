/-
A field of the class of a constant field has spinors off the trajectories of its balls.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.PushOff
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Spinors off the trajectories

Let the field of a generator for some compatible field and balls be homologous to a field which
is constant in a trivialisation of the tangent bundle.  The change of the field can be pushed
into small neighbourhoods of the trajectories in their balls, so on every compact set which
misses the closed trajectories the gradient-like field itself, read in the trivialisation, is
homotopic to a constant and lifts to spinors.

## Main results

* `FloerAnalysis.SpinClass.exists_spinor_off_trajectories`: the lift.
-/

open scoped Manifold ContDiff Topology
open Set Filter PoleDegree HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis

namespace SpinClass

variable {M : Type*} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M} {x : Fin g → M}
  {w v u₀ : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Spinors off the trajectories.**  If the field of a generator is homologous to a field of
constant coordinates in a trivialisation, then on a compact set missing the closed trajectories
of the tuple and of the base point the compatible field has a lift to spinors. -/
theorem exists_spinor_off_trajectories
    (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) (hLi : ∀ q, Function.Injective (L q))
    (hLc : Continuous fun p : TangentBundle (𝓡 3) M => L p.1 p.2)
    (hw : IsCompatibleField H₁ H₂ α β w) (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : SpinBalls.IsBallChange w z x v)
    (hu₀ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u₀) {c₀ : ℝ × ℂ}
    (hc₀ : ∀ q, L q (u₀ q) = c₀)
    (hclass : Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk u₀ hu₀)
    {P : Set M} (hP : IsCompact P)
    (hoff : ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = z ∨ ∃ k, γ 0 = x k) →
      Disjoint P (closure (range γ))) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s P ∧ ∀ q ∈ P, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0 := by
  obtain ⟨u, hur, hu, huP⟩ :=
    SpinBalls.exists_eqOn_compact hw σ τ hxα hxβ hz hv hball hP hoff
  obtain ⟨-, -, γ₀, -, -, -, -, -, ⟨hγ₀, hz₀, -⟩, -⟩ := hball
  obtain ⟨F, hF, hF0, hF1⟩ :=
    (Quotient.exact (hu.trans hclass) : SmoothEulerStructure.Homologous (𝓡 3) u u₀) z
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hF hF0 hF1
  have hzP : ∀ q ∈ P, q ∈ (univ : Set M) \ {z} := fun q hq => ⟨mem_univ q, fun h =>
    disjoint_left.1 (hoff γ₀ hγ₀ (Or.inl hz₀)) hq
      (subset_closure ⟨0, hz₀.trans h.symm⟩)⟩
  have hc₀0 : c₀ ≠ 0 := fun e => hu₀.2.1 z (hLi z (by rw [hc₀, e, map_zero]))
  obtain ⟨s₀, hs₀, hs₀p⟩ := exists_hasPoleDegree_lift (f := fun _ : ℂ => c₀) continuousOn_const
    fun _ _ => hc₀0
  have hmem0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨s, hs, hsp, -⟩ := exists_lift_rel hP
    (f := fun p : ℝ × M => L p.2 (F p.1 p.2))
    (hLc.comp_continuousOn (hF.mono (prod_mono le_rfl hzP)))
    (fun p hp e => (hF0 p.1 hp.1 p.2 (hzP _ hp.2)).1 (hLi _ (e.trans (map_zero _).symm)))
    (s₁ := fun _ => s₀ 0) continuousOn_const
    fun q hq => by
      show IsSpinor (L q (F 1 q)) _ ∧ _
      rw [(hF1 q (hzP q hq)).2, hc₀]
      exact hs₀p 0 hmem0
  refine ⟨s, hs, fun q hq => ?_⟩
  have h := hsp q hq
  rw [(hF1 q (hzP q hq)).1] at h
  exact huP q hq ▸ h

end SpinClass

end FloerAnalysis
