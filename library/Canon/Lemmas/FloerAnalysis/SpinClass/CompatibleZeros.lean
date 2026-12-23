/-
The zeros of a compatible field of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists

/-!
# The zeros of a compatible field

A compatible field of a Heegaard diagram has its zeros at the ends of the trajectories through the
points of a generator and the basepoint.

## Main results

* `FloerAnalysis.SpinClass.exists_mem_closure_of_eq_zero`
-/

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Set Topology Filter
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {w : (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
  {x : Fin g → M}

/-- The zeros of a compatible field lie on the closed trajectories of a generator. -/
theorem exists_mem_closure_of_eq_zero (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ)
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i))
    (hzβ : ∀ j, z ∉ range (β j)) {y : M} (hy : w y = 0) : ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧
      γ 0 ∈ insert z (range x) ∧ y ∈ closure (range γ) := by
  have key : ∀ {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {w : (x : M) → TangentSpace (𝓡 3) x}
      (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ) (σ : Equiv.Perm (Fin g))
      (hxα : ∀ k, x k ∈ range (α (σ k))) (hz : z ∈ H₁ ∩ H₂) (hzα : ∀ i, z ∉ range (α i)) {y : M}
      (hy : w y = 0), y ∈ H₁ → ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧
        γ 0 ∈ insert z (range x) ∧ y ∈ closure (range γ) := by
    intro H₁ H₂ α β w hw hH σ hxα hz hzα y hy hy1
    obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
    have hcl : ∀ {q p : M}, Tendsto (fun t => F.Θ t q) atBot (𝓝 p) →
        p ∈ closure (range fun t => F.Θ t q) := fun h =>
      mem_closure_of_tendsto h (Eventually.of_forall fun t => mem_range_self t)
    obtain rfl | ⟨i, rfl⟩ := (F.zero_iff y (hFb.ge hy1)).1 hy
    · refine ⟨fun t => F.Θ t z, F.integral z, Or.inl (F.flow_zero z), hcl
        ((F.tendsto_atBot_of_level (hFl.ge hz)).resolve_right ?_)⟩
      rintro ⟨i, hi⟩
      exact hzα i ((hFc i).le hi)
    · refine ⟨fun t => F.Θ t (x (σ.symm i)), F.integral _, Or.inr ⟨σ.symm i, (F.flow_zero _).symm⟩,
        hcl ?_⟩
      have h := hxα (σ.symm i)
      rw [σ.apply_symm_apply, ← hFc] at h
      exact h.2
  obtain h1 | h2 := hH.ge (mem_univ y)
  · exact key hw hH σ hxα hz hzα hy h1
  · obtain ⟨γ, hγ, h0, hy'⟩ := key (isCompatibleField_neg hw) ((union_comm _ _).trans hH) τ hxβ
      ⟨hz.2, hz.1⟩ hzβ (neg_eq_zero.2 hy) h2
    have hr : range (fun t => γ (-t)) = range γ := (Equiv.neg ℝ).surjective.range_comp γ
    refine ⟨fun t => γ (-t), ?_, by simpa using h0, by rwa [hr]⟩
    have h := isMIntegralCurve_comp_neg hγ
    simpa only [neg_neg] using h

end FloerAnalysis.SpinClass
