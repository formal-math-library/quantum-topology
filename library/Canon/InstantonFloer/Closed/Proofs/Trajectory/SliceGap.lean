/-
A non-degenerate connection gives a gap of the Hessian on one-forms.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianEnd
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# The gap on one-forms

At a non-degenerate connection every smooth pair in the kernel of the extended Hessian has
vanishing one-form, so a pair with vanishing function part is orthogonal to the kernel and the
Hessian is bounded below on it.  This is the hypothesis of the decay of slowly moving solutions,
and it holds at irreducible and reducible non-degenerate connections alike.

## Main results

* `FarTopology.InstantonClosed.exists_gap_of_isNondegenerate`: the bound below.
* `FarTopology.InstantonClosed.exists_decay_near_of_isNondegenerate`: the decay it gives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} (P : PerturbationFamily e) {π : P.Element}

/-- **The gap at a non-degenerate connection.**  The extended Hessian is bounded below in square
mean on the smooth pairs with vanishing function part. -/
theorem exists_gap_of_isNondegenerate {γ : Form M} (hγ : IsConnection γ)
    (hnd : IsNondegenerate P π γ) :
    ∃ C > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
        C * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x
          ∂Manifold.frameVolume e.toFun := by
  set T := hessianEnd P π hγ
  obtain ⟨m, hm, -, hb⟩ :=
    (solvableOperator_hessianEnd P π hγ).toRegularOperator.exists_lt_norm_sub_of_orthogonal 0 0
  refine ⟨(m ^ 2)⁻¹, by positivity, fun u hu h0 => ?_⟩
  set v := ofPair e u hu
  have hv : v ∈ (SpectralFlow.spectralSubspace (T.toPMap ⊤) (Icc (0 - 0 : ℝ) (0 + 0)))ᗮ := by
    rw [sub_zero, add_zero, SpectralFlow.spectralSubspace_Icc_self,
      SpectralFlow.eigenspace_toPMap, Submodule.mem_orthogonal]
    intro z hz
    have hz' : hessian P π γ (toPair z) = 0 := by
      rw [← toPair_hessianEnd P π hγ, Module.End.mem_eigenspace_iff.1 hz, zero_smul, map_zero]
    have h2 := (hnd _ (isSmoothPair_toPair z) hz').1
    rw [inner_eq_integral_pairInner, toPair_ofPair]
    simp [pairInner, h0, h2]
  have h := hb v hv
  rw [zero_smul, sub_zero] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg v)) h 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner, toPair_hessianEnd,
    toPair_ofPair] at hsq
  rw [le_inv_mul_iff₀ (by positivity)]
  exact hsq

variable {P} in
/-- **Decay in square mean near a non-degenerate connection**, reducible or not. -/
theorem exists_decay_near_of_isNondegenerate {γ : Form M} (hγ : IsConnection γ)
    (hnd : IsNondegenerate P π γ) :
    ∃ R > 0, ∃ r > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      (∀ t, formVelocity A t = vectorField P π (A t)) → ∀ a b,
        (∀ q ∈ Icc a b, ∀ i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          ∀ t ∈ Icc a b, l2Inner e (formVelocity A t) (formVelocity A t) ≤
            l2Inner e (formVelocity A a) (formVelocity A a) * Real.exp (-r * (t - a)) +
            l2Inner e (formVelocity A b) (formVelocity A b) * Real.exp (-r * (b - t)) := by
  obtain ⟨C, hC, hgap⟩ := exists_gap_of_isNondegenerate P hγ hnd
  obtain ⟨R, hR, r, hr, h⟩ := exists_decay_near hγ hC hgap
  exact ⟨R, hR, r, hr, fun A hA hA' hflow a b => h A hA hA' a b fun q _ => hflow q⟩

end FarTopology.InstantonClosed
