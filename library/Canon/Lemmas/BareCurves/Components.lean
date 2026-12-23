/-
The components of the domains of tame maps.
-/
import Canon.Lemmas.BareCurves.CompactPrimitives
import Canon.Lemmas.BareCurves.Monotonicity
import Canon.Lemmas.StatementNotions.CurveArea.EulerComponents

/-!
# The components of tame maps

By monotonicity each component of a tame map in a compact set has an image, and an area, of at least
a given size.  So the area bounds the number of components and the Euler characteristic from above.

## Main results

* `BareCurves.exists_le_norm_sub`: the size of the images of the components.
* `BareCurves.exists_forall_mul_card_le`: the number of components.
-/

open AlgebraicTopology Manifold MeasureTheory Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **No small components**: the images of the components of tame maps in a compact set have at
least a given size. -/
theorem exists_le_norm_sub {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C : ℝ) :
    ∃ δ > 0, ∀ u : BareMap (range i), IsTameMap σ u w C → (∀ p, u.toFun p ∈ K) →
      ∀ p, ∃ q ∈ connectedComponent p, δ ≤ ‖w (u.toFun q) - w (u.toFun p)‖ := by
  obtain ⟨r, hr, C', h⟩ := exists_forall_hasPrimitiveNear hw hi hc hK
  exact ⟨r, hr, fun u hu huK p => hu.exists_le_norm_sub hw.contMDiff hw.isEmbedding.injective
    (h _ (huK p))⟩

/-- **Few components**: tame maps in a compact set have few components, and their Euler
characteristic is bounded above. -/
theorem exists_forall_mul_card_le {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C : ℝ) : ∃ ħ > 0, ∀ u : BareMap (range i), IsTameMap σ u w C →
      (∀ p, u.toFun p ∈ K) → ħ * eulerCharacteristic u.carrier ≤ area u σ ∧
        ħ * Nat.card (ConnectedComponents u.carrier) ≤ area u σ := by
  obtain ⟨r, hr, C', hKr⟩ := exists_forall_hasPrimitiveNear hw hi hc hK
  obtain ⟨c, hc0, hcV⟩ := exists_forall_mul_sq_le E X V (max C C')
  refine ⟨c * r ^ 2 / 2, by positivity, fun u hu huK => ?_⟩
  obtain ⟨μ, hμ⟩ := hu.exists_isAreaMeasure
  have := hμ.1
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨hfin, hχ⟩ := StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card u.carrier
  have := Fintype.ofFinite (ConnectedComponents u.carrier)
  have h1 : ∀ x : ConnectedComponents u.carrier,
      c * r ^ 2 ≤ μ.real ((↑) ⁻¹' {x}) := fun x => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [connectedComponents_preimage_singleton]
    rcases hcV σ _ w u μ (connectedComponent p) p r hw.contMDiff (hu.mono (le_max_left _ _)) hμ
      isOpen_connectedComponent mem_connectedComponent hr (fun q hq => absurd hq (by
        simp [IsClopen.frontier_eq ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩]))
      ((hKr _ (huK p)).of_near (le_max_right _ _) (by simp)) with h | h
    · exact h.trans (measureReal_mono fun q hq => hq.1)
    · obtain ⟨q, hq, hqp⟩ := u.isBare p
      refine absurd (hw.isEmbedding.injective (h q ?_)) hqp
      rwa [isPreconnected_connectedComponent.connectedComponentIn mem_connectedComponent]
  have h2 : c * r ^ 2 * Nat.card (ConnectedComponents u.carrier) ≤ area u σ := by
    rw [← hμ.real_univ, Nat.card_eq_fintype_card, mul_comm, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum Finset.univ _ _ fun x _ => h1 x).trans_eq ?_
    rw [sum_measureReal_preimage_singleton _ fun x _ => ?_, Finset.coe_univ, preimage_univ]
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent.measurableSet
  have h3 : 0 ≤ c * r ^ 2 * Nat.card (ConnectedComponents u.carrier) := by positivity
  refine ⟨le_trans ?_ h2, by linarith⟩
  have h4 : (eulerCharacteristic u.carrier : ℝ) ≤ 2 * Nat.card (ConnectedComponents u.carrier) := by
    exact_mod_cast hχ
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

end BareCurves
