/-
The path distance of a hyperbolic 3-manifold under maps of hyperbolic structures, and completeness.
-/
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient

/-!
# The path distance of a hyperbolic 3-manifold

A map of hyperbolic structures is a continuous map that is an isometry near each point when it is
read in charts.  It preserves the lengths of paths, so it does not increase the distance
`Hyperbolic.DevelopingPair.hyperbolicEDist`, and an isomorphism of hyperbolic structures preserves
this distance.  A hyperbolic structure is complete, that is, its developing map is a covering map,
exactly when this distance makes the manifold a complete metric space, and exactly when all closed
balls of some positive radius are compact.

## Main results

* `Checks.HyperbolicPathDistance.hyperbolicEDist_map_le`
* `Checks.HyperbolicPathDistance.hyperbolicEDist_homeomorph`
* `Checks.HyperbolicPathDistance.isComplete_iff_exists_isCompact`
* `Checks.HyperbolicPathDistance.isComplete_iff_isMetricCompletion_id`
-/

open Filter Set Topology unitInterval
open scoped ENNReal

namespace Checks.HyperbolicPathDistance

open Hyperbolic

variable {X X' E E' Γ Γ' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]
  [TopologicalSpace E'] [Group Γ] [Group Γ'] [MulAction Γ E] [MulAction Γ' E']
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {e' : X' ≃ₜ MulAction.orbitRel.Quotient Γ' E'}

/-- A map of hyperbolic structures does not increase distances: it carries each path to a path of
the same length. -/
theorem hyperbolicEDist_map_le (P : DevelopingPair e) (P' : DevelopingPair e') {f : X → X'}
    (hf : Continuous f)
    (h : ∀ φ ∈ P.atlas, ∀ ψ ∈ P'.atlas, ∀ x ∈ φ.source, f x ∈ ψ.source →
      ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        ∀ᶠ y in 𝓝 x, ψ (f y) = g (φ y)) (x y : X) :
    P'.hyperbolicEDist (f x) (f y) ≤ P.hyperbolicEDist x y := by
  refine le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_
  have hπ := P.isQuotientCoveringMap_proj.continuous
  have hπ' := P'.isQuotientCoveringMap_proj.isCoveringMap
  let c : C(I, X') := ⟨fun t => f (e.symm (Quotient.mk _ (a t))),
    hf.comp (hπ.comp a.continuous)⟩
  obtain ⟨q, hq⟩ := P'.isQuotientCoveringMap_proj.surjective (c 0)
  let a' : C(I, E') := hπ'.liftPath c q hq.symm
  have ha : ∀ t, e'.symm (Quotient.mk _ (a' t)) = f (e.symm (Quotient.mk _ (a t))) :=
    congrFun (hπ'.liftPath_lifts c q hq.symm)
  refine iInf_le_of_le a' (iInf_le_of_le (by rw [ha, h0]) (iInf_le_of_le (by rw [ha, h1])
    (le_of_eq (eVariationOn_univ_eq_of_eventually_eq_isometry fun t => ?_))))
  obtain ⟨φ, hφ, ht⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ (a t)))
  obtain ⟨ψ, hψ, ht'⟩ := P'.exists_mem_atlas (e'.symm (Quotient.mk _ (a' t)))
  obtain ⟨g₁, h₁⟩ := P.dev_eventuallyEq φ hφ (a t) ht
  obtain ⟨g₂, h₂⟩ := P'.dev_eventuallyEq ψ hψ (a' t) ht'
  obtain ⟨g, hg⟩ := h φ hφ ψ hψ _ ht (ha t ▸ ht')
  refine ⟨fun z => g₂ (g (g₁.symm z)), g₂.isometry.comp (g.isometry.comp g₁.symm.isometry), ?_⟩
  filter_upwards [a.continuous.continuousAt.eventually h₁, a'.continuous.continuousAt.eventually h₂,
    (hπ.comp a.continuous).continuousAt.eventually hg] with s hs₁ hs₂ hs
  rw [hs₁, hs₂, ha, g₁.symm_apply_apply]
  exact congrArg g₂ hs

/-- An isomorphism of hyperbolic structures preserves distances. -/
theorem hyperbolicEDist_homeomorph (P : DevelopingPair e) (P' : DevelopingPair e') (f : X ≃ₜ X')
    (h : ∀ φ ∈ P.atlas, ∀ ψ ∈ P'.atlas, ∀ x ∈ φ.source, f x ∈ ψ.source →
      ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        ∀ᶠ y in 𝓝 x, ψ (f y) = g (φ y)) (x y : X) :
    P'.hyperbolicEDist (f x) (f y) = P.hyperbolicEDist x y := by
  refine le_antisymm (hyperbolicEDist_map_le P P' f.continuous h x y) ?_
  have key := hyperbolicEDist_map_le P' P f.symm.continuous (fun ψ hψ φ hφ z hz hz' => by
    obtain ⟨g, hg⟩ := h φ hφ ψ hψ (f.symm z) hz' (by rwa [f.apply_symm_apply])
    refine ⟨g.symm, (f.symm.continuous.continuousAt.eventually hg).mono fun w hw => ?_⟩
    rw [f.apply_symm_apply] at hw
    rw [hw, g.symm_apply_apply]) (f x) (f y)
  simpa only [f.symm_apply_apply] using key

/-- In a complete hyperbolic structure on a 3-manifold, every closed ball is contained in a compact
set. -/
theorem exists_isCompact_of_isComplete {P : DevelopingPair e} (h : P.IsComplete) (x : X) (r : ℝ) :
    ∃ K : Set X, IsCompact K ∧ {y | P.hyperbolicEDist x y < ENNReal.ofReal r} ⊆ K := by
  have := P.simplyConnectedSpace
  have : LocallyPathConnectedSpace Hyperbolic.UpperHalfSpace :=
    UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := h.locallyPathConnectedSpace
  obtain ⟨p, rfl⟩ := P.isQuotientCoveringMap_proj.surjective x
  obtain ⟨φ, hφ, -⟩ := h.exists_homeomorph_of_simplyConnected
    (Homeomorph.refl Hyperbolic.UpperHalfSpace).isCoveringMap p (P.dev p) rfl
  have hφ : ∀ q, φ q = P.dev q := congrFun hφ
  refine ⟨(fun z => e.symm (Quotient.mk _ (φ.symm z))) '' Metric.closedBall (P.dev p) r,
    (isCompact_closedBall _ _).image
      (P.isQuotientCoveringMap_proj.continuous.comp φ.symm.continuous), fun y hy => ?_⟩
  rw [mem_ofPred_eq, DevelopingPair.hyperbolicEDist] at hy
  simp only [iInf_lt_iff] at hy
  obtain ⟨a, h0, rfl, hlt⟩ := hy
  obtain ⟨γ, hγ⟩ := P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h0
  have hd := (eVariationOn.edist_le (fun t => P.dev (a t)) (mem_univ 0) (mem_univ 1)).trans_lt hlt
  have hp : γ⁻¹ • a 0 = p := (congrArg (γ⁻¹ • ·) hγ).symm.trans (inv_smul_smul γ p)
  refine ⟨P.dev (γ⁻¹ • a 1), Metric.mem_closedBall'.2 ?_, ?_⟩
  · rw [← hp, P.dev_apply, P.dev_apply, IsometryEquiv.dist_eq]
    rw [edist_dist] at hd
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hd).le
  · change e.symm (Quotient.mk _ (φ.symm (P.dev (γ⁻¹ • a 1)))) = _
    rw [← hφ, φ.symm_apply_apply]
    exact P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.2 ⟨γ⁻¹, rfl⟩

/-- A metric space in which the closed balls of one positive radius are compact is complete. -/
theorem completeSpace_of_isCompact_closedBall {α : Type*} [PseudoMetricSpace α] {ε : ℝ}
    (hε : 0 < ε) (h : ∀ x : α, IsCompact (Metric.closedBall x ε)) : CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu ε hε
  obtain ⟨x, -, hx⟩ := cauchySeq_tendsto_of_isComplete (h (u N)).isComplete
    (fun n => Metric.mem_closedBall.2 (hN (n + N) (Nat.le_add_left N n)).le)
    (hu.comp_tendsto (tendsto_add_atTop_nat N))
  exact ⟨x, (tendsto_add_atTop_iff_nat N).1 hx⟩

/-- The base of a developing pair is connected. -/
theorem connectedSpace (P : DevelopingPair e) : ConnectedSpace X :=
  have := P.simplyConnectedSpace
  P.isQuotientCoveringMap_proj.surjective.connectedSpace P.isQuotientCoveringMap_proj.continuous

/-- The closed balls of the path distance are those of a metric for the topology of the manifold,
with which the manifold is complete exactly when it is complete for the path distance. -/
theorem exists_metricSpace (P : DevelopingPair e) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      (∀ x y, m.toPseudoMetricSpace.toPseudoEMetricSpace.edist x y = P.hyperbolicEDist x y) ∧
      (@CompleteSpace X m.toUniformSpace ↔ CompleteSpace P.manifoldStructure.Metrized) := by
  have := connectedSpace P
  obtain ⟨m, hm, ht⟩ := P.manifoldStructure.exists_metricSpace
  have hd : ∀ x y, m.toPseudoMetricSpace.toPseudoEMetricSpace.edist x y =
      P.manifoldStructure.pathEDist x y := fun x y => (edist_dist x y).trans (hm x y)
  let i : X ≃ᵢ P.manifoldStructure.Metrized := ⟨Equiv.refl X, fun x y => (hd x y).symm⟩
  exact ⟨m, ht, fun x y => (hd x y).trans (P.pathEDist_manifoldStructure x y), i.completeSpace_iff⟩

/-- **Completeness by compact balls.** A hyperbolic structure on a 3-manifold is complete exactly
when there is a positive `ε` for which all closed balls of radius `ε` are compact. -/
theorem isComplete_iff_exists_isCompact (P : DevelopingPair e) :
    P.IsComplete ↔ ∃ ε > 0, ∀ x, IsCompact {y | P.hyperbolicEDist x y ≤ ENNReal.ofReal ε} := by
  obtain ⟨m, rfl, hm, hc⟩ := exists_metricSpace P
  have hball : ∀ (x : X) (ε : ℝ), 0 ≤ ε →
      {y | P.hyperbolicEDist x y ≤ ENNReal.ofReal ε} = Metric.closedBall x ε := fun x ε hε => by
    ext y
    rw [mem_ofPred_eq, ← hm, edist_dist, Metric.mem_closedBall', ENNReal.ofReal_le_ofReal_iff hε]
  constructor
  · intro h
    refine ⟨1, one_pos, fun x => ?_⟩
    obtain ⟨K, hK, hKs⟩ := exists_isCompact_of_isComplete h x 2
    refine hK.of_isClosed_subset (by rw [hball _ _ zero_le_one]; exact Metric.isClosed_closedBall)
      fun y hy => hKs (lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 one_lt_two))
  · rintro ⟨ε, hε, h⟩
    exact (MetricCompleteness.isComplete_iff P).2
      (hc.1 (completeSpace_of_isCompact_closedBall hε fun x => hball x ε hε.le ▸ h x))

/-- **Completeness as a metric space.** A hyperbolic structure on a 3-manifold is complete exactly
when its distance is the distance of a complete metric space. -/
theorem isComplete_iff_isMetricCompletion_id (P : DevelopingPair e) :
    P.IsComplete ↔ IsMetricCompletion P.hyperbolicEDist P.hyperbolicEDist id := by
  obtain ⟨m, rfl, hm, hc⟩ := exists_metricSpace P
  rw [MetricCompleteness.isComplete_iff, ← hc]
  constructor
  · exact fun h => ⟨inferInstance, hm, h, Function.surjective_id.denseRange, fun _ _ => rfl⟩
  · rintro ⟨m', hm', h, -, -⟩
    obtain rfl : m' = MetricSpace.toEMetricSpace :=
      EMetricSpace.ext (EDist.ext (funext₂ fun x y => (hm' x y).trans (hm x y).symm))
    exact h

end Checks.HyperbolicPathDistance
