import Canon.NumberTheory.Automorphic.ArthurClassification.Local
import Mathlib.Topology.CompactOpen

/-!
# Induced representations on discrete spaces

For a representation on a discrete space the radical is the intersection of all maximal proper
subrepresentations. If `V` is discrete and `P \ G` compact, then the space of the representation
induced from `V` is discrete.
-/

open scoped Topology

noncomputable section

namespace ComplementaryLemmas

/-- The continuous functions on a compact space with values in a discrete space form a discrete
space. -/
theorem discreteTopology_continuousMap {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] : DiscreteTopology C(X, Y) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  have h : ({f} : Set C(X, Y)) =
      ⋂ y ∈ Set.range f, {h : C(X, Y) | Set.MapsTo h (f ⁻¹' {y}) {y}} := by
    refine Set.Subset.antisymm ?_ fun h hh => ContinuousMap.ext fun x => ?_
    · rintro _ rfl
      exact Set.mem_iInter₂.2 fun y _ x hx => hx
    · exact Set.mem_iInter₂.1 hh (f x) ⟨x, rfl⟩ rfl
  rw [h]
  exact (isCompact_range f.continuous).finite_of_discrete.isOpen_biInter fun y _ =>
    ContinuousMap.isOpen_setOfPred_mapsTo
      ((isClosed_discrete {y}).preimage f.continuous).isCompact (isOpen_discrete {y})

/-- If `V` is discrete and `G = P C` for a compact set `C`, then the space of the representation
induced from `V` is discrete. -/
theorem discreteTopology_inducedSpace {G M V : Type*} [Group G] [TopologicalSpace G] [Group M]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V] {i : M →* G} {U : Set G} {χ : M → ℂ}
    {σ : Representation ℂ M V} {C : Set G} (hC : IsCompact C)
    (h : ∀ g, ∃ m, ∃ u ∈ U, ∃ c ∈ C, g = i m * u * c) :
    DiscreteTopology (Representation.inducedSpace i U χ σ) := by
  have := isCompact_iff_compactSpace.1 hC
  have := discreteTopology_continuousMap (X := C) (Y := V)
  refine DiscreteTopology.of_continuous_injective
    (f := fun f : Representation.inducedSpace i U χ σ => f.1.restrict C)
    ((ContinuousMap.continuous_restrict C).comp continuous_subtype_val) fun a b hab => ?_
  refine Subtype.ext (ContinuousMap.ext fun g => ?_)
  obtain ⟨m, u, hu, c, hc, rfl⟩ := h g
  rw [a.2.1 m u hu, b.2.1 m u hu]
  exact congrArg (fun v => χ m • σ m v) (DFunLike.congr_fun hab ⟨c, hc⟩)

/-- On a discrete space the radical is the intersection of the maximal proper subrepresentations. -/
theorem mem_radical_iff {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [DiscreteTopology V] {ρ : Representation ℂ G V} {v : V} :
    v ∈ ρ.radical ↔ ∀ W : Subrepresentation ρ, IsCoatom W → v ∈ W := by
  simp only [Representation.radical, Submodule.mem_iInf]
  refine forall_congr' fun W => imp_congr ⟨fun h => ⟨h.1.1, fun W' hW' => ?_⟩, fun h =>
    ⟨⟨h.1, isClosed_discrete _⟩, fun W' hW' hle => ?_⟩⟩ Iff.rfl
  · by_contra hne
    exact hW'.not_ge (h.2 ⟨hne, isClosed_discrete _⟩ hW'.le)
  · exact (hle.eq_or_lt.resolve_right fun hlt => hW'.1 (h.2 _ hlt)).ge

end ComplementaryLemmas
