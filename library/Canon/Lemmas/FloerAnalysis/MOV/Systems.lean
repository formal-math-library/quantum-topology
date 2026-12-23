/-
Systems of circles on a surface, joined by isotopies and handleslides that avoid marked points.
-/
import Canon.FloerAnalysis.Moves

/-!
# Systems of circles and their steps

A system is a family of disjoint smooth circles off a set of marked points which does not cut
the surface.  Two systems are joined when isotopies and handleslides avoiding the marked points
lead from one to the other through systems.  An exchange replaces one circle by a disjoint one so
that the marked points lie in one piece of the complement of all the circles involved.

## Main definitions

* `FloerAnalysis.MOV.IsSystem avoid γ`, `FloerAnalysis.MOV.IsExchange avoid γ γ'`.
* `FloerAnalysis.MOV.IsSystemStep avoid γ γ'`, `FloerAnalysis.MOV.SystemsJoined avoid γ γ'`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {avoid : Set X} {n : ℕ}
  {γ γ' γ'' : Fin n → Circle → X}

/-- The circles `γ` form a *system* off `avoid`: they are smoothly embedded, disjoint, miss
`avoid` and have a preconnected complement. -/
structure IsSystem (avoid : Set X) (γ : Fin n → Circle → X) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)
  disjoint : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))
  disjoint_avoid : ∀ i, Disjoint (range (γ i)) avoid
  isPreconnected_compl : IsPreconnected (⋃ i, range (γ i))ᶜ

/-- The system `γ'` has one circle exchanged for a circle disjoint from all those of `γ`, and
`avoid` lies in one piece of the complement of the circles of both. -/
def IsExchange (avoid : Set X) (γ γ' : Fin n → Circle → X) : Prop :=
  IsSystem avoid γ ∧ IsSystem avoid γ' ∧
    ∃ j, (∀ l, l ≠ j → range (γ' l) = range (γ l)) ∧ Disjoint (range (γ' j)) (range (γ j)) ∧
      ∃ C, IsPreconnected C ∧ avoid ⊆ C ∧
        Disjoint C ((⋃ i, range (γ i)) ∪ range (γ' j))

/-- One isotopy or one handleslide from a system to a system. -/
def IsSystemStep (avoid : Set X) (γ γ' : Fin n → Circle → X) : Prop :=
  IsSystem avoid γ ∧ IsSystem avoid γ' ∧
    (IsSmoothCircleIsotopy avoid γ γ' ∨ IsSmoothHandleslide avoid γ γ')

/-- Isotopies and handleslides lead from one system to the other. -/
def SystemsJoined (avoid : Set X) (γ γ' : Fin n → Circle → X) : Prop :=
  Relation.ReflTransGen (IsSystemStep avoid) γ γ'

/-- An exchange can be undone. -/
theorem IsExchange.symm (h : IsExchange avoid γ γ') : IsExchange avoid γ' γ := by
  obtain ⟨h₁, h₂, j, hl, hd, C, hC, hsub, hdis⟩ := h
  refine ⟨h₂, h₁, j, fun l hlj => (hl l hlj).symm, hd.symm, C, hC, hsub, hdis.mono_right ?_⟩
  refine union_subset (iUnion_subset fun i => ?_) ?_
  · rcases eq_or_ne i j with rfl | hi
    · exact subset_union_right
    · rw [hl i hi]
      exact subset_union_of_subset_left (subset_iUnion (fun i => range (γ i)) i) _
  · exact subset_union_of_subset_left (subset_iUnion (fun i => range (γ i)) j) _

/-- The stationary isotopy. -/
theorem IsSystem.isSmoothCircleIsotopy (h : IsSystem avoid γ)
    (hγ' : range (range ∘ γ') = range (range ∘ γ)) : IsSmoothCircleIsotopy avoid γ γ' :=
  ⟨fun i p => γ i p.2, fun i => (h.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl,
    hγ'.symm, fun _ _ => ⟨fun i => ⟨h.isSmoothEmbedding i, h.disjoint_avoid i⟩, h.disjoint⟩⟩

/-- An isotopy can be run backwards. -/
theorem isSmoothCircleIsotopy_symm (h : IsSmoothCircleIsotopy avoid γ γ') :
    IsSmoothCircleIsotopy avoid γ' γ := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨fun i p => F i (1 - p.1, p.2), fun i => (hF i).comp
    (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    by simpa using h1, by simpa using h0, fun t hmem => ht (1 - t) ⟨?_, ?_⟩⟩
  · linarith [hmem.2]
  · linarith [hmem.1]

/-- A handleslide can be undone. -/
theorem isSmoothHandleslide_symm (h : IsSmoothHandleslide avoid γ γ') :
    IsSmoothHandleslide avoid γ' γ := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  refine ⟨σ.symm, σ i, σ j, σ.injective.ne hij, fun l hlj => ?_, U, P, hU, hsub, hinj, hP, hdiff,
    havoid, fun l hli hlj => ?_, ?_⟩
  · have := hl (σ.symm l) fun hc => hlj (by rw [← hc, σ.apply_symm_apply])
    rwa [σ.apply_symm_apply, eq_comm] at this
  · have hli' : σ.symm l ≠ i := fun hc => hli (by rw [← hc, σ.apply_symm_apply])
    have hlj' : σ.symm l ≠ j := fun hc => hlj (by rw [← hc, σ.apply_symm_apply])
    have := hl _ hlj'
    rw [σ.apply_symm_apply] at this
    rw [this]
    exact hdis _ hli' hlj'
  · rw [hbd, hl i hij, σ.symm_apply_apply, pair_comm (range (γ j))]

/-- A step can be undone. -/
theorem IsSystemStep.symm (h : IsSystemStep avoid γ γ') : IsSystemStep avoid γ' γ :=
  ⟨h.2.1, h.1, h.2.2.imp isSmoothCircleIsotopy_symm isSmoothHandleslide_symm⟩

/-- Being joined is reflexive. -/
theorem SystemsJoined.refl (avoid : Set X) (γ : Fin n → Circle → X) :
    SystemsJoined avoid γ γ :=
  Relation.ReflTransGen.refl

/-- Being joined is transitive. -/
theorem SystemsJoined.trans (h : SystemsJoined avoid γ γ') (h' : SystemsJoined avoid γ' γ'') :
    SystemsJoined avoid γ γ'' :=
  Relation.ReflTransGen.trans h h'

/-- Being joined is symmetric. -/
theorem SystemsJoined.symm (h : SystemsJoined avoid γ γ') : SystemsJoined avoid γ' γ := by
  induction h with
  | refl => exact .refl avoid γ
  | tail _ hs ih => exact (Relation.ReflTransGen.single hs.symm).trans ih

end FloerAnalysis.MOV
