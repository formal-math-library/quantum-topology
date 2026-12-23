/-
Continuous injections between finitary manifolds of one dimension are open.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FactorizationHomology.Finitary

/-!
# Openness of injections between finitary manifolds

By invariance of domain, a continuous injection between finitary manifolds of the same
dimension is an open embedding.

* `HomologyTheories.exists_chart_of_isFinitaryManifold`,
  `HomologyTheories.exists_openPartialHomeomorph`: a finitary manifold is locally Euclidean.
* `HomologyTheories.isOpenEmbedding_of_injective`: continuous injections are open embeddings.
-/

universe u v

open TopologicalSpace Topology FactorizationHomology

namespace HomologyTheories

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-- Every point of a finitary manifold of dimension `n` lies in an open copy of `ℝ^n`. -/
theorem exists_chart_of_isFinitaryManifold (h : IsFinitaryManifold n M) (x : M) :
    ∃ g : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧ x ∈ Set.range g := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ (⨆ i, U i : Opens M) from hU ▸ Opens.mem_top x)
  have hxi : x ∈ ⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M) := by simpa using hi
  obtain ⟨ψ⟩ := hint {i} (Finset.singleton_nonempty i) ⟨x, hxi⟩
  exact ⟨fun v => (ψ.symm v : M), (isOpen_biInter_finset fun j _ =>
      (U j).isOpen).isOpenEmbedding_subtypeVal.comp ψ.symm.isOpenEmbedding,
    ⟨ψ ⟨x, hxi⟩, by simp⟩⟩

/-- A finitary manifold of dimension `n` has a chart in `ℝ^n` around each of its points. -/
theorem exists_openPartialHomeomorph (h : IsFinitaryManifold n M) (p : M) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), p ∈ φ.source := by
  obtain ⟨g, hg, hp⟩ := exists_chart_of_isFinitaryManifold h p
  exact ⟨hg.toOpenPartialHomeomorph.symm, by simpa using hp⟩

/-- A continuous injection between finitary manifolds of the same dimension is an open
embedding: it is open by invariance of domain. -/
theorem isOpenEmbedding_of_injective (hM : IsFinitaryManifold n M) (hN : IsFinitaryManifold n N)
    {f : M → N} (hf : Continuous f) (hinj : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj
    (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
      (exists_openPartialHomeomorph hM) (exists_openPartialHomeomorph hN) hf hinj)

/-- An embedding between finitary manifolds of the same dimension is open. -/
theorem isOpenEmbedding_of_isEmbedding (hM : IsFinitaryManifold n M)
    (hN : IsFinitaryManifold n N) {f : M → N} (hf : IsEmbedding f) : IsOpenEmbedding f :=
  isOpenEmbedding_of_injective hM hN hf.continuous hf.injective

end HomologyTheories
