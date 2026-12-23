/-
The components of a finitary manifold of dimension one.
-/
import Canon.FactorizationHomology.Manifold
import Canon.Other.Proofs.Lemmas.Topology.FiniteArcs

/-!
# Components of finitary manifolds of dimension one

A finitary manifold of dimension one is covered by finitely many open arcs, so it is the disjoint
union of finitely many components, each of which is open and closed and is a line or a circle.

## Main results

* `HomologyTheories.exists_connectedComponent_cover`: finitely many components as a clopen cover.
* `HomologyTheories.Line.exists_arcs`: the finitely many arcs.
* `HomologyTheories.Line.exists_line_circle_cover`: the decomposition into lines and circles.
-/

noncomputable section

open Set Topology Function TopologicalSpace FactorizationHomology

namespace HomologyTheories

/-- A locally connected space with finitely many components is the disjoint union of the
components, open and closed, of finitely many of its points. -/
theorem exists_connectedComponent_cover {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [Finite (ConnectedComponents X)] :
    ∃ (k : ℕ) (r : Fin k → X), (∀ i, IsClopen (connectedComponent (r i))) ∧
      Pairwise (Disjoint on fun i => connectedComponent (r i)) ∧
      ⋃ i, connectedComponent (r i) = univ := by
  let e := Finite.equivFin (ConnectedComponents X)
  choose r hr using ConnectedComponents.surjective_coe (α := X)
  refine ⟨Nat.card (ConnectedComponents X), fun i => r (e.symm i),
    fun i => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, fun i j hij => ?_,
    eq_univ_of_forall fun x => ?_⟩
  · refine connectedComponent_disjoint fun h => hij (e.symm.injective ?_)
    rw [← hr (e.symm i), ← hr (e.symm j)]
    exact ConnectedComponents.coe_eq_coe.2 h
  · refine mem_iUnion.2 ⟨e (ConnectedComponents.mk x), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ConnectedComponents.coe_eq_coe'.1 (hr _).symm

namespace Line

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A finitary manifold of dimension one is covered by finitely many arcs, the ranges of open
embeddings of the line. -/
theorem exists_arcs (hM : IsFinitaryManifold 1 M) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → ℝ → M),
      (∀ i, IsOpenEmbedding (g i)) ∧ ⋃ i, range (g i) = univ := by
  classical
  obtain ⟨-, m, U, hcov, hU⟩ := hM
  let ι := {i : Fin m // (U i : Set M).Nonempty}
  have he : ∀ i : ι, Nonempty (ℝ ≃ₜ (U i.1 : Set M)) := by
    intro i
    have hset : (⋂ j ∈ ({i.1} : Finset (Fin m)), (U j : Set M)) = U i.1 := by simp
    obtain ⟨e⟩ := hU {i.1} (Finset.singleton_nonempty _) (hset ▸ i.2)
    exact ⟨((e.symm.trans (Homeomorph.setCongr hset)).symm.trans
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))).symm⟩
  let e := fun i => (he i).some
  refine ⟨ι, inferInstance, fun i t => (e i t : M), fun i =>
    (U i.1).isOpen.isOpenEmbedding_subtypeVal.comp (e i).isOpenEmbedding,
    eq_univ_of_forall fun x => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ (⨆ i, U i : Opens M) from hcov ▸ Opens.mem_top x)
  let j : ι := ⟨i, x, hi⟩
  exact mem_iUnion.2 ⟨j, (e j).symm ⟨x, hi⟩, congrArg Subtype.val ((e j).apply_symm_apply _)⟩

/-- A finitary manifold of dimension one is the disjoint union of finitely many open and closed
subsets, each homeomorphic to the line or to the circle. -/
theorem exists_line_circle_cover (hM : IsFinitaryManifold 1 M) :
    ∃ (k : ℕ) (U : Fin k → Set M), (∀ i, IsClopen (U i)) ∧ Pairwise (Disjoint on U) ∧
      ⋃ i, U i = univ ∧ ∀ i, Nonempty (U i ≃ₜ ℝ) ∨ Nonempty (U i ≃ₜ Circle) := by
  have : T2Space M := hM.1
  obtain ⟨ι, _, g, hg, hcov⟩ := exists_arcs hM
  have hArcs : Canon.HasArcs M := fun y => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    exact ⟨g i, hg i, hi⟩
  have := hArcs.locallyConnectedSpace
  have := Canon.finite_connectedComponents_of_arcs hg hcov
  obtain ⟨k, r, hr, hd, hu⟩ := exists_connectedComponent_cover (X := M)
  exact ⟨k, _, hr, hd, hu,
    fun i => Canon.nonempty_homeomorph_real_or_circle_of_arcs hg hcov (r i)⟩

end Line

end HomologyTheories
