/-
The components of a finitary surface and what its good cover gives.
-/
import Canon.FactorizationHomology.Models.ComponentsConnected
import Canon.HomologyTheories.Proofs.Line.Components
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.Topology.GoodCoverLoops
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Analysis.Convex.Contractible

/-!
# Components of finitary surfaces

A finitary surface is the disjoint union of finitely many open and closed connected pieces, each
of which is again a finitary surface.  The good cover of a finitary surface gives plane charts
around every point and a compact subset which carries every loop: a map which is constant on it
sends each loop to a null homotopic one.

## Main results

* `HomologyTheories.exists_isClopen_isConnected_cover`: the finitely many connected pieces.
* `HomologyTheories.hasPlaneCharts_of_isFinitaryManifold`: the plane charts.
* `HomologyTheories.exists_isCompact_killsLoops`: the compact subset which carries the loops.
-/

universe u v

open Set Topology TopologicalSpace Function FactorizationHomology

namespace HomologyTheories

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- A finitary manifold is locally connected, being covered by open copies of `ℝ^n`. -/
theorem locallyConnectedSpace_of_isFinitaryManifold (h : IsFinitaryManifold n X) :
    LocallyConnectedSpace X := by
  obtain ⟨cs⟩ := h.isManifold.2.2
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) X

/-- **Finitely many pieces.**  A finitary manifold is the disjoint union of finitely many open
and closed connected subsets, each of which is a finitary manifold. -/
theorem exists_isClopen_isConnected_cover (h : IsFinitaryManifold n X) :
    ∃ (k : ℕ) (U : Fin k → Set X), (∀ i, IsClopen (U i)) ∧ Pairwise (Disjoint on U) ∧
      ⋃ i, U i = univ ∧ ∀ i, IsConnected (U i) ∧ IsFinitaryManifold n (U i) := by
  have := locallyConnectedSpace_of_isFinitaryManifold h
  have := h.finite_connectedComponents
  obtain ⟨k, r, hr, hd, hu⟩ := exists_connectedComponent_cover (X := X)
  exact ⟨k, _, hr, hd, hu, fun i => ⟨isConnected_connectedComponent, h.of_isClopen (hr i)⟩⟩

/-- Every point of a finitary surface has a chart to the plane. -/
theorem hasPlaneCharts_of_isFinitaryManifold (h : IsFinitaryManifold 2 X) :
    Canon.HasPlaneCharts X := fun x => by
  obtain ⟨U, hxU, ⟨e⟩⟩ := h.exists_chart x
  have hf : IsOpenEmbedding (Subtype.val ∘ (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans
      e.symm) : ℂ → X) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _)
  refine ⟨(hf.toOpenPartialHomeomorph _).symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  refine ⟨Complex.orthonormalBasisOneI.repr.symm (e ⟨x, hxU⟩), ?_⟩
  simp only [comp_apply, Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph,
    LinearIsometryEquiv.apply_symm_apply, Homeomorph.symm_apply_apply]

/-- **The good cover carries the loops.**  A finitary surface has a compact subset such that a
map which is constant on it sends every loop to a null homotopic one. -/
theorem exists_isCompact_killsLoops (h : IsFinitaryManifold 2 X) :
    ∃ C : Set X, IsCompact C ∧ ∀ {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) (y : Y),
      (∀ x ∈ C, f x = y) → ∀ (x : X) (q : Path x x),
        (q.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  have hsc : ∀ s : Finset (Fin m), s.Nonempty → (⋂ i ∈ s, (U i : Set X)).Nonempty →
      IsSimplyConnected (⋂ i ∈ s, (U i : Set X)) := fun s hs hne => by
    obtain ⟨e⟩ := hint s hs hne
    have := e.contractibleSpace
    exact inferInstanceAs (SimplyConnectedSpace _)
  exact Topology.exists_isCompact_forall_map_homotopic_refl (fun i => (U i : Set X))
    (fun i => (U i).isOpen)
    (eq_univ_of_forall fun x => mem_iUnion.2 (Opens.mem_iSup.1
      (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)))
    (fun i hi => by simpa using hsc {i} (Finset.singleton_nonempty i) (by simpa using hi))
    (fun i j hij => by
      have h := hsc {i, j} (Finset.insert_nonempty _ _) (by simpa using hij)
      simpa using h.isPathConnected)

end HomologyTheories
