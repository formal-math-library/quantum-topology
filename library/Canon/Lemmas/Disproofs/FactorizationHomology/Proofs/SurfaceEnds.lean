import Canon.FactorizationHomology.CollarGluing
import Canon.HomologyTheories.Proofs.Surface.Ends
import Canon.HomologyTheories.Proofs.Surface.Components
import Canon.Lemmas.Disproofs.FactorizationHomology.Ends

/-!
# Surfaces whose product with the line is finitary

Let `X` be a surface such that the manifold `X × ℝ` is finitary.  Then `X` has finitely many
components, each with finitely many ends, and the ends are punctured planes.  So `X` is
contractible at infinity.

## Main result

* `Disproofs.contractibleAtInfinity_of_isFinitaryManifold_prod`
-/

open Set Topology Function TopologicalSpace FactorizationHomology

namespace Disproofs

/-- A finitary manifold has a compact subset such that a map which is constant on it sends every
loop to a null-homotopic one. -/
theorem exists_isCompact_killsLoops {n : ℕ} {X : Type} [TopologicalSpace X]
    (h : IsFinitaryManifold n X) :
    ∃ C : Set X, IsCompact C ∧ ∀ {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (y : Y),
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

/-- A connected surface whose product with the line is finitary is contractible at infinity. -/
theorem contractibleAtInfinity_of_connectedSpace {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (hX : IsCollarGluing.IsManifold 2 X) (h : IsFinitaryManifold 3 (X × ℝ)) :
    ContractibleAtInfinity X := by
  obtain ⟨hT, hS, ⟨cs⟩⟩ := hX
  obtain ⟨K, hK, hkill⟩ := exists_isCompact_killsLoops h
  have hplane : Canon.HasPlaneCharts X := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  obtain ⟨ι, _, e, he⟩ := HomologyTheories.exists_isEndCharts hplane (hK.image continuous_fst)
    fun {Y} _ f y hf x q => hkill (f.comp ⟨Prod.fst, continuous_fst⟩) y
      (fun p hp => hf _ ⟨p, hp, rfl⟩) (x, 0) (q.prod (Path.refl 0))
  exact contractibleAtInfinity_of_ends he.source_eq he.pairwise_disjoint he.isCompact_compl
    he.exists_disjoint

/-- **Surfaces of finite type.**  A surface whose product with the line is finitary is contractible
at infinity. -/
theorem contractibleAtInfinity_of_isFinitaryManifold_prod {X : Type} [TopologicalSpace X]
    (hX : IsCollarGluing.IsManifold 2 X) (h : IsFinitaryManifold 3 (X × ℝ)) :
    ContractibleAtInfinity X := by
  obtain ⟨hT, hS, ⟨cs⟩⟩ := hX
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  -- finitely many components
  have := h.finite_connectedComponents
  have : Finite (ConnectedComponents X) :=
    .of_surjective _ (continuous_fst.connectedComponentsMap_surjective
      (f := (Prod.fst : X × ℝ → X)) Prod.fst_surjective)
  obtain ⟨k, r, hr, hd, hu⟩ := HomologyTheories.exists_connectedComponent_cover (X := X)
  -- each of them is contractible at infinity
  refine ContractibleAtInfinity.congr (ContractibleAtInfinity.sigma
    (M := fun i => connectedComponent (r i)) fun i => ?_) ?_
  · have : ConnectedSpace (connectedComponent (r i)) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    let U : Opens X := ⟨_, (hr i).isOpen⟩
    refine contractibleAtInfinity_of_connectedSpace
      ⟨inferInstance, inferInstance, ⟨inferInstanceAs (ChartedSpace _ U)⟩⟩ ?_
    refine h.of_isOpenEmbedding (g := Prod.map Subtype.val id)
      ((hr i).isOpen.isOpenEmbedding_subtypeVal.prodMap .id) ?_
    rw [range_prodMap, Subtype.range_coe, range_id]
    exact (hr i).isClosed.prod isClosed_univ
  · have hf : IsOpenEmbedding
        (fun p => p.2.1 : (Σ i, ↥(connectedComponent (r i))) → X) := by
      refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => continuous_subtype_val)
        ?_ (isOpenMap_sigma.2 fun i => (hr i).isOpen.isOpenMap_subtype_val)
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hd hne) x.2 ((show x.1 = y.1 from hxy) ▸ y.2)
      exact congrArg _ (Subtype.ext hxy)
    exact hf.isEmbedding.toHomeomorphOfSurjective fun x =>
      (mem_iUnion.1 (hu.ge (mem_univ x))).elim fun i hi => ⟨⟨i, x, hi⟩, rfl⟩

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
