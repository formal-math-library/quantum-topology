/-
The matrices of glued triangles are the matrices of maximal sets of non-crossing arcs.
-/
import Canon.Lemmas.Checks.GluedTriangulationArcs
import Canon.Lemmas.MarkedSurface.FaceOrientation
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.SignedAdjacency.Invariant

/-!
# Surface matrices and maximal sets of arcs

The adjacency matrices of triangulated bordered surfaces, `Cluster.IsSurfaceMatrix`, are read off
triangles that are glued onto a surface.  Fomin, Shapiro and Thurston take for an ideal
triangulation a maximal set of pairwise compatible arcs, the arcs being isotopy classes of curves
between marked points.  The two notions give the same matrices: the edges of glued triangles on
which two sides lie form such a set of arcs, the triangles being positively oriented for one of
the two orientations of the surface; conversely the triangles cut out by such a set of arcs can be
closed up and are glued onto the surface.

## Main statement

* `Cluster.isSurfaceMatrix_iff_exists_arcs`: the surface matrices are the signed adjacency
  matrices of the maximal sets of pairwise compatible arcs of bordered surfaces.
-/

open Set Surface Topology
open scoped Manifold

namespace Surface.IdealTriangulation

variable {F E F' E' : Type*} [Fintype F] [Fintype F'] [DecidableEq E] [DecidableEq E']

/-- The signed adjacency matrix does not depend on the names of the triangles and edges. -/
theorem signedAdjacency_apply_equiv {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {T : IdealTriangulation S F E} {T' : IdealTriangulation S' F' E'} {φ : F ≃ F'} {ψ : E ≃ E'}
    (h : ∀ f k, T'.side (φ f) k = ψ (T.side f k)) {i j : {e : E // ¬ T.IsBoundaryEdge e}}
    {i' j' : {e : E' // ¬ T'.IsBoundaryEdge e}} (hi : i'.1 = ψ i) (hj : j'.1 = ψ j) :
    T'.signedAdjacency i' j' = T.signedAdjacency i j := by
  rw [signedAdjacency_eq_signedCount, signedAdjacency_eq_signedCount, hi, hj,
    ← signedCount_comp ψ, signedCount_eq_of_sideEquiv (side := fun f k => ψ (T.side f k))
      (φ.prodCongr (Equiv.refl _)) (fun _ => rfl) fun c => h c.1 c.2]

end Surface.IdealTriangulation

namespace Cluster

/-- **Surface matrices are the matrices of maximal sets of compatible arcs.**  A matrix is read off
triangles glued onto a bordered surface with marked points exactly when it is the signed adjacency
matrix of an ideal triangulation in the sense of Fomin, Shapiro and Thurston: of arcs, all
different, that are a maximal set of pairwise compatible arcs of such a surface. -/
theorem isSurfaceMatrix_iff_exists_arcs {V : Type*} [DecidableEq V] (B : Matrix V V ℤ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    IsSurfaceMatrix B ↔
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
        (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
        (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
        (A : V → MarkedSurface.Arc (𝓡∂ 2) M),
        MarkedSurface.IsBordered o M ∧ Function.Injective A ∧
          MarkedSurface.IsIdealTriangulation (range A) ∧
            MarkedSurface.IsSignedAdjacencyMatrix o A B := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  constructor
  · rintro ⟨S, _, _, _, _, _, _, o, M, F, E, _, T, hM, e, he⟩
    have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := MarkedSurface.connectedSpace_notMem M
    obtain ⟨A, hAi, hA, hAr⟩ := Checks.GluedTriangulation.exists_isIdealTriangulation T
    have : Finite E := Finite.of_surjective (fun q : F × Fin 3 => T.side q.1 q.2) fun e => by
      obtain ⟨f, k, h⟩ := T.side_surjective e
      exact ⟨(f, k), h⟩
    have := Fintype.ofFinite E
    let T₁ : IdealTriangulation {x : S // x ∉ (↑M : Set S)} F E := T.toIdealTriangulation
    let φ := (Fintype.equivFin F).symm
    let ρ := (Fintype.equivFin {e : E // T₁.IsBoundaryEdge e}).symm
    let ψ : V ⊕ Fin (Fintype.card {e : E // T₁.IsBoundaryEdge e}) ≃ E :=
      (Equiv.sumComm _ _).trans ((Equiv.sumCongr ρ e).trans (Equiv.sumCompl _))
    let lam := T₁.reindexBoth φ ψ
    have hb : ∀ i, lam.IsBoundaryEdge i ↔ T₁.IsBoundaryEdge (ψ i) := fun i =>
      (φ.prodCongr (Equiv.refl (Fin 3))).existsUnique_congr fun q => by
        show ψ.symm _ = i ↔ _
        rw [ψ.symm_apply_eq]
        rfl
    obtain ⟨o', hpos⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 2) S,
        ∀ f, MarkedSurface.IsPositiveFaceMap o' fun x => (lam.faceMap f x).1 :=
      (MarkedSurface.forall_isPositiveFaceMap_or_neg lam o).elim (⟨_, ·⟩) (⟨_, ·⟩)
    have hs : ∀ f k, T₁.side (φ f) k = ψ (lam.side f k) := fun f k => (ψ.apply_symm_apply _).symm
    let R : MarkedSurface.Realisation o' (A ∘ e) :=
      { faceCount := _
        segmentCount := _
        triangulation := lam
        isBoundaryEdge_iff := fun i => by
          rw [hb]
          rcases i with v | r
          · exact iff_of_false (e v).2 (by simp)
          · exact iff_of_true (ρ r).2 rfl
        isRepresentative := fun v => by
          have h := hAr (e v)
          rw [Checks.GluedTriangulation.closedEdge_eq_closure] at h
          rwa [IdealTriangulation.reindexBoth_edgeSet]
        positive := hpos }
    refine ⟨S, _, ‹_›, ‹_›, ‹_›, _, ‹_›, o', M, A ∘ e, ⟨hM.1, hM.2, hM.3, hM.4, hM.5, hM.6⟩,
      hAi.comp e.injective, by rwa [e.surjective.range_comp], R, ?_⟩
    ext i j
    have h := congrFun (congrFun he (e i)) (e j)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply] at h
    exact (IdealTriangulation.signedAdjacency_apply_equiv hs rfl rfl).symm.trans h.symm
  · rintro ⟨S, _, _, _, _, _, _, o, M, A, hM, -, -, R, rfl⟩
    let lam := R.triangulation
    have : Finite (V ⊕ Fin R.segmentCount) :=
      Finite.of_surjective (fun q : Fin R.faceCount × Fin 3 => lam.side q.1 q.2) fun e => by
        obtain ⟨f, k, h⟩ := lam.side_surjective e
        exact ⟨(f, k), h⟩
    obtain ⟨E, ⟨ψ⟩⟩ : ∃ E : Type, Nonempty (V ⊕ Fin R.segmentCount ≃ E) :=
      ⟨_, (Finite.exists_equiv_fin _).choose_spec⟩
    let lam' := lam.reindexBoth (Equiv.refl _) ψ.symm
    have hj : IsOpenEmbedding fun z => (lam'.toHomeomorph z).1 :=
      M.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
        lam'.toHomeomorph.isOpenEmbedding
    have hr : range (fun z => (lam'.toHomeomorph z).1) = (↑M : Set S)ᶜ :=
      (lam'.toHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe_subtype
    obtain ⟨T, hT, -⟩ := IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding
      lam'.side_le_two lam'.side_surjective M.finite_toSet hj hr
      (hr ▸ dense_compl_of_finite M.finite_toSet)
      (IdealRealization.ncard_eq_card_quot_cornerGlued lam'.side_le_two M.finite_toSet hj hr).ge
    have hs : ∀ f k, T.toIdealTriangulation.side f k = ψ (lam.side f k) := fun f k =>
      congrFun (congrFun hT f) k
    have hb : ∀ i, T.toIdealTriangulation.IsBoundaryEdge (ψ i) ↔ i.isRight := fun i => by
      rw [← R.isBoundaryEdge_iff]
      refine existsUnique_congr fun q => ?_
      rw [hs, ψ.injective.eq_iff]
    let e : V ≃ T.Arc := Equiv.ofBijective
      (fun v => ⟨ψ (Sum.inl v), fun h => by simpa using (hb _).1 h⟩)
      ⟨fun v w h => Sum.inl_injective (ψ.injective (congrArg Subtype.val h)), fun ⟨a, ha⟩ => by
        obtain ⟨i, rfl⟩ := ψ.surjective a
        rcases i with v | r
        · exact ⟨v, rfl⟩
        · exact absurd ((hb _).2 rfl) ha⟩
    refine ⟨S, _, ‹_›, ‹_›, ‹_›, _, ‹_›, o, M, _, _, inferInstance, T, hM, e, ?_⟩
    ext a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    have h := IdealTriangulation.signedAdjacency_apply_equiv (T := lam)
      (T' := T.toIdealTriangulation) (φ := Equiv.refl _) (ψ := ψ) hs
      (i := ⟨Sum.inl i, fun h => by simpa using (R.isBoundaryEdge_iff _).1 h⟩)
      (j := ⟨Sum.inl j, fun h => by simpa using (R.isBoundaryEdge_iff _).1 h⟩)
      (i' := e i) (j' := e j) rfl rfl
    exact h.symm

end Cluster
