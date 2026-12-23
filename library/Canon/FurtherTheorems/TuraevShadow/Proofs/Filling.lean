/-
Closed oriented 3-manifolds bound 4-manifolds that collapse onto complexes of dimension two.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.FurtherTheorems.TuraevShadow.Proofs.DisjointUnion
import Canon.FurtherTheorems.TuraevShadow.Proofs.TraceOfLink

/-!
# Fillings of closed oriented 3-manifolds

Every closed oriented 3-manifold, connected or not, bounds an orientable piecewise-linear 4-manifold
that collapses onto a complex of dimension at most two.

Route: the components of the 3-manifold bound traces of surgeries.

## Main results

* `FurtherTheorems.ShadowExistence.exists_filling`
-/

open Set Metric PLBlob PLTopology Geometry Geometry.SimplicialComplex HandleCalculus
  HandleCalculus.Shadow Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ShadowExistence

/-- **Every closed oriented 3-manifold bounds** an orientable piecewise-linear 4-manifold that
collapses onto a complex of dimension at most two.  Signs on the boundary extend over it. -/
theorem exists_filling {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (W : Set (Fin n → ℝ)), IsCompactPolyhedron W ∧ (∀ x ∈ W, IsLocallyCube 4 W x) ∧
      HasOrientation W ∧
      (∃ K : SimplicialComplex ℝ (Fin n → ℝ), K.faces.Finite ∧ K.space.Nonempty ∧
        (∀ s ∈ K.faces, s.card ≤ 3) ∧ PolyhedronCollapses W K.space) ∧
      Nonempty (boundarySet 4 W ≃ₜ M) ∧
      ∀ s : boundarySet 4 W → Bool, Continuous s → ∃ S : (Fin n → ℝ) → Bool, ContinuousOn S W ∧
        ∀ x : boundarySet 4 W, S x = s x := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  let U : ConnectedComponents M → TopologicalSpace.Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hU : ∀ c, IsCompact (U c : Set M) := fun c =>
    ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact
  have : ∀ c, CompactSpace (U c) := fun c => isCompact_iff_compactSpace.1 (hU c)
  have : ∀ c, ConnectedSpace (U c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isConnected_iff_connectedSpace.1 ?_
    change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  choose N W hW hWc hWo hcore he using fun c => exists_trace_of_connected (o.restrictOpens (U c))
  choose K hK hKne hKd hKW using hcore
  let e := fun c => (he c).some
  have hne : Nonempty (ConnectedComponents M) := ⟨ConnectedComponents.mk (Classical.arbitrary M)⟩
  obtain ⟨n, f, g, hfg, hf⟩ :=
    exists_disjoint_embeddings (E := fun c => ℝ × (Fin (N c) → ℝ) × (Fin 5 → ℝ))
  have hinj : ∀ c, Function.Injective (f c) := fun c => Function.LeftInverse.injective (hfg c)
  -- the pieces
  let P : ConnectedComponents M → Set (Fin n → ℝ) := fun c => f c '' W c
  have hPc : ∀ c, IsCompact (P c) := fun c =>
    (GluingSpines.isCompact_of_isCompactPolyhedron (hW c)).image (f c).continuous
  have hPcl : ∀ c, IsClosed (P c) := fun c => (hPc c).isClosed
  have hPd : Pairwise (Function.onFun Disjoint P) := fun c d hcd => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact hf c d hcd x y h.symm
  have hPl : ∀ c, ∀ x ∈ P c, IsLocallyCube 4 (P c) x := fun c => isLocallyCube_image (hfg c) (hWc c)
  have hWl := isLocallyCube_iUnion hPcl hPd hPl
  have hWb : boundarySet 4 (⋃ c, P c) = ⋃ c, f c '' boundarySet 4 (W c) := by
    rw [boundarySet_iUnion hPcl hPd]
    exact iUnion_congr fun c => boundarySet_image (hfg c)
  -- the boundary
  have hmem : ∀ c, ∀ x : U c, f c ((e c).symm x) ∈ boundarySet 4 (⋃ c, P c) := fun c x =>
    hWb ▸ mem_iUnion.2 ⟨c, mem_image_of_mem _ ((e c).symm x).2⟩
  let q : (Σ c, U c) → boundarySet 4 (⋃ c, P c) := fun p => ⟨_, hmem p.1 p.2⟩
  have hq : Continuous q := continuous_sigma fun c => Continuous.subtype_mk
    ((f c).continuous.comp (continuous_subtype_val.comp (e c).symm.continuous)) _
  have hqb : Function.Bijective q := by
    constructor
    · rintro ⟨c, x⟩ ⟨d, y⟩ h
      have h' : f c ((e c).symm x) = f d ((e d).symm y) := congrArg Subtype.val h
      obtain rfl : c = d := by
        by_contra hcd
        exact hf c d hcd _ _ h'
      rw [(e c).symm.injective (Subtype.ext (hinj c h'))]
    · rintro ⟨y, hy⟩
      obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 (hWb ▸ hy)
      exact ⟨⟨c, e c ⟨x, hx⟩⟩, Subtype.ext (by simp [q])⟩
  refine ⟨n, ⋃ c, P c, isCompactPolyhedron_of_isLocallyCube (isCompact_iUnion hPc) hWl, hWl, ?_, ?_,
    ?_, ?_⟩
  · have h0 : HasOrientation (∅ : Set (Fin n → ℝ)) :=
      ⟨⊥, finite_empty, space_bot, ⟨{
        toFun := fun _ => 0
        toFun_eq_zero := fun _ _ => rfl
        toFun_eq_one_or := fun _ h => absurd h.2 (notMem_empty _)
        toFun_comp_perm := by simp
        opposite := by simp }⟩⟩
    simpa using hasOrientation_attach h0 (fun c => hasOrientation_image (hfg c) (hWo c)) (by simp)
      hPl hPd (by simp) (by simpa using isPreconnected_empty) (by simp)
  · obtain ⟨L, hL, hLs, hLd⟩ := exists_biUnion_triangulation_card_le
      (Finset.univ : Finset (ConnectedComponents M)) (fun c => f c '' (K c).space) fun c _ =>
        exists_triangulation_image_card_le (hinj c) ⟨K c, hK c, rfl, hKd c⟩
    simp only [Finset.mem_univ, iUnion_true] at hLs
    have := polyhedronCollapses_iUnion (A := ∅) (P := P) (Q := fun c => f c '' (K c).space)
      (fun c => polyhedronCollapses_image (isPLEmbeddingOn_affine (hW c) (f c).toAffineMap
        (hinj c).injOn) subset_rfl (hKW c)) ⟨⊥, finite_empty, space_bot⟩ (by simp)
      fun c d hcd x hx => absurd hx.2 ((hPd hcd).notMem_of_mem_left hx.1)
    rw [empty_union, empty_union, ← hLs] at this
    refine ⟨L, hL, ?_, hLd, this⟩
    obtain ⟨c⟩ := hne
    exact hLs ▸ ((hKne c).image (f c)).mono (subset_iUnion (fun c => f c '' (K c).space) c)
  · have hM : Function.Bijective fun p : Σ c, U c => (p.2 : M) :=
      ⟨by
        rintro ⟨c, x, rfl⟩ ⟨d, y, rfl⟩ h
        obtain rfl : x = y := h
        rfl, fun x => ⟨⟨ConnectedComponents.mk x, x, rfl⟩, rfl⟩⟩
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hqb) hq).symm.trans
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hM)
        (continuous_sigma fun c => continuous_subtype_val))⟩
  · intro s hs
    have hconst : ∀ c, ∀ x y : U c, s (q ⟨c, x⟩) = s (q ⟨c, y⟩) := fun c x y =>
      PreconnectedSpace.constant inferInstance ((hs.comp hq).comp continuous_sigmaMk)
    let S : (Fin n → ℝ) → Bool := fun y => decide (∃ c, ∃ x : U c, y ∈ P c ∧ s (q ⟨c, x⟩) = true)
    have hS : ∀ c, ∀ x : U c, ∀ y ∈ P c, S y = s (q ⟨c, x⟩) := fun c x y hy => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      refine ⟨?_, fun h => ⟨c, x, hy, h⟩⟩
      rintro ⟨d, x', hy', h⟩
      obtain rfl : c = d := by
        by_contra hcd
        exact (hPd hcd).notMem_of_mem_left hy hy'
      rw [hconst c x x', h]
    refine ⟨S, (locallyFinite_of_finite P).continuousOn_iUnion hPcl fun c => ?_, fun y => ?_⟩
    · exact continuousOn_const.congr fun y hy => hS c (Classical.arbitrary _) y hy
    · obtain ⟨⟨c, x⟩, rfl⟩ := hqb.2 y
      exact hS c x _ (mem_image_of_mem _ (boundarySet_subset _ ((e c).symm x).2))

end FurtherTheorems.ShadowExistence
