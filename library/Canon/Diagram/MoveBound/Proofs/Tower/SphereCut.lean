/-
A piecewise-linear sphere with a side leaves an odd sphere on a triangulated body.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Layering
import Canon.Diagram.MoveBound.Proofs.Tower.SphereCut.Parity
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscAcyclic
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The pattern of a sphere in a triangulated body

Let a simply connected piece of a zero set in a subdivision of a triangulated body in space lie in
its interior, miss some edges, and hold the frontier of a side with one end of a chain of edges
and not the other.  Read on the numbered vertices it leaves an acyclic pattern with no points on
the boundary or on those edges and oddly many on the chain.

## Main results

* `LowDimensionalTopology.Tower.exists_isOddSphere_of_zeroPiece`
-/

open Set Topology Filter Geometry Canon Canon.TetraComplex Canon.Triangulation

namespace LowDimensionalTopology.Tower

/-- **The pattern of a sphere cut by a subdivision.** -/
theorem exists_isOddSphere_of_zeroPiece
    {K K' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
    {T : Triangulation K.space} {ι : Fin T.numVertices ↪ EuclideanSpace ℝ (Fin 3)}
    (hface : ∀ s, s ∈ T.complex.faces ↔ s.map ι ∈ K.faces)
    (hT : ∀ x, (T.spaceHomeo x : EuclideanSpace ℝ (Fin 3)) = ∑ i, x.1 i • ι i)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) (hsub : IsSubdivision K' K)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} {D W : Set (EuclideanSpace ℝ (Fin 3))}
    (P : IsZeroPiece K' h D)
    [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace D] (hD : D ⊆ interior K.space)
    (hfr : frontier W ⊆ D) (hsign : ∀ z ∈ D, ∀ᶠ w in 𝓝 z, w ∈ W ↔ 0 < vertexMap K' h w)
    {p q : Fin T.numVertices} (hp : ι p ∈ W) (hq : ι q ∉ W)
    {μ : Finset (Finset (Fin T.numVertices))} (hμ : μ ⊆ T.tetraComplex.edges)
    (hbd : ∀ f : Fin T.numVertices → ZMod 2, ∑ e ∈ μ, ∑ v ∈ e, f v = f p + f q)
    {ν : Finset (Finset (Fin T.numVertices))}
    (hν : ∀ e ∈ ν, Disjoint D (convexHull ℝ (e.map ι : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ Q : T.tetraComplex.Pattern, IsOddSphere Q μ ν := by
  classical
  set S := T.geometricComplex.space with hS
  let φ : (Fin T.numVertices → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := Fintype.linearCombination ℝ ι
  have hφ : ∀ x, φ x = ∑ i, x i • ι i := fun x => Fintype.linearCombination_apply ℝ ι x
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  have hφS : MapsTo φ S K.space := fun x hx => by
    rw [hφ, ← hT ⟨x, hx⟩]
    exact (T.spaceHomeo ⟨x, hx⟩).2
  have hφu : ∀ i, φ (unitVertex i) = ι i := fun i => by
    simp [hφ, unitVertex_apply, Finset.sum_ite_eq']
  have hmap : ∀ s : Finset (Fin T.numVertices),
      φ '' closedSimplex s = convexHull ℝ (s.map ι : Set (EuclideanSpace ℝ (Fin 3))) := fun s => by
    rw [← convexHull_map_unitVertex, LinearMap.image_convexHull, Finset.coe_map, Finset.coe_map,
      image_image]
    simp_rw [hφu]
  let θ : EuclideanSpace ℝ (Fin 3) → Fin T.numVertices → ℝ := fun y =>
    if hy : y ∈ K.space then (T.spaceHomeo.symm ⟨y, hy⟩).1 else 0
  have hθS : MapsTo θ K.space S := fun y hy => by
    simp only [θ, dif_pos hy]
    exact (T.spaceHomeo.symm ⟨y, hy⟩).2
  have hφθ : ∀ y ∈ K.space, φ (θ y) = y := fun y hy => by
    simp only [θ, dif_pos hy]
    rw [hφ, ← hT, Homeomorph.apply_symm_apply]
  have hθφ : ∀ x ∈ S, θ (φ x) = x := fun x hx => by
    have he : (⟨φ x, hφS hx⟩ : K.space) = T.spaceHomeo ⟨x, hx⟩ :=
      Subtype.ext ((hφ x).trans (hT ⟨x, hx⟩).symm)
    simp only [θ, dif_pos (hφS hx), he, Homeomorph.symm_apply_apply]
  have hθc : ContinuousOn θ K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp T.spaceHomeo.symm.continuous).congr fun y => ?_
    simp only [θ, Function.comp_apply, Set.domRestrict_apply, dif_pos y.2]
  -- the faces in coordinates
  have hvert : ∀ t ∈ K.faces, ∀ v ∈ t, ∃ i, ι i = v := fun t ht v hv => by
    have hvK : ({v} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ K.faces :=
      K.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hvs : v ∈ K.space := K.convexHull_subset_space hvK (subset_convexHull ℝ _ (by simp))
    have hx : θ v ∈ geometricRealization T.complex := T.space_geometricComplex.subset (hθS hvs)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    have := face_subset_of_mem hvK ((hface s).1 hs) (x := v) (by simp [openFace_singleton])
      (hmap s ▸ ⟨_, hxs, hφθ v hvs⟩)
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (this (Finset.mem_singleton_self v))
    exact ⟨i, hi⟩
  have hpre : ∀ t ∈ K.faces, ∃ s ∈ T.complex.faces, s.map ι = t ∧
      ∀ y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))), θ y ∈ closedSimplex s :=
        fun t ht => by
    have hst : (t.preimage ι ι.injective.injOn).map ι = t := by
      ext v
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi,
        fun hv => (hvert t ht v hv).imp fun i hi => ⟨by rwa [hi], hi⟩⟩
    have hs : t.preimage ι ι.injective.injOn ∈ T.complex.faces := (hface _).2 (hst.symm ▸ ht)
    refine ⟨_, hs, hst, fun y hy => ?_⟩
    rw [← hst, ← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [hθφ x (by rw [hS, T.space_geometricComplex]; exact mem_iUnion₂.2 ⟨_, hs, hx⟩)]
  have haff : ∀ t ∈ K.faces, ∃ g : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] Fin T.numVertices → ℝ,
      EqOn θ g (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))) := by
    intro t ht
    obtain ⟨s, hs, hst, hθs⟩ := hpre t ht
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep ht) θ
    refine ⟨g, fun y hy => ?_⟩
    obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [affine_sum_smul g hw₁,
      Finset.sum_congr rfl (g := fun v => w v • θ v) fun v hv => by rw [hg v hv]]
    have hconv : ∑ v ∈ t, w v • θ v ∈ closedSimplex s :=
      (Triangulation.convex_closedSimplex s).sum_mem hw hw₁ fun v hv =>
        hθs v (subset_convexHull ℝ _ hv)
    refine Eq.trans (congrArg θ ?_) (hθφ _ ?_)
    · rw [map_sum]
      exact Finset.sum_congr rfl fun v hv => by
        rw [map_smul, hφθ v (K.convexHull_subset_space ht (subset_convexHull ℝ _ hv))]
    · rw [hS, T.space_geometricComplex]
      exact mem_iUnion₂.2 ⟨s, hs, hconv⟩
  have hsp : ∀ s ∈ K'.faces, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K.space :=
      fun s hs =>
    hsub.space_eq ▸ K'.convexHull_subset_space hs
  have haff' : ∀ s ∈ K'.faces, ∃ g : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] Fin T.numVertices → ℝ,
      EqOn θ g (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s hs => by
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    exact (haff t ht).imp fun g hg => hg.mono (convexHull_min hst (convex_convexHull ℝ _))
  have hinj : InjOn θ K.space := fun y hy y' hy' he => by rw [← hφθ y hy, he, hφθ y' hy']
  obtain ⟨K₀, hfaces, hfin, hspace⟩ := exists_imageComplex P.finite haff'
    (fun s hs => hinj.mono (hsp s hs)) fun s hs t ht x hx y hy he =>
      ⟨t, ht, rfl, hinj (hsp s hs hx) (hsp t ht hy) he ▸ hy⟩
  have hspace' : K₀.space = S := by
    rw [hspace, hsub.space_eq]
    exact (hθS.image_subset).antisymm fun x hx => ⟨φ x, hφS hx, hθφ x hx⟩
  have hsub₀ : IsSubdivision K₀ T.geometricComplex := by
    refine ⟨hspace', fun s₀ hs₀ => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hfaces ▸ hs₀
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    obtain ⟨r, hr, -, hθr⟩ := hpre t ht
    refine ⟨r.map unitVertex, T.map_mem_faces_geometricComplex.2 hr, ?_⟩
    rw [convexHull_map_unitVertex, Finset.coe_image]
    exact image_subset_iff.2 fun v hv => hθr v (hst hv)
  have hval : ∀ x ∈ S, vertexMap K₀ (h ∘ φ) x = vertexMap K' h (φ x) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ :=
      SimplicialComplex.mem_space_iff.1 (hsub.space_eq.symm ▸ hφS hx : φ x ∈ K'.space)
    obtain ⟨g, hg⟩ := haff' s hs
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hs) h
    have hs₀ : s.image θ ∈ K₀.faces := hfaces ▸ mem_image_of_mem _ hs
    have hx₀ : x ∈ convexHull ℝ ((s.image θ : Finset _) : Set (Fin T.numVertices → ℝ)) := by
      rw [Finset.coe_image, image_congr fun v hv => hg (subset_convexHull ℝ _ hv)]
      refine (g.toAffineMap.image_convexHull (s : Set (EuclideanSpace ℝ (Fin 3)))).subset
        ⟨φ x, hxs, ?_⟩
      exact (hg hxs).symm.trans (hθφ x hx)
    rw [vertexMap_eq_affine hs hxs ha, vertexMap_eq_affine hs₀ hx₀
      (g := a.comp φ.toContinuousLinearMap.toContinuousAffineMap) fun v hv => ?_]
    · rfl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    have hφu' := hφθ u (hsp s hs (subset_convexHull ℝ _ hu))
    show a (φ (θ u)) = h (φ (θ u))
    rw [hφu', ha u hu]
  -- the piece in coordinates
  set D₀ := θ '' D
  have hDK : D ⊆ K.space := hD.trans interior_subset
  have hD₀ : D₀ ⊆ S := image_subset_iff.2 fun y hy => hθS (hDK hy)
  have hmem : ∀ x, x ∈ D₀ ↔ x ∈ S ∧ φ x ∈ D := fun x =>
    ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ ⟨hθS (hDK hy), (hφθ y (hDK hy)).symm ▸ hy⟩,
      fun ⟨hx, hy⟩ => ⟨φ x, hy, hθφ x hx⟩⟩
  have hX := T.isPLManifoldSet_geometricComplex hM
  have C : T.IsDiscCut K₀ (h ∘ φ) D₀ := by
    refine ⟨hX, hsub₀, hfin, fun v => P.ne_zero (φ v),
      P.isCompact.image_of_continuousOn (hθc.mono hDK), ?_⟩
    obtain ⟨U, hU, hDU⟩ := P.exists_isOpen
    refine ⟨φ ⁻¹' U, hU.preimage hφc, Set.ext fun x => ?_⟩
    simp only [hmem, hDU, mem_inter_iff, mem_preimage, mem_ofPred_eq, hspace', hsub.space_eq]
    exact ⟨fun ⟨hx, hU', hK', h0⟩ => ⟨hU', hx, (hval x hx).trans h0⟩,
      fun ⟨hU', hx, h0⟩ => ⟨hx, hU', hφS hx, (hval x hx).symm.trans h0⟩⟩
  let e₀ : D₀ ≃ₜ D :=
    { toFun := fun x => ⟨φ x, ((hmem x).1 x.2).2⟩
      invFun := fun y => ⟨θ y, mem_image_of_mem θ y.2⟩
      left_inv := fun x => Subtype.ext (hθφ x (hD₀ x.2))
      right_inv := fun y => Subtype.ext (hφθ y (hDK y.2))
      continuous_toFun := (hφc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuousOn_iff_continuous_domRestrict.1 (hθc.mono hDK))).subtype_mk _ }
  have : SimplyConnectedSpace D₀ := e₀.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace D₀ := e₀.isOpenEmbedding.locallyPathConnectedSpace
  have hcount : ∀ e ∈ T.tetraComplex.edges, (C.pattern.count e : ZMod 2) =
      ∑ v ∈ e, (φ ⁻¹' W).indicator 1 (unitVertex v) := by
    refine fun e he => count_pattern_eq_sides C
      (fun x hx hxf => (hmem x).2 ⟨hx, hfr (hφc.frontier_preimage_subset W hxf)⟩)
      (fun z hz => ?_) he
    refine (eventually_nhdsWithin_iff.2 <| (hφc.tendsto z).eventually
      (hsign _ ((hmem z).1 hz).2) |>.mono fun x hx hxS => ?_)
    rw [hval x hxS]
    exact hx
  have hzero : ∀ e : Finset (Fin T.numVertices),
      Disjoint D (convexHull ℝ (e.map ι : Set (EuclideanSpace ℝ (Fin 3)))) →
        C.pattern.count e = 0 :=
      fun e he => by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx hxe => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haP, -, -⟩ := Finset.mem_filter.1 ha
    obtain ⟨hz, -, hzD⟩ := C.zeroPoint_spec haP
    refine disjoint_left.1 he ((hmem _).1 hzD).2 (hmap e ▸ mem_image_of_mem φ ?_)
    exact hxe ▸ C.convexHull_subset (C.piece.mem_faces.1 haP).1
      (openFace_subset_convexHull a hz)
  refine ⟨C.pattern, C.isAcyclic_pattern, fun e ⟨F, hF, hFb⟩ => hzero e ?_,
    fun e he => hzero e (hν e he), ?_⟩
  · refine disjoint_left.2 fun y hyD hy => ?_
    rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxF : x ∈ closedSimplex F :=
      ⟨hx.1, fun v hv => hx.2 v fun hve => hv ((Finset.mem_filter.1 hF).2 hve)⟩
    have hxb := Triangulation.closedSimplex_subset_plBoundary hX hFb hxF
    have := (T.mem_plBoundary_iff hM ⟨x, hxb.1⟩).1 hxb
    have hfront : ((T.spaceHomeo ⟨x, hxb.1⟩ : K.space) : EuclideanSpace ℝ (Fin 3)) ∈
        frontier K.space :=
      image_manifoldBoundary_eq_frontier finrank_euclideanSpace_fin
        (hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ) ▸
        mem_image_of_mem _ this
    rw [hT, ← hφ] at hfront
    exact hfront.2 (hD hyD)
  · rw [Pattern.countOn_eq_sum_count, Nat.cast_sum,
      Finset.sum_congr rfl fun e he => hcount e (hμ he),
      hbd fun v => (φ ⁻¹' W).indicator 1 (unitVertex v)]
    simp [hφu, hp, hq]

end LowDimensionalTopology.Tower
