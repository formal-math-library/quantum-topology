import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.CommonSubdivision
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.ComplexIsotopy
import Canon.Lemmas.Triangulation.OfSpace

/-!
# Isotopic subdivisions of two triangulations of class `C¹`

Two triangulations of class `C¹` of a compact manifold have linear subdivisions with one complex
which are joined by isotopies of class `C¹`. A full subcomplex near which the one triangulation is
linear in the other can be kept.

## Main results

* `TriangulationB.IsOfClass.exists_isotopic_subdivision`
-/

open Set AbstractSimplicialComplex Canon Geometry
open DefectTQFT (coordinates)
open scoped Manifold Topology

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Isotopic subdivisions of two triangulations of class `C¹`.** On an open set `U` that contains
the boundary let the coordinates in `T'` be linear in those in `T`, and let `N` be a set of vertices
of `T` whose simplices lie in `U`. Then `T` has a linear subdivision `S`, and `T'` has one that is
the image of `S` under a homeomorphism `Φ`. The simplices with all vertices in `N` are not divided,
and their vertices keep their order. The two subdivisions are joined by isotopies of class `C¹` that
move neither points near the boundary nor points near these simplices. -/
theorem IsOfClass.exists_isotopic_subdivision [T2Space M] [CompactSpace M] [Nonempty M]
    {T T' : TriangulationB M} (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1) {U : Set M}
    (hU : IsOpen U) (hbd : I.boundary M ⊆ U) {q : Fin T.numVertices → Fin T'.numVertices → ℝ}
    (hq : ∀ x ∈ U, coordinates T' x = ∑ v, coordinates T x v • q v)
    {N : Set (Fin T.numVertices)}
    (hN : ∀ s ∈ T.faces, (s : Set (Fin T.numVertices)) ⊆ N → T.simplex s ⊆ U) :
    ∃ (S : TriangulationB M) (Φ : M ≃ₜ M) (p : Fin S.numVertices → Fin T.numVertices → ℝ)
      (p' : Fin S.numVertices → Fin T'.numVertices → ℝ) (i : N → Fin S.numVertices) (O : Set M),
      (∀ x, coordinates T x = ∑ j, coordinates S x j • p j) ∧
      (∀ x, coordinates T' (Φ x) = ∑ j, coordinates S x j • p' j) ∧
      StrictMono i ∧ (∀ v, p (i v) = Pi.single ↑v 1 ∧ p' (i v) = q v) ∧
      (∀ s : Finset N, s.map (Function.Embedding.subtype _) ∈ T.faces → s.image i ∈ S.faces) ∧
      IsClosed O ∧ Disjoint (I.boundary M) O ∧
      (∀ s ∈ T.faces, (s : Set (Fin T.numVertices)) ⊆ N → Disjoint (T.simplex s) O) ∧
      Relation.EqvGen (S.IsC1Step I O) (Homeomorph.refl M) Φ := by
  classical
  obtain ⟨K, f, hKf, hK, hfT, hf, hfs⟩ := hT.exists_isC1Complex
  obtain ⟨L, g, hLf, hL, hgT, hg, hgs⟩ := hT'.exists_isC1Complex
  let ℓ : (Fin T.numVertices → ℝ) →ᴬ[ℝ] (Fin T'.numVertices → ℝ) :=
    (Fintype.linearCombination ℝ q).toContinuousLinearMap.toContinuousAffineMap
  have hℓ : ∀ z, ℓ z = ∑ v, z v • q v := fun z => Fintype.linearCombination_apply ℝ q z
  let Q : Set (Fin T.numVertices → ℝ) :=
    ⋃ s ∈ {s ∈ T.faces | (s : Set (Fin T.numVertices)) ⊆ N}, closedFace s
  have hmem : ∀ v, unitVertex v ∈ Q ↔ v ∈ N := fun v => by
    constructor
    · intro h
      obtain ⟨s, ⟨-, hs⟩, hv⟩ := mem_iUnion₂.1 h
      exact hs (by_contra fun hvs => by simpa [unitVertex_apply] using hv.2 v hvs)
    · intro h
      exact mem_iUnion₂.2 ⟨{v}, ⟨T.singleton_mem v, by simpa using h⟩,
        single_mem_closedFace (Finset.mem_singleton_self v)⟩
  have hsQ : ∀ s : Finset (Fin T.numVertices),
      ((s.map unitVertex : Finset _) : Set (Fin T.numVertices → ℝ)) ⊆ Q ↔
        (s : Set (Fin T.numVertices)) ⊆ N := fun s => by
    rw [Finset.coe_map, image_subset_iff]
    exact forall₂_congr fun v _ => hmem v
  have hQ : GluingSpines.fullSet K Q = Q := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ⟨ht, htQ⟩, hzt⟩ := mem_iUnion₂.1 hz
      obtain ⟨s, hs, rfl⟩ := hKf.subset ht
      rw [convexHull_map_unitVertex] at hzt
      exact mem_iUnion₂.2 ⟨s, ⟨hs, (hsQ s).1 htQ⟩, hzt⟩
    · intro hz
      obtain ⟨s, ⟨hs, hsN⟩, hzs⟩ := mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨s.map unitVertex, ⟨hKf.superset (mem_image_of_mem _ hs),
        (hsQ s).2 hsN⟩, ?_⟩
      rw [convexHull_map_unitVertex]
      exact hzs
  have hLc : ∀ C ⊆ L.space, Convex ℝ C → C.Nonempty →
      ∃ u ∈ L.faces, C ⊆ convexHull ℝ (u : Set (Fin T'.numVertices → ℝ)) := fun C hC hCc hne => by
    obtain ⟨s, hs, hCs⟩ := exists_subset_closedFace hCc hne (hL ▸ hC)
    refine ⟨s.map unitVertex, hLf.superset (mem_image_of_mem _ hs), ?_⟩
    rw [convexHull_map_unitVertex]
    exact hCs
  have hcT : ∀ y (hy : y ∈ K.space), coordinates T (f y) = y := fun y hy => by
    rw [hfT ⟨y, hK.subset hy⟩]
    exact congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  have hcT' : ∀ y (hy : y ∈ L.space), coordinates T' (g y) = y := fun y hy => by
    rw [hgT ⟨y, hL.subset hy⟩]
    exact congrArg Subtype.val (T'.toHomeomorph.symm_apply_apply _)
  have hfc : ∀ x, f (coordinates T x) = x := fun x =>
    (hfT (T.toHomeomorph.symm x)).trans (T.toHomeomorph.apply_symm_apply x)
  have hgc : ∀ x, g (coordinates T' x) = x := fun x =>
    (hgT (T'.toHomeomorph.symm x)).trans (T'.toHomeomorph.apply_symm_apply x)
  obtain ⟨S₀, S₀', τ, Φ, Γ, A, hS₀, hSK, hkeep, hS₀', hτ, hΦ, hτQ, hA, hAs, hAQ, hfi, hgi⟩ :=
    hf.exists_common_subdivision (isC1Atlas_interiorExtChart I) hg hfs hgs hLc hU (fun p hp =>
      mem_iUnion₂.2 ⟨_, mem_range_self p, mem_extChartAt_source p,
        (I.isInteriorPoint_or_isBoundaryPoint p).resolve_right fun h => hp (hbd h)⟩) (ℓ := ℓ)
      (fun z hz hzU => by
        have h1 : ℓ z = coordinates T' (f z) := by rw [hℓ, hq _ hzU, hcT z hz]
        rw [h1]
        exact ⟨hL.superset (Subtype.prop _), hgc _⟩) hQ fun z hz => by
        obtain ⟨s, ⟨hs, hsN⟩, hzs⟩ := mem_iUnion₂.1 hz
        have hzR : z ∈ T.complex.stdRealization := mem_iUnion₂.2 ⟨s, hs, hzs⟩
        exact hN s hs hsN ⟨⟨z, hzR⟩, hzs, (hfT ⟨z, hzR⟩).symm⟩
  -- the vertices are numbered so that the given ones keep their order
  let r : (Fin T.numVertices → ℝ) → ℕ := Function.extend unitVertex (fun v => (v : ℕ)) 0
  obtain ⟨S, p, hpinj, hpr, hSf, hSp⟩ := exists_of_space_monotone S₀ hS₀
    ((Homeomorph.setCongr (hSK.space_eq.trans hK)).trans T.toHomeomorph) r
  have hST : ∀ y : S.complex.stdRealization,
      (T.toHomeomorph.symm (S.toHomeomorph y) : Fin T.numVertices → ℝ) = ∑ j, y.1 j • p j := hSp
  have hv : ∀ v : N, ∃ j, p j = unitVertex (v : Fin T.numVertices) := fun v => by
    have h1 : ({(v : Fin T.numVertices)} : Finset _).map unitVertex ∈ S₀.faces :=
      hkeep _ (hKf.superset (mem_image_of_mem _ (T.singleton_mem v))) ((hsQ _).2 (by simp))
    obtain ⟨s, -, hs⟩ := hSf.superset h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hs.superset (Finset.mem_map_of_mem unitVertex
      (Finset.mem_singleton_self (v : Fin T.numVertices))))
    exact ⟨j, hj⟩
  choose i hi using hv
  have hri : ∀ v, r (p (i v)) = v := fun v => by
    rw [hi]
    exact unitVertex.injective.extend_apply _ _ _
  -- the change is linear in the new coordinates
  have hτp : ∀ y : S.complex.stdRealization, τ (∑ j, y.1 j • p j) = ∑ j, y.1 j • τ (p j) := by
    intro y
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨a, ha⟩ := hτ (s.image p) (hSf ▸ mem_image_of_mem _ hs)
    have hy : ∑ j ∈ s, y.1 j = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) fun j _ hj => hys.2 j hj).trans hys.1.2
    have hp : ∀ j ∈ s, p j ∈ convexHull ℝ (s.image p : Set (Fin T.numVertices → ℝ)) :=
      fun j hj => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem p hj))
    rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by rw [hys.2 j hj, zero_smul],
      ← Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by rw [hys.2 j hj, zero_smul],
      ha ((convex_convexHull ℝ _).sum_mem (fun j _ => hys.1.1 j) hy hp)]
    exact (Canon.affine_map_finsetSum a s hy p).trans
      (Finset.sum_congr rfl fun j hj => by rw [ha (hp j hj)])
  have hSf' : ∀ y : S.complex.stdRealization, S.toHomeomorph y = f (∑ j, y.1 j • p j) := fun y =>
    hST y ▸ (hfc _).symm
  have hSg : ∀ y : S.complex.stdRealization,
      Γ.symm (Φ (S.toHomeomorph y)) = g (∑ j, y.1 j • τ (p j)) := fun y => by
    have h1 := (hΦ _ (hK.superset (hST y ▸ Subtype.prop _))).2
    rw [← hτp, Homeomorph.symm_apply_eq, h1, ← hSf']
  have hST' : ∀ y : S.complex.stdRealization,
      (T'.toHomeomorph.symm (Γ.symm (Φ (S.toHomeomorph y))) : Fin T'.numVertices → ℝ) =
        ∑ j, y.1 j • τ (p j) := fun y => by
    rw [hSg, ← hτp]
    exact hcT' _ (hΦ _ (hK.superset (hST y ▸ Subtype.prop _))).1
  have hS := hT.of_linear hST
  have hS' := IsOfClass.of_linear (S := S.mapHomeomorph (Φ.trans Γ.symm)) hT' hST'
  have hAb : Disjoint (I.boundary M) A := disjoint_left.2 fun x hx hxA => by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := mem_iUnion₂.1 (hAs hxA)
    exact (I.disjoint_interior_boundary (M := M)).notMem_of_mem_left
      (isInteriorPoint_of_mem_source_interiorExtChart I hy) hx
  have h1 := hS.reflTransGen_isC1Step (fun s hs => hSf.subset (mem_image_of_mem _ hs)) hSf' hA hAb
    hfi
  have h2 := hS'.reflTransGen_isC1Step (p := fun j => τ (p j)) (L := S₀') (fun s hs => by
    rw [hS₀', ← hSf, image_image]
    exact ⟨s, hs, Finset.image_image⟩) hSg hA hAb hgi
  refine ⟨S, Φ.trans Γ.symm, p, fun j => τ (p j), i, A, fun x => ?_, fun x => ?_,
    fun v w hvw => ?_, fun v => ⟨hi v, ?_⟩, fun s hs => ?_, hA, hAb, fun s hs hsN => ?_, ?_⟩
  · have h := hST (S.toHomeomorph.symm x)
    rwa [Homeomorph.apply_symm_apply] at h
  · have h := hST' (S.toHomeomorph.symm x)
    rwa [Homeomorph.apply_symm_apply] at h
  · refine lt_of_not_ge fun h => (Subtype.coe_lt_coe.2 hvw).not_ge ?_
    have := hpr h
    simp only [Function.comp_apply, hri] at this
    exact Fin.le_def.2 this
  · show τ (p (i v)) = q v
    rw [hi, hτQ ((hmem v).2 v.2), hℓ]
    simp [unitVertex_apply]
  · obtain ⟨s', hs', he⟩ := hSf.superset (hkeep _ (hKf.superset (mem_image_of_mem _ hs))
      ((hsQ _).2 (by simp)))
    have h3 : s.image i = s' := Finset.image_injective hpinj <| by
      rw [he, Finset.image_image, Finset.map_map, Finset.map_eq_image]
      exact Finset.image_congr fun v _ => hi v
    exact h3 ▸ hs'
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← hfT]
    exact hAQ _ (mem_iUnion₂.2 ⟨s, ⟨hs, hsN⟩, hy⟩)
  · have h3 : Relation.ReflTransGen (S.IsC1Step I A) (Φ.trans Γ.symm) Φ := by
      have h : Relation.ReflTransGen (S.IsC1Step I A) (Φ.trans Γ.symm) ((Φ.trans Γ.symm).trans Γ) :=
        h2.lift (fun X : M ≃ₜ M => (Φ.trans Γ.symm).trans X)
          fun X Y ⟨P, hP, hPA, hXY⟩ => ⟨P, hP, hPA, hXY ▸ rfl⟩
      rwa [show (Φ.trans Γ.symm).trans Γ = Φ from Homeomorph.ext fun x => by simp] at h
    exact .trans _ _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h1)
      (.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h3))

end TriangulationB
