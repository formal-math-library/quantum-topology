/-
Signatures of maps from a sphere to itself.
-/
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.PointFibre
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SimplicialComplex.SegmentCircleManifold

/-!
# Signatures of maps from a sphere to itself

* `ComplementaryLemmas.signature_eq_of_localSign`: for a map to `Σʳ` from a manifold of dimension `r`, the
  signature is the sum of the local signs over the points of almost every fibre.
* `ComplementaryLemmas.signature_eq_of_toFun_eq_id`, `ComplementaryLemmas.exists_fibreSignature_id`: the identity
  of `Σʳ` has the signature `1`, and `-1` when the two sides carry opposite orientations.
* `ComplementaryLemmas.isRationalHomologyManifold_simplexSphereComplex`: the boundary `Σʳ` of the
  `(r + 1)`-simplex is a rational homology manifold of dimension `r`.
-/

open AlgebraicTopology Geometry Topology

namespace ComplementaryLemmas

section Ridges

variable {r : ℕ}

/-- A point of the sphere `Σʳ` has nonnegative coordinates of sum `1`, one of which vanishes. -/
theorem mem_space_simplexSphereComplex {y : Fin (r + 2) → ℝ} :
    y ∈ (simplexSphereComplex r).space ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1 ∧ ∃ k, y k = 0 := by
  have hreal : SimplicialComplex.IsBasisRealization (simplexSphereComplex r)
    (AbstractSimplicialComplex.simplexSphere r).toPreAbstractSimplicialComplex := rfl
  constructor
  · intro hy
    obtain ⟨s, hs, h0, -, hzero⟩ := (hreal.mem_space_iff y).1 hy
    refine ⟨h0, (hreal.sum_eq_one hy).2, ?_⟩
    by_contra! hne
    exact hs.2 (Finset.eq_univ_iff_forall.2 fun j => by_contra fun hj => hne j (hzero j hj))
  · rintro ⟨h0, hsum, k, hk⟩
    refine (hreal.mem_space_iff y).2 ⟨{k}ᶜ, (AbstractSimplicialComplex.simplexSphere.facet r k).mem,
      h0, ?_, fun j hj => ?_⟩
    · rw [← hsum, ← Finset.sum_add_sum_compl {k}]
      simp [hk]
    · simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hj
      rw [hj, hk]

/-- A point with nonnegative coordinates of sum `1` lies in the simplex on the basis vectors where
it has a positive coordinate. -/
theorem mem_convexHull_image_single {y : Fin (r + 2) → ℝ} (h0 : ∀ j, 0 ≤ y j)
    (hsum : ∑ j, y j = 1) {s : Finset (Fin (r + 2))} (hs : ∀ j, j ∉ s → y j = 0) :
    y ∈ convexHull ℝ ((s.image fun j => (Pi.single j 1 : Fin (r + 2) → ℝ) : Finset _) :
      Set (Fin (r + 2) → ℝ)) := by
  have hy : y = ∑ j ∈ s, y j • (Pi.single j 1 : Fin (r + 2) → ℝ) := by
    rw [Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by rw [hs j hj, zero_smul]]
    exact pi_eq_sum_univ' y
  rw [hy]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) ?_ fun j hj =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))
  rw [← hsum]
  exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj => hs j hj

/-- The points of the sphere `Σʳ` that are not in the interior of an `r`-simplex form a
lower-dimensional set. -/
theorem isLowerDimensional_ridges (r : ℕ) : IsLowerDimensional r
    {y | y ∈ (simplexSphereComplex r).space ∧ ¬ ∃ k, y k = 0 ∧ ∀ j ≠ k, 0 < y j} := by
  classical
  refine ⟨(Finset.univ.filter fun s : Finset (Fin (r + 2)) => s.card ≤ r).image
    fun s => s.image fun j => (Pi.single j 1 : Fin (r + 2) → ℝ), fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.card_image_le.trans (Finset.mem_filter.1 hs).2
  · rintro y ⟨hy, hne⟩
    obtain ⟨h0, hsum, k, hk⟩ := mem_space_simplexSphereComplex.1 hy
    have hnot : ¬ ∀ j ≠ k, 0 < y j := fun h => hne ⟨k, hk, h⟩
    push Not at hnot
    obtain ⟨l, hlk, hl⟩ := hnot
    have hl0 : y l = 0 := le_antisymm hl (h0 l)
    refine Set.mem_biUnion (x := ({k, l}ᶜ : Finset (Fin (r + 2))).image fun j =>
      (Pi.single j 1 : Fin (r + 2) → ℝ)) ?_ (mem_convexHull_image_single h0 hsum fun j hj => ?_)
    · refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_⟩))
      rw [Finset.card_compl, Finset.card_pair hlk.symm, Fintype.card_fin]
      omega
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_not] at hj
      rcases hj with rfl | rfl
      · exact hk
      · exact hl0

end Ridges

section Criterion

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices] {F : FibreSignature K r 0}

/-- **The signature as a sum of local signs.** Let `F` be a map to `Σʳ` from a manifold of dimension
`r`. If, for `y` in the interiors of the `r`-simplices but off a lower-dimensional set, the fibre is
finite, the map has local signs at its points, and these have the sum `c`, then `c` is the signature
of `F`. -/
theorem signature_eq_of_localSign {c : ℤ} {B : Set (Fin (r + 2) → ℝ)} (hB : IsLowerDimensional r B)
    (h : ∀ (y : Fin (r + 2) → ℝ) (k : Fin (r + 2)), y k = 0 → (∀ j ≠ k, 0 < y j) → ∑ j, y j = 1 →
      y ∉ B → ∃ (S : Finset K.space) (ε : K.space → ℤˣ), (∀ x, ambientMap F x = y ↔ x ∈ S) ∧
        (∀ x ∈ S, HasLocalSign (n := r) F.orientation F.sphereOrientation (ambientMap F) x (ε x)) ∧
        ∑ x ∈ S, (ε x : ℤ) = c) : F.signature = c := by
  refine signature_eq_of_isCommonSignature (isLowerDimensional_mono
    (isLowerDimensional_union (isLowerDimensional_ridges r) hB) ?_)
  rintro y ⟨hy, hne⟩
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨k, hk, hpos⟩ := not_not.1 fun hn => hcon.1 ⟨hy, hn⟩
  obtain ⟨S, ε, hS, hε, hsum⟩ := h y k hk hpos (mem_space_simplexSphereComplex.1 hy).2.1 hcon.2
  exact hne ⟨nonempty_orientedFibre S.finite_toSet hS hε, fun L =>
    (signature_eq_sum_localSign hpos hS hε L).trans hsum⟩

end Criterion

section Identity

variable {r : ℕ}

/-- The complex `Σʳ` realises the complex of the proper subsets of the vertices on the basis
vectors. -/
theorem isBasisRealization_simplexSphereComplex (r : ℕ) :
    SimplicialComplex.IsBasisRealization (simplexSphereComplex r)
      (AbstractSimplicialComplex.simplexSphere r).toPreAbstractSimplicialComplex :=
  rfl

/-- The simplex of `Σʳ` opposite to the vertex `k`. -/
noncomputable def facetSimplex (k : Fin (r + 2)) :
    (simplexSphereComplex r).abstractComplex.Simplex r where
  vertices := ({k}ᶜ : Finset (Fin (r + 2))).map
    (isBasisRealization_simplexSphereComplex r).vertexEquiv.toEmbedding
  mem := ((isBasisRealization_simplexSphereComplex r).mem_iff_map_vertexEquiv_mem _).1
    (AbstractSimplicialComplex.simplexSphere.facet r k).mem
  card_eq := by
    rw [Finset.card_map]
    exact (AbstractSimplicialComplex.simplexSphere.facet r k).card_eq

/-- The vertices of the simplex of `Σʳ` opposite to `k` are the other basis vectors. -/
theorem map_vertices_facetSimplex (k : Fin (r + 2)) :
    (facetSimplex k).vertices.map (Function.Embedding.subtype _) =
      ({k}ᶜ : Finset (Fin (r + 2))).image fun j => (Pi.single j 1 : Fin (r + 2) → ℝ) := by
  rw [facetSimplex, Finset.map_map, Finset.map_eq_image]
  rfl

/-- Every `r`-simplex of `Σʳ` is opposite to exactly one vertex. -/
theorem bijective_facetSimplex : Function.Bijective (facetSimplex (r := r)) := by
  have himage := Finset.image_injective
    (SimplicialComplex.single_one_injective' (V := Fin (r + 2)))
  constructor
  · intro k l hkl
    have h := map_vertices_facetSimplex k
    rw [hkl, map_vertices_facetSimplex] at h
    exact (Finset.singleton_injective (compl_injective (himage h))).symm
  · intro t
    have ht : t.vertices.map (Function.Embedding.subtype _) ∈ (simplexSphereComplex r).faces :=
      t.mem
    rw [isBasisRealization_simplexSphereComplex r] at ht
    obtain ⟨u, hu, hut⟩ := ht
    have hcard : u.card = r + 1 := by
      have h := congrArg Finset.card hut
      rw [Finset.card_map, t.card_eq] at h
      exact (Finset.card_image_of_injective u SimplicialComplex.single_one_injective').symm.trans h
    obtain ⟨k, hk⟩ := (AbstractSimplicialComplex.simplexSphere.facet_bijective r).2 ⟨u, hu, hcard⟩
    refine ⟨k, AbstractSimplicialComplex.Simplex.ext (Finset.map_injective
      (Function.Embedding.subtype (· ∈ (simplexSphereComplex r).vertices)) ?_)⟩
    have hku : ({k}ᶜ : Finset (Fin (r + 2))) = u :=
      congrArg AbstractSimplicialComplex.Simplex.vertices hk
    exact (map_vertices_facetSimplex k).trans (hku ▸ hut)

variable [LinearOrder (simplexSphereComplex r).vertices]

/-- A point of `Σʳ` with vanishing coordinate at `k` lies in the simplex opposite to `k`. -/
theorem mem_convexHull_facetSimplex {k : Fin (r + 2)} {y : Fin (r + 2) → ℝ}
    (hy : y ∈ (simplexSphereComplex r).space) (hk : y k = 0) :
    y ∈ convexHull ℝ (Set.range fun j => ((facetSimplex k).vertex j : Fin (r + 2) → ℝ)) := by
  obtain ⟨h0, hsum, -⟩ := mem_space_simplexSphereComplex.1 hy
  rw [convexHull_range_vertex, map_vertices_facetSimplex]
  refine mem_convexHull_image_single h0 hsum fun j hj => ?_
  simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hj
  rw [hj, hk]

/-- Near a point all of whose coordinates but that at `k` are positive, the sphere `Σʳ` is the
simplex opposite to `k`. -/
theorem eventually_mem_facetSimplex {k : Fin (r + 2)} {x : (simplexSphereComplex r).space}
    (hpos : ∀ j ≠ k, 0 < (x : Fin (r + 2) → ℝ) j) :
    ∀ᶠ p : (simplexSphereComplex r).space in 𝓝 x, (p : Fin (r + 2) → ℝ) ∈
      convexHull ℝ (Set.range fun j => ((facetSimplex k).vertex j : Fin (r + 2) → ℝ)) := by
  have hev : ∀ᶠ p : (simplexSphereComplex r).space in 𝓝 x, ∀ j, j ≠ k →
      0 < (p : Fin (r + 2) → ℝ) j :=
    Filter.eventually_all.2 fun j => by
      by_cases hj : j = k
      · exact Filter.Eventually.of_forall fun q h => absurd hj h
      · exact (((continuous_apply j).comp continuous_subtype_val).continuousAt.eventually
          (lt_mem_nhds (hpos j hj))).mono fun q hq _ => hq
  refine hev.mono fun p hp => mem_convexHull_facetSimplex p.2 ?_
  obtain ⟨-, -, l, hl⟩ := mem_space_simplexSphereComplex.1 p.2
  by_contra hk
  exact (hp l fun hlk => hk (hlk ▸ hl)).ne' hl

/-- **The identity of the sphere.** The identity of `Σʳ` has the signature `1` when both sides carry
the same orientation, and `-1` when they carry opposite ones. -/
theorem signature_eq_of_toFun_eq_id {F : FibreSignature (simplexSphereComplex r) r 0}
    (hF : ∀ x, F.toFun x = x) {c : ℤˣ}
    (hc : ∀ s : (simplexSphereComplex r).abstractComplex.Simplex r,
      F.orientation.sign s = c * F.sphereOrientation.sign s) : F.signature = c := by
  refine signature_eq_of_localSign (B := ∅) ⟨∅, by simp, by simp⟩ fun y k hk hpos hsum _ => ?_
  have hy : y ∈ (simplexSphereComplex r).space := mem_space_simplexSphereComplex.2
    ⟨fun j => by
      by_cases hj : j = k
      · rw [hj, hk]
      · exact (hpos j hj).le, hsum, k, hk⟩
  have hid : ∀ x, ambientMap F x = x := fun x => congrArg Subtype.val (hF x)
  refine ⟨{⟨y, hy⟩}, fun _ => c, fun x => ?_, fun x hx => ?_, by simp⟩
  · rw [hid, Finset.mem_singleton]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · obtain rfl := Finset.mem_singleton.1 hx
    refine ⟨facetSimplex k, facetSimplex k, LinearMap.id, 1,
      (eventually_mem_facetSimplex hpos).mono fun p hp => ⟨hp, ?_⟩, ?_, fun j => ?_, ?_⟩
    · rw [hid, hid]
      simp
    · rw [hid]
      exact mem_convexHull_facetSimplex hy hk
    · simp [Matrix.one_apply]
    · have h1 : c * F.orientation.sign (facetSimplex k) *
          F.sphereOrientation.sign (facetSimplex k) = 1 := by
        rw [hc, ← mul_assoc c, Int.units_mul_self, one_mul, Int.units_mul_self]
      rw [Matrix.det_one, mul_one]
      exact h1 ▸ by norm_num

end Identity

section Existence

/-- The boundary `Σʳ` of the `(r + 1)`-simplex is a rational homology manifold of dimension `r`. -/
theorem isRationalHomologyManifold_simplexSphereComplex (r : ℕ) :
    (simplexSphereComplex r).IsRationalHomologyManifold r := by
  have hspace : (simplexSphereComplex r).space =
      (AbstractSimplicialComplex.simplexBoundaryB r).stdRealization := by
    ext y
    rw [mem_space_simplexSphereComplex, Manifold.mem_realization_simplexBoundary_iff]
    exact (and_assoc (a := ∀ j, 0 ≤ y j)).symm
  have hfin := SimplicialComplex.isLocallyFinite_of_finite
    (isBasisRealization_simplexSphereComplex r).finite_faces
  have h := hfin.isRationalHomologyManifold_of_homeomorph (F := EuclideanSpace ℝ (Fin r))
      ((Homeomorph.setCongr hspace).trans (Manifold.simplexBoundaryHomeomorphSphere r))
  rwa [finrank_euclideanSpace_fin] at h

variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}

/-- The identity of the polyhedron of a finite complex is piecewise linear. -/
theorem isPiecewiseLinear_id (hK : K.faces.Finite) : K.IsPiecewiseLinear K id := by
  have hid : K.IsSimplexwiseLinear K id := fun s hs =>
    ⟨s, hs, AffineMap.id ℝ E, fun x hx => ⟨rfl, hx⟩⟩
  exact ⟨K, rfl, hid, fun t _ => hK.subset (Set.sep_subset _ _), hid⟩

/-- The identity of `Σʳ`, with any orientations on the two sides, is a map whose fibres have a
signature. -/
theorem exists_fibreSignature_id {r : ℕ} [LinearOrder (simplexSphereComplex r).vertices]
    (o o' : (simplexSphereComplex r).CycleOrientation r) :
    ∃ F : FibreSignature (simplexSphereComplex r) r 0, F.toFun = id ∧ F.orientation = o ∧
      F.sphereOrientation = o' :=
  ⟨⟨isRationalHomologyManifold_simplexSphereComplex r, o, o', id, isPiecewiseLinear_id o.finite⟩,
    rfl, rfl, rfl⟩

end Existence

end ComplementaryLemmas
