/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.Triangulation.SurfaceLink

/-!
# The ghost completion of a filling

The bases of a filling are the boundary of its complex: a triangle is in one tetrahedron if it is
a triangle of a base and in two otherwise, and the signs of the filling cancel along the latter.
So the cone over the bases completes the complex to a singular manifold, oriented by the signs.

## Main definitions

* `HQFT.StateSum.Filling.baseComplex`: the complex of the two bases inside a filling.

## Main results

* `HQFT.StateSum.Filling.isManifoldPair`: a filling and its bases are a manifold with boundary.
* `HQFT.StateSum.Filling.isSingularManifold_coneCompletion`: the completion is a singular
  manifold.
* `HQFT.StateSum.Filling.isOrientation_signedOrderings_neg`: the signs orient the complex.
-/

open AlgebraicTopology PreAbstractSimplicialComplex
open scoped Manifold

universe u v'

noncomputable section

namespace TriangulationB

/-- A map of spaces that is simplicial on injectively renamed vertices carries the barycentre of
a face to that of its image. -/
theorem barycentre_image_eq {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {T : TriangulationB M} {T' : TriangulationB N} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : Function.Injective ι) {f : M → N}
    (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = f (T.toHomeomorph y))
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hs' : s.image ι ∈ T'.faces) :
    T'.barycentre (s.image ι) hs' = f (T.barycentre s hs) :=
  happly _ _ fun v => by
    simp [barycentreCoord, Finset.card_image_of_injective _ hι, hι.eq_iff]

/-- Over a simplicial map a face whose barycentre lies in the image is the image of a face, if
it has as many vertices as a face of the source can have. -/
theorem exists_image_eq_of_barycentre_eq {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {T : TriangulationB M} {T' : TriangulationB N} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : Function.Injective ι) (hmem : ∀ s ∈ T.complex.faces, s.image ι ∈ T'.complex.faces)
    {f : M → N}
    (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = f (T.toHomeomorph y))
    {t : Finset (Fin T'.numVertices)} (ht : t ∈ T'.faces) {z : M}
    (hz : f z = T'.barycentre t ht) (hcard : ∀ s ∈ T.faces, s.card ≤ t.card) :
    ∃ s ∈ T.faces, s.image ι = t := by
  obtain ⟨y', hy'⟩ :=
    HQFT.StateSum.exists_extend_mem_stdRealization hι hmem (T.toHomeomorph.symm z)
  have hcoord : (T'.barycentreCoord t ht : Fin T'.numVertices → ℝ) = y' := by
    refine congrArg Subtype.val (T'.toHomeomorph.injective ?_)
    rw [happly (T.toHomeomorph.symm z) y' fun v => by rw [hy', hι.extend_apply],
      Homeomorph.apply_symm_apply, hz]
    rfl
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm z).2
  refine ⟨s, hs, (Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_).symm⟩
  · have hpos : (T'.barycentreCoord t ht : Fin T'.numVertices → ℝ) i ≠ 0 := by
      simp [barycentreCoord, hi, Finset.card_ne_zero_of_mem hi]
    rw [hcoord, hy'] at hpos
    obtain ⟨j, rfl⟩ : ∃ j, ι j = i := by
      by_contra h
      exact hpos (Function.extend_apply' _ _ _ h)
    rw [hι.extend_apply] at hpos
    exact Finset.mem_image_of_mem ι
      (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hpos)
  · rw [Finset.card_image_of_injective _ hι]
    exact hcard s hs

end TriangulationB

namespace HQFT.StateSum.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

/-- The complex of the two bases inside a filling. -/
def baseComplex : PreAbstractSimplicialComplex (Fin F.T.numVertices) :=
  m₀.T.complex.toPreAbstractSimplicialComplex.map F.ι₀ ⊔
    m₁.T.complex.toPreAbstractSimplicialComplex.map F.ι₁

/-- The faces of the bases. -/
theorem mem_baseComplex {t : Finset (Fin F.T.numVertices)} :
    t ∈ F.baseComplex.faces ↔
      (∃ s ∈ m₀.T.faces, s.image F.ι₀ = t) ∨ ∃ s ∈ m₁.T.faces, s.image F.ι₁ = t :=
  Iff.rfl

/-- The bases lie in the filling. -/
theorem baseComplex_le : F.baseComplex ≤ F.T.complex.toPreAbstractSimplicialComplex := by
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact F.mem₀ s hs
  · exact F.mem₁ s hs

/-- A triangle of a filling is one of a base exactly when its barycentre is on the boundary. -/
theorem barycentre_mem_boundary_iff {t : Finset (Fin F.T.numVertices)} (ht : t ∈ F.T.faces)
    (h3 : t.card = 3) :
    F.T.barycentre t ht ∈ (𝓡∂ 3).boundary W.W ↔ t ∈ F.baseComplex.faces := by
  constructor
  · intro h
    rw [← W.range_union] at h
    rcases h with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl (TriangulationB.exists_image_eq_of_barycentre_eq F.injective₀ F.mem₀ F.apply₀
        ht hz fun s hs => h3 ▸ m₀.T.card_le_of_chartedSpace (n := 2) hs)
    · exact Or.inr (TriangulationB.exists_image_eq_of_barycentre_eq F.injective₁ F.mem₁ F.apply₁
        ht hz fun s hs => h3 ▸ m₁.T.card_le_of_chartedSpace (n := 2) hs)
  · rw [← W.range_union]
    rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨_, (TriangulationB.barycentre_image_eq F.injective₀ F.apply₀ hs ht).symm⟩
    · exact Or.inr ⟨_, (TriangulationB.barycentre_image_eq F.injective₁ F.apply₁ hs ht).symm⟩

/-- A vertex of a filling on the boundary is a vertex of a triangle of a base. -/
theorem exists_triangle_of_vertex_mem_boundary {v : Fin F.T.numVertices}
    (hv : F.T.vertex v ∈ (𝓡∂ 3).boundary W.W) :
    ∃ t ∈ F.baseComplex.faces, v ∈ t ∧ t.card = 3 := by
  obtain ⟨t, ht, hvt, h3, hb⟩ := F.T.exists_boundary_triangle_of_vertex_mem_boundary hv
  exact ⟨t, (F.barycentre_mem_boundary_iff ht h3).1 hb, hvt, h3⟩

/-- The vertices of the bases are on the boundary. -/
theorem vertex_mem_boundary {v : Fin F.T.numVertices}
    (hv : v ∈ Set.range F.ι₀ ∪ Set.range F.ι₁) : F.T.vertex v ∈ (𝓡∂ 3).boundary W.W := by
  rw [← W.range_union]
  rcases hv with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨_, (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F.apply₀
      F.injective₀ a).symm⟩
  · exact Or.inr ⟨_, (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F.apply₁
      F.injective₁ b).symm⟩

/-- A face of the bases has three vertices or fewer. -/
theorem card_le_three_of_mem_baseComplex {t : Finset (Fin F.T.numVertices)}
    (ht : t ∈ F.baseComplex.faces) : t.card ≤ 3 := by
  rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact Finset.card_image_le.trans (m₀.T.card_le_of_chartedSpace (n := 2) hs)
  · exact Finset.card_image_le.trans (m₁.T.card_le_of_chartedSpace (n := 2) hs)

/-- The link of a vertex in the bases is a circle. -/
theorem isCircle_link_baseComplex {v : Fin F.T.numVertices}
    (hv : ({v} : Finset _) ∈ F.baseComplex.faces) : (F.baseComplex.link {v}).IsCircle := by
  have hrange : v ∈ Set.range F.ι₀ ∪ Set.range F.ι₁ := by
    rcases hv with ⟨s, -, h⟩ | ⟨s, -, h⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ▸ Finset.mem_singleton_self v : v ∈ s.image _)
      exact Or.inl ⟨a, ha⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ▸ Finset.mem_singleton_self v : v ∈ s.image _)
      exact Or.inr ⟨a, ha⟩
  obtain ⟨t, ht, hvt, h3⟩ :=
    F.exists_triangle_of_vertex_mem_boundary (F.vertex_mem_boundary hrange)
  rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨a, has, rfl⟩ := Finset.mem_image.1 hvt
    rw [Finset.card_image_of_injective _ F.injective₀] at h3
    rw [baseComplex, link_sup_of_not_mem (Finset.singleton_nonempty _) ?_,
      ← Finset.image_singleton F.ι₀ a, link_map _ F.injective₀]
    · exact (m₀.T.isCircle_link_singleton hs h3 has).map F.injective₀
    · rintro ⟨s', hs', (h : s'.image F.ι₁ = {F.ι₀ a})⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1
        (h.symm.subset (Finset.mem_singleton_self (F.ι₀ a)))
      exact F.ι₀_ne_ι₁ a b hb.symm
  · obtain ⟨a, has, rfl⟩ := Finset.mem_image.1 hvt
    rw [Finset.card_image_of_injective _ F.injective₁] at h3
    rw [baseComplex, sup_comm, link_sup_of_not_mem (Finset.singleton_nonempty _) ?_,
      ← Finset.image_singleton F.ι₁ a, link_map _ F.injective₁]
    · exact (m₁.T.isCircle_link_singleton hs h3 has).map F.injective₁
    · rintro ⟨s', hs', (h : s'.image F.ι₀ = {F.ι₁ a})⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1
        (h.symm.subset (Finset.mem_singleton_self (F.ι₁ a)))
      exact F.ι₀_ne_ι₁ b a hb

/-- A filling and its bases are a manifold with boundary. -/
theorem isManifoldPair :
    IsManifoldPair F.T.complex.toPreAbstractSimplicialComplex F.baseComplex where
  finite := Set.toFinite _
  card_le _ hs := F.T.card_le_four_of_chartedSpace hs
  le := F.baseComplex_le
  exists_tetrahedron _ hs := F.T.exists_tetrahedron_superset hs
  apex _ ht h3 := F.T.exists_apex_of_mem_boundary (F.baseComplex_le ht) h3
    ((F.barycentre_mem_boundary_iff _ h3).2 ht)
  two_apexes _ ht h3 hL := F.T.exists_two_apexes_of_notMem_boundary ht h3
    (mt (F.barycentre_mem_boundary_iff ht h3).1 hL)
  card_le_three _ hs := F.card_le_three_of_mem_baseComplex hs
  isCircle_link _ hv := F.isCircle_link_baseComplex hv
  connected_link _ he h2 _ _ ha hb := F.T.connected_link_edge he h2 ha hb

/-- Every triangle of a base is in exactly one tetrahedron. -/
theorem exists_unique_apex {t : Finset (Fin F.T.numVertices)} (ht : t ∈ F.baseComplex.faces)
    (h3 : t.card = 3) : ∃ a, ∀ y, (y ∉ t ∧ insert y t ∈ F.T.faces) ↔ y = a :=
  F.isManifoldPair.apex t ht h3

/-- The signs of a filling cancel along the triangles common to two tetrahedra. -/
theorem sign_cancel {s s' : F.T.Simplex 3} (hne : s ≠ s') {i i' : Fin 4}
    (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) :
    (-1) ^ (i : ℕ) * (F.sign s : ℤ) + (-1) ^ (i' : ℕ) * (F.sign s' : ℤ) = 0 :=
  F.T.neg_one_pow_mul_add_eq_zero_of_boundary_mem F.sign F.isFundamentalCycle.2.1 hne h

/-- The opposite signs, with which the state sum is taken, orient the complex as well. -/
theorem isOrientation_signedOrderings_neg :
    F.T.complex.toPreAbstractSimplicialComplex.IsOrientation
      (F.T.signedOrderings fun s => -F.sign s) :=
  TriangulationB.isOrientation_signedOrderings _ (fun _ hs => F.T.card_le_four_of_chartedSpace hs)
    fun s s' i i' hne h => by
      have := F.sign_cancel hne h
      simp only [Units.val_neg, mul_neg]
      linarith

variable {V : Type*} [DecidableEq V] {f : Fin F.T.numVertices → V}

/-- A filling with the cone over its bases from a new vertex is a singular manifold. -/
theorem isSingularManifold_coneCompletion (hf : Function.Injective f) {g : V}
    (hg : ∀ i, f i ≠ g) :
    ((F.T.complex.toPreAbstractSimplicialComplex.map f).coneCompletion (F.baseComplex.map f)
      g).IsSingularManifold :=
  (F.isManifoldPair.map hf).isSingularManifold_coneCompletion fun h => by
    obtain ⟨i, -, hi⟩ := (vertices_map F.T.complex.toPreAbstractSimplicialComplex f).subset h
    exact hg i hi

end HQFT.StateSum.Filling

end
