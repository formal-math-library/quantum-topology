/-
Ordered triangulations of bordisms and of closed manifolds as fillings.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.DefectTQFT.Proofs.PL.Filling
import Canon.DefectTQFT.Proofs.PL.Chains.SignOrientation
import Canon.Lemmas.Triangulation.Linearisation

/-!
# Triangulated bordisms as fillings

The boundary points of a triangulated bordism are those supported in the images of the simplices
of the two ends, so the triangulation is a filling of these images. A triangulation of class `C¹`
of a manifold without boundary is a filling of the empty complex. The signs of the fundamental
cycles orient these fillings.

* `DefectTQFT.BordismTriangulation.endFaces`: the images of the simplices of the ends.
* `DefectTQFT.BordismTriangulation.isBoundarySet_endFaces`: they form the boundary.
* `DefectTQFT.BordismTriangulation.isFilling`: triangulated bordisms.
* `DefectTQFT.isFilling_of_boundaryless`: manifolds without boundary.
* `DefectTQFT.BordismTriangulation.isOrientation`, `DefectTQFT.isOrientation_of_boundaryless`:
  the orientations.
-/

open Finset Pachner AbstractSimplicialComplex
open Canon.Stellar (baseFaces)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] [Infinite V]

section Bordism

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The images in a triangulated bordism of the simplices of its two ends. -/
def BordismTriangulation.endFaces (τ : BordismTriangulation W τ₁ τ₂) :
    Set (Finset (Fin τ.toTriangulation.numVertices)) :=
  (fun r => r.image τ.inVertex) '' τ₁.toTriangulation.faces ∪
    (fun r => r.image τ.outVertex) '' τ₂.toTriangulation.faces

/-- A point supported in the image of a simplex is the image of a point of that simplex, and the
other way round. -/
theorem exists_point_of_injective {A : Type*} [TopologicalSpace A] {S : TriangulationB A}
    {N : ℕ} {L : AbstractSimplicialComplex (Fin N)} {f : Fin S.numVertices → Fin N}
    (hf : Function.Injective f) (hmem : ∀ r ∈ S.faces, r.image f ∈ L.faces) :
    (∀ y : L.stdRealization, ∀ r ∈ S.faces,
        univ.filter (fun i => (y : Fin N → ℝ) i ≠ 0) = r.image f →
        ∃ z : S.complex.stdRealization, ∀ v, (y : Fin N → ℝ) (f v) = z.1 v) ∧
      ∀ z : S.complex.stdRealization, ∃ y : L.stdRealization,
        (∀ v, (y : Fin N → ℝ) (f v) = z.1 v) ∧
          ∃ r ∈ S.faces, univ.filter (fun i => (y : Fin N → ℝ) i ≠ 0) = r.image f := by
  classical
  constructor
  · intro y r hr hy
    obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
    refine ⟨⟨fun v => y.1 (f v), Set.mem_iUnion₂.2 ⟨r, hr, ⟨fun v => hyt.1.1 _, ?_⟩,
      fun v hv => by_contra fun h => hv ?_⟩⟩, fun _ => rfl⟩
    · have h : ∑ i ∈ r.image f, y.1 i = 1 := by
        rw [← hy, sum_filter_ne_zero]
        exact hyt.1.2
      rw [sum_image hf.injOn] at h
      rw [← h]
      refine (sum_subset (subset_univ r) fun v _ hv => ?_).symm
      by_contra h'
      exact hv ((hf.mem_finset_image).1 (hy ▸ mem_filter.2 ⟨mem_univ _, h'⟩))
    · exact (hf.mem_finset_image).1 (hy ▸ mem_filter.2 ⟨mem_univ _, h⟩)
  · intro z
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 z.2
    let y : Fin N → ℝ := Function.extend f z.1 0
    have hyf : ∀ v, y (f v) = z.1 v := fun v => hf.extend_apply _ _ v
    have hy0 : ∀ i, (∀ v, f v ≠ i) → y i = 0 := fun i hi =>
      Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hi v hv
    have hs : univ.filter (fun i => y i ≠ 0) =
        (univ.filter fun v => z.1 v ≠ 0).image f := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        obtain ⟨v, rfl⟩ : ∃ v, f v = i := not_forall_not.1 fun h => hi (hy0 i h)
        exact ⟨v, hyf v ▸ hi, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rwa [hyf]
    have hsub : (univ.filter fun v => z.1 v ≠ 0) ⊆ r := fun v hv =>
      by_contra fun h => (mem_filter.1 hv).2 (hzr.2 v h)
    have hne : (univ.filter fun v => z.1 v ≠ 0).Nonempty := by
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (hzr.1.2.trans_ne one_ne_zero)
      exact ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
    have hs' : (univ.filter fun v => z.1 v ≠ 0) ∈ S.faces := S.down_closed r hr _ hsub hne
    refine ⟨⟨y, Set.mem_iUnion₂.2 ⟨_, hmem _ hs', ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩⟩,
      hyf, _, hs', hs⟩
    · by_cases h : ∃ v, f v = i
      · obtain ⟨v, rfl⟩ := h
        exact (hyf v).symm ▸ hzr.1.1 v
      · exact (hy0 i fun v hv => h ⟨v, hv⟩).ge
    · rw [← sum_filter_ne_zero, hs, sum_image hf.injOn]
      simp only [hyf, sum_filter_ne_zero]
      exact hzr.1.2
    · by_contra h
      exact hi (hs ▸ mem_filter.2 ⟨mem_univ i, h⟩)

/-- The boundary of a triangulated bordism is given by the simplices of the ends. -/
theorem BordismTriangulation.isBoundarySet_endFaces (τ : BordismTriangulation W τ₁ τ₂) :
    IsBoundarySet (m := m) τ.toTriangulation τ.endFaces := by
  classical
  intro y
  obtain ⟨hin, hin'⟩ :=
    exists_point_of_injective τ.strictMono_inVertex.injective τ.inVertex_mem
      (L := τ.toTriangulation.complex)
  obtain ⟨hout, hout'⟩ :=
    exists_point_of_injective τ.strictMono_outVertex.injective τ.outVertex_mem
      (L := τ.toTriangulation.complex)
  show τ.toTriangulation.toHomeomorph y ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ _
  rw [W.boundary_eq]
  constructor
  · rintro (⟨⟨t, x⟩, ht, hx⟩ | ⟨⟨t, x⟩, ht, hx⟩)
    · obtain ⟨z, rfl⟩ := τ₁.toTriangulation.toHomeomorph.surjective x
      obtain ⟨y', hy', r, hr, hs⟩ := hin' z
      obtain rfl : y' = y :=
        τ.toTriangulation.toHomeomorph.injective ((τ.inVertex_apply z y' t ht hy').trans hx)
      exact hs ▸ Or.inl ⟨r, hr, rfl⟩
    · obtain ⟨z, rfl⟩ := τ₂.toTriangulation.toHomeomorph.surjective x
      obtain ⟨y', hy', r, hr, hs⟩ := hout' z
      obtain rfl : y' = y :=
        τ.toTriangulation.toHomeomorph.injective ((τ.outVertex_apply z y' t ht hy').trans hx)
      exact hs ▸ Or.inr ⟨r, hr, rfl⟩
  · let t : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
    rintro (⟨r, hr, hs⟩ | ⟨r, hr, hs⟩)
    · obtain ⟨z, hz⟩ := hin y r hr hs.symm
      exact Or.inl ⟨(t, τ₁.toTriangulation.toHomeomorph z), rfl,
        (τ.inVertex_apply z y t rfl hz).symm⟩
    · obtain ⟨z, hz⟩ := hout y r hr hs.symm
      exact Or.inr ⟨(t, τ₂.toTriangulation.toHomeomorph z), rfl,
        (τ.outVertex_apply z y t rfl hz).symm⟩

/-- A triangulated bordism, placed on a type of vertices, is a filling of the faces of its
ends. -/
theorem BordismTriangulation.isFilling (τ : BordismTriangulation W τ₁ τ₂)
    (φ : Fin τ.toTriangulation.numVertices ↪ V) :
    IsFilling (m + 1) (rename φ (insert ∅ τ.endFaces))
      (rename φ (baseFaces τ.toTriangulation.complex)) := by
  have h := τ.isBoundarySet_endFaces.isFilling τ.isOfClass φ
  have e : {s | s ∈ baseFaces τ.toTriangulation.complex ∧ (s = ∅ ∨ s ∈ τ.endFaces)} =
      insert ∅ τ.endFaces := by
    ext s
    refine ⟨fun hs => hs.2, ?_⟩
    rintro (rfl | hs)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    refine ⟨Or.inr ?_, Or.inr hs⟩
    rcases hs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [τ.inVertex_mem r hr, τ.outVertex_mem r hr]
  rwa [e] at h

omit [Infinite V] in
/-- The signs of a triangulated bordism, pushed along an injection of the vertices, orient it
relative to the faces of its ends. -/
theorem BordismTriangulation.isOrientation (τ : BordismTriangulation W τ₁ τ₂)
    (φ : Fin τ.toTriangulation.numVertices ↪ V) :
    IsOrientation (m + 1) (rename φ (insert ∅ τ.endFaces))
      (rename φ (baseFaces τ.toTriangulation.complex))
      (Canon.Stellar.push φ (signedTuples τ.toTriangulation τ.sign)) := by
  classical
  refine isOrientation_push_signedTuples fun t ht => ?_
  let b : stdSimplex ℝ (Fin (m + 1)) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => by
    show b.1 i ≠ 0
    simp [b, stdSimplex.barycenter_apply, Nat.cast_add_one_ne_zero]
  refine sum_face_sign_eq_zero τ.isFundamentalCycle t (b := b)
    (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ht ?_)
  let y : τ.toTriangulation.complex.stdRealization :=
    ⟨stdSimplex.map t.vertex b, τ.toTriangulation.complex.map_mem_realization t.vertex t.2.1
      (orderEmbOfFin_mem _ _) b⟩
  have hy : univ.filter (fun i => y.1 i ≠ 0) = t.1 := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hi => by_contra fun hn => hi ((AbstractSimplicialComplex.map_mem_closedFace
      t.vertex (orderEmbOfFin_mem _ _) b).2 i hn), fun hi => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, t.vertex k = i := by
      have := (range_orderEmbOfFin t.1 t.2.2).symm ▸ (mem_coe.2 hi)
      exact this
    show (stdSimplex.map t.vertex b : Fin _ → ℝ) (t.vertex k) ≠ 0
    rw [t.map_vertex_apply]
    exact hb k
  exact ⟨t.1, Or.inr (hy ▸ (τ.isBoundarySet_endFaces y).1 h), rfl⟩

end Bordism

omit [Infinite V] in
/-- The signs of a fundamental cycle of a triangulated manifold without boundary, pushed along an
injection of the vertices, orient it. -/
theorem isOrientation_of_boundaryless {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M}
    {d : ℕ} {ε : T.Simplex (d + 1) → ℤˣ} {o : Manifold.Orientation I M}
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (φ : Fin T.numVertices ↪ V) :
    IsOrientation (d + 1) {∅} (rename φ (baseFaces T.complex))
      (Canon.Stellar.push φ (signedTuples T ε)) :=
  isOrientation_push_signedTuples fun t _ => sum_face_sign_eq_zero hε t
    (b := stdSimplex.barycenter) BoundarylessManifold.isInteriorPoint

/-- A triangulation of class `C¹` of a manifold without boundary, placed on a type of vertices, is
a filling of the empty complex. -/
theorem isFilling_of_boundaryless {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) (φ : Fin T.numVertices ↪ V) :
    IsFilling (Module.finrank ℝ E) {∅} (rename φ (baseFaces T.complex)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℝ hx
  have h := isFilling_of_fans (L := T.complex) (Bd := ∅) φ
    (fun _ _ _ h => absurd h (Set.notMem_empty _)) (l := l) (fun e => hl (by simp [e]))
    (fun v _ => by
      obtain ⟨a, hinj, hsurj⟩ :=
        hT.exists_vertexFan (fun _ => BoundarylessManifold.isInteriorPoint) v
      exact ⟨a, Set.mapsTo_univ _ _, hinj, hsurj⟩)
    fun v hv => absurd hv (Set.notMem_empty _)
  have e : rename φ {s | s ∈ baseFaces T.complex ∧ (s = ∅ ∨ s ∈ (∅ : Set (Finset _)))} = {∅} := by
    ext t
    constructor
    · rintro ⟨s, ⟨-, rfl | h⟩, rfl⟩
      exacts [image_empty φ, absurd h (Set.notMem_empty _)]
    · rintro rfl
      exact ⟨∅, ⟨Or.inl rfl, Or.inl rfl⟩, image_empty φ⟩
  rwa [e] at h

end DefectTQFT
