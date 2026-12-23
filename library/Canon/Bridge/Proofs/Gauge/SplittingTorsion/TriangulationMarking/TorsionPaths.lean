/-
The transports of a marking to the vertices and centres of a triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Cells
import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Lemmas.Gauge.SplittingTorsion.TwistReduction

/-!
# Transports of a marking of a triangulation

A marking gives classes of paths from a base point to the vertices, and through the centres of
the tetrahedra to their vertices.  Against any lifts of the vertices they give the loops that
reduce the twisted complex along the trees: they are transported along the tree edges and across
the tree triangles.

* `Gauge.SplittingTorsion.TriangulationMarking.vertexLoop`,
  `Gauge.SplittingTorsion.TriangulationMarking.centreLoop`: the loops.
* `Gauge.SplittingTorsion.TriangulationMarking.vertexLoop_eq`,
  `Gauge.SplittingTorsion.TriangulationMarking.centreClass_sideTet`: they follow the trees.
* `Gauge.SplittingTorsion.TriangulationMarking.faceLoop_centreLoop`: the loop through a
  tetrahedron.
-/

noncomputable section

open Set Function
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls
open FramedCover (between between_mul between_trans)

namespace Gauge.SplittingTorsion

open IsReidemeisterTorsion (Face faces mem_faces)

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {M : Type*} [TopologicalSpace M]
  (f : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M)

/-- The simplices of a singular manifold as the faces of its triangulation. -/
def faceEquiv (d : ℕ) : S.Simplex d ≃ Face (faces (S.toTriangulation f)) d :=
  Equiv.ofBijective (fun s => ⟨s.vertices, mem_faces.2 s.2.2, s.card_vertices⟩)
    ⟨fun _ _ h => Simplex.eq_of_vertices_eq (congrArg Subtype.val h), fun w => by
      obtain ⟨s, hs⟩ := exists_simplex (K := S.toOrderedSimplicialComplex) (n := d)
        (mem_faces.1 w.2.1) w.2.2
      exact ⟨s, Subtype.ext hs⟩⟩

theorem coe_faceEquiv {d : ℕ} (s : S.Simplex d) : (faceEquiv f d s).1 = s.vertices := rfl

/-- The vertices of the triangulation are the vertices of the realisation in the manifold. -/
theorem vertex_toTriangulation (v : Fin n) :
    (S.toTriangulation f).vertex v = f (vertexPoint S v) :=
  congrArg f (Subtype.ext (AbstractSimplicialComplex.coe_vertex _ v))

/-- An edge path stays in every cell containing its ends. -/
theorem range_edgePath_subset {a b : Fin n} (h : {a, b} ∈ (S.toTriangulation f).complex.faces)
    {t : Finset (Fin n)} (ha : a ∈ t) (hb : b ∈ t) :
    range ((S.toTriangulation f).edgePath h) ⊆ cellImage f t := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, (S.toTriangulation f).linePath_vertex_mem_closedFace _ ha hb s, rfl⟩

theorem vertex_mem_cellImage {c : Fin n} {t : Finset (Fin n)} (hc : c ∈ t) :
    (S.toTriangulation f).vertex c ∈ cellImage f t := by
  rw [vertex_toTriangulation, mem_cellImage_iff, weightMap_apply, coe_vertexPoint]
  exact centroid_mem_closedSimplex (Finset.singleton_nonempty c)
    (Finset.singleton_subset_iff.2 hc)

theorem centrePoint_mem_cellImage (τ : S.Simplex 3) :
    f (centrePoint S τ) ∈ cellImage f τ.vertices := by
  rw [mem_cellImage_iff, weightMap_apply, coe_centrePoint]
  exact centroid_mem_closedSimplex (Finset.card_pos.1 (by rw [τ.card_vertices]; omega)) subset_rfl

/-- Paths in one closed simplex with the same ends have one class. -/
theorem mk_eq_of_range_cellImage {t : Finset (Fin n)} (ht : t ∈ S.faces) {a b : M}
    {p p' : Path a b} (hp : range p ⊆ cellImage f t) (hp' : range p' ⊆ cellImage f t) :
    cls p = cls p' :=
  FramedCover.mk_eq_of_range_subset (isSimplyConnected_cellImage f ht) hp hp'

/-- A path from the centre of a tetrahedron to one of its vertices inside it. -/
def centreSegment (τ : S.Simplex 3) (c : Fin n) (hc : c ∈ τ.vertices) :
    Path (f (centrePoint S τ)) ((S.toTriangulation f).vertex c) :=
  ((isSimplyConnected_cellImage f τ.2.2).isPathConnected.joinedIn _
    (centrePoint_mem_cellImage f τ) _ (vertex_mem_cellImage f hc)).somePath

theorem range_centreSegment_subset (τ : S.Simplex 3) (c : Fin n) (hc : c ∈ τ.vertices) :
    range (centreSegment f τ c hc) ⊆ cellImage f τ.vertices :=
  range_subset_iff.2 (JoinedIn.somePath_mem _)

/-- The edge loops as loops between classes. -/
theorem edgeLoop_eq_between {x₀ : M} (γ : ∀ x, Quotient x₀ x) {a b : Fin n}
    (h : {a, b} ∈ (S.toTriangulation f).complex.faces) :
    (S.toTriangulation f).edgeLoop γ a b =
      between ((γ ((S.toTriangulation f).vertex a)).trans
        (cls ((S.toTriangulation f).edgePath h))) (γ ((S.toTriangulation f).vertex b)) :=
  (S.toTriangulation f).edgeLoop_of_mem γ h

/-- A loop between classes moved along a path to the base point. -/
theorem equivOfPath_symm_between {X : Type*} [TopologicalSpace X] {x₀ x₁ a : X} (q : Path x₀ x₁)
    (A B : Quotient x₁ a) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm (between A B) =
      between ((cls q).trans A) ((cls q).trans B) := by
  rw [MulEquiv.symm_apply_eq]
  induction A using Path.Homotopic.Quotient.ind with | mk A => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
  change ((cls A).trans (cls B).symm) =
    (cls q).symm.trans ((((cls q).trans (cls A)).trans ((cls q).trans (cls B)).symm).trans (cls q))
  simp only [FramedCover.symm_trans_eq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.symm_trans_trans]

/-- A composite of classes with their ends renamed. -/
theorem cast_trans_eq {X : Type*} [TopologicalSpace X] {x₀ a a' b b' : X} {A : Quotient x₀ a}
    {B : Quotient x₀ b} (ha : a' = a) (hb : b' = b) (p : Path a' b')
    (h : A.trans (cls (p.cast ha.symm hb.symm)) = B) :
    (A.cast rfl ha).trans (cls p) = B.cast rfl hb := by
  subst ha hb
  simpa using h

namespace TriangulationMarking

variable {f} (m : TriangulationMarking f) {x₀ : M} (q : Path x₀ (m.base : M))

/-- The class of the marking to a vertex, from the base point. -/
def vertexClass (c : Fin n) : Quotient x₀ ((S.toTriangulation f).vertex c) :=
  (cls q).trans ((m.toVertex c).cast rfl (vertex_toTriangulation f c))

/-- The class of the marking through the centre of a tetrahedron to its vertex, from the base
point; for a point that is no vertex of the tetrahedron, that to the vertex itself. -/
def centreClass (τ : S.Simplex 3) (c : Fin n) : Quotient x₀ ((S.toTriangulation f).vertex c) :=
  if hc : c ∈ τ.vertices then (cls q).trans ((m.toCentre τ).trans (cls (centreSegment f τ c hc)))
  else m.vertexClass q c

theorem centreClass_eq {τ : S.Simplex 3} {c : Fin n}
    (p : Path (f (centrePoint S τ)) ((S.toTriangulation f).vertex c)) (hc : c ∈ τ.vertices)
    (hp : range p ⊆ cellImage f τ.vertices) :
    m.centreClass q τ c = (cls q).trans ((m.toCentre τ).trans (cls p)) := by
  rw [centreClass, dif_pos hc,
    mk_eq_of_range_cellImage f τ.2.2 (range_centreSegment_subset f τ c hc) hp]

/-- Inside a tetrahedron the classes through its centre follow the edges. -/
theorem centreClass_trans {τ : S.Simplex 3} {c c' : Fin n} (hc : c ∈ τ.vertices)
    (hc' : c' ∈ τ.vertices) (h : {c, c'} ∈ (S.toTriangulation f).complex.faces) :
    (m.centreClass q τ c).trans (cls ((S.toTriangulation f).edgePath h)) =
      m.centreClass q τ c' := by
  rw [m.centreClass_eq q ((centreSegment f τ c hc).trans ((S.toTriangulation f).edgePath h)) hc'
      (by rw [Path.trans_range]; exact union_subset (range_centreSegment_subset f τ c hc)
            (range_edgePath_subset f h hc hc')),
    centreClass, dif_pos hc, Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- Across a triangle of the tree the classes through the two centres agree. -/
theorem centreClass_sideTet {s : S.Simplex 2} (hs : s ∉ range m.triangle) {c : Fin n}
    (hc : c ∈ s.vertices) :
    m.centreClass q (sideTet s false) c = m.centreClass q (sideTet s true) c := by
  have hF := vertices_subset_sideTet s false hc
  have hT := vertices_subset_sideTet s true hc
  set pF := centreSegment f (sideTet s false) c hF
  set pT := centreSegment f (sideTet s true) c hT
  have h := m.toCentre_trans s hs (pF.trans pT.symm) (by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset_union (range_centreSegment_subset f _ c hF)
      (range_centreSegment_subset f _ c hT))
  rw [centreClass, dif_pos hF, centreClass, dif_pos hT, ← h, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Along an edge of the tree the classes to the vertices follow the edge. -/
theorem vertexClass_trans {e : S.Simplex 1} (he : e ∉ range m.edge) {a b : Fin n}
    (hab : e.vertices = {a, b}) (hne : a ≠ b)
    (h : {a, b} ∈ (S.toTriangulation f).complex.faces) :
    (m.vertexClass q a).trans (cls ((S.toTriangulation f).edgePath h)) = m.vertexClass q b := by
  have key : ∀ (p : Path (f (vertexPoint S (e.1 0))) (f (vertexPoint S (e.1 1)))),
      range p ⊆ cellImage f e.vertices → (m.toVertex (e.1 0)).trans (cls p) = m.toVertex (e.1 1) :=
    m.toVertex_trans e he
  have hmem : ∀ v, v = a ∨ v = b → v ∈ e.vertices := fun v hv => by simp [hab, hv]
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ : e.1 0 = a ∧ e.1 1 = b ∨ e.1 0 = b ∧ e.1 1 = a := by
    have h0 : e.1 0 ∈ ({a, b} : Finset (Fin n)) := by rw [← hab, vertices_edge]; simp
    have h1 : e.1 1 ∈ ({a, b} : Finset (Fin n)) := by rw [← hab, vertices_edge]; simp
    have h01 : e.1 0 ≠ e.1 1 := fun hh => absurd (e.injective hh) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
  · subst ha hb
    simp only [vertexClass, Path.Homotopic.Quotient.trans_assoc]
    rw [cast_trans_eq (vertex_toTriangulation f _) (vertex_toTriangulation f _) _
      (key _ (by rw [Path.cast_coe]
                 exact range_edgePath_subset f h (hmem _ (.inl rfl)) (hmem _ (.inr rfl))))]
  · subst ha hb
    simp only [vertexClass, Path.Homotopic.Quotient.trans_assoc]
    rw [← cast_trans_eq (vertex_toTriangulation f (e.1 0)) (vertex_toTriangulation f (e.1 1))
      ((S.toTriangulation f).edgePath h).symm (key _ (by
        rw [Path.cast_coe, Path.symm_range]
        exact range_edgePath_subset f h (hmem _ (.inl rfl)) (hmem _ (.inr rfl)))),
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

variable (γ : ∀ x, Quotient x₀ x)

/-- The loop from the class of the marking to the lift of a vertex. -/
def vertexLoop (c : Fin n) : FundamentalGroup M x₀ :=
  between (m.vertexClass q c) (γ ((S.toTriangulation f).vertex c))

/-- The loop from the lift of the least vertex of a tetrahedron to the class through its centre. -/
def centreLoop (w : Face (faces (S.toTriangulation f)) 3) : FundamentalGroup M x₀ :=
  between (γ ((S.toTriangulation f).vertex (w.1.min' (nonempty_face w))))
    (m.centreClass q ((faceEquiv f 3).symm w) (w.1.min' (nonempty_face w)))

/-- An edge loop after the loop of its first vertex. -/
theorem edgeLoop_mul_vertexLoop {a b : Fin n}
    (h : {a, b} ∈ (S.toTriangulation f).complex.faces) :
    (S.toTriangulation f).edgeLoop γ a b * m.vertexLoop q γ a =
      between ((m.vertexClass q a).trans (cls ((S.toTriangulation f).edgePath h)))
        (γ ((S.toTriangulation f).vertex b)) := by
  rw [edgeLoop_eq_between f γ h, vertexLoop,
    ← between_trans (m.vertexClass q a) (γ _) (cls ((S.toTriangulation f).edgePath h)), between_mul]

/-- Along an edge of the tree the loops of the vertices follow the edge loops. -/
theorem vertexLoop_eq {e : S.Simplex 1} (he : e ∉ range m.edge) {a b : Fin n}
    (hab : e.vertices = {b, a}) (hne : b ≠ a) :
    m.vertexLoop q γ a = (S.toTriangulation f).edgeLoop γ b a * m.vertexLoop q γ b := by
  have h : {b, a} ∈ (S.toTriangulation f).complex.faces := hab ▸ e.2.2
  rw [m.edgeLoop_mul_vertexLoop q γ h, m.vertexClass_trans q he hab hne h, vertexLoop]

/-- The loop from the lift of a vertex through a tetrahedron. -/
theorem faceLoop_centreLoop (τ : S.Simplex 3) {c : Fin n} (hc : c ∈ τ.vertices) :
    faceLoop (S.toTriangulation f) γ (m.centreLoop q γ) (faceEquiv f 3 τ) c =
      between (γ ((S.toTriangulation f).vertex c)) (m.centreClass q τ c) := by
  set w := faceEquiv f 3 τ
  have hmin : w.1.min' (nonempty_face w) ∈ τ.vertices :=
    Finset.min'_mem w.1 (nonempty_face w)
  have h : {c, w.1.min' (nonempty_face w)} ∈ (S.toTriangulation f).complex.faces :=
    (S.toTriangulation f).pair_mem_faces τ.2.2 hc hmin
  rw [faceLoop, centreLoop, edgeLoop_eq_between f γ h, between_mul]
  simp only [w, Equiv.symm_apply_apply]
  rw [← m.centreClass_trans q hc hmin h, between_trans]

end TriangulationMarking

end Gauge.SplittingTorsion
