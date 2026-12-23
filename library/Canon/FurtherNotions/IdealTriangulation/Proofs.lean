/-
The library's ideal triangulations are those of the source: the proof.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Boundary
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Presentation
import Canon.FurtherNotions.IdealTriangulation.Proofs.ReversedEdge
import Canon.FurtherNotions.IdealTriangulation.Statements

/-!
# Ideal triangulations of 3-manifolds: proof

The proof of `ComparisonTheorems.isIdeal_iff_exists_idealTriangulation`.  A space glued from truncated
tetrahedra has charts with values in the closed half-space at all points but the midpoints of
reversed edges, where it is an open cone on the projective plane.
-/

open Topology TopManifold TuraevViro

namespace ComparisonTheorems

namespace IdealTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The midpoint of an edge belongs to the truncated tetrahedron. -/
theorem exists_mem_truncatedTetrahedron {b c : Fin 4} (hbc : b ≠ c) (I : Fin 4 → Prop) :
    ∃ x ∈ truncatedTetrahedron I, x b = 1 / 2 ∧ x c = 1 / 2 := by
  refine ⟨fun a => if a = b ∨ a = c then 1 / 2 else 0, ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩,
    if_pos (Or.inl rfl), if_pos (Or.inr rfl)⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Fintype.sum_eq_add b c hbc fun a ha => if_neg (not_or.2 ha), if_pos (Or.inl rfl),
      if_pos (Or.inr rfl), add_halves]
  · dsimp only
    split_ifs <;> norm_num

/-- With all vertices truncated, the reversed edges are what keeps the space from being a
manifold. -/
theorem isTopologicalManifold_iff_forall_not_isReversedEdge (hI : ∀ t a, T.ideal t a) :
    IsTopologicalManifold 3 M ↔ ∀ t b c, ¬ IsReversedEdge T t b c := by
  refine ⟨fun hM t b c h => ?_, fun h => isTopologicalManifold_of_forall_not_eqvGen T hI
    fun t b c hbc h' => h t b c ⟨hbc, h'⟩⟩
  obtain ⟨x, hx, hb, hc⟩ := exists_mem_truncatedTetrahedron h.1 (T.ideal t)
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart (T.homeo (Quot.mk _ ⟨t, x, hx⟩))
  exact notMem_source_of_isReversedEdge T hI h ⟨hx, rfl⟩ hb hc Φ hΦ

/-- **Ideal triangulations.** A triangulation of `M` by glued tetrahedra is ideal exactly when all
vertices are truncated and `M` is a topological 3-manifold with boundary. -/
theorem isIdeal_iff_isTopologicalManifold :
    T.IsIdeal ↔ (∀ t a, T.ideal t a) ∧ IsTopologicalManifold 3 M := by
  refine and_congr_right fun hI => ?_
  rw [isTopologicalManifold_iff_forall_not_isReversedEdge T hI]
  exact ⟨fun h t b c h' => h ⟨t, b, c, h'⟩, fun h ⟨t, b, c, h'⟩ => h t b c h'⟩

/-- The truncation triangles make up the boundary. -/
theorem boundary_eq_of_forall_not_isReversedEdge (hI : ∀ t a, T.ideal t a)
    (h : ∀ t b c, ¬ IsReversedEdge T t b c) :
    boundary 3 M = {p | ∃ t x a, HasCoordinates T t x p ∧ x a = 2 / 3} := by
  have hT (t : T.Tet) (b c : Fin 4) (hbc : b ≠ c) :
      ¬ Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b) := fun h' => h t b c ⟨hbc, h'⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q, rfl⟩ := T.homeo.surjective p
    obtain ⟨⟨t, x, hx⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨a, ha⟩ := (mem_boundary_iff_of_forall_not_eqvGen T hI hT ⟨x, hx⟩).1 hp
    exact ⟨t, x, a, ⟨hx, rfl⟩, ha⟩
  · rintro ⟨t, x, a, ⟨hx, rfl⟩, ha⟩
    exact (mem_boundary_iff_of_forall_not_eqvGen T hI hT ⟨x, hx⟩).2 ⟨a, ha⟩

end IdealTriangulation

open IdealTriangulation

/-- **Ideal triangulations of 3-manifolds** (after Detcherry, Kalfagianni and Yang, Section 2).

Route: the source defines the notion and proves nothing; the argument is that of Rubinstein,
Segerman and Tillmann, Traversing three-manifold triangulations and spines, p. 11, who trace the
chain of tetrahedra around an edge. Points inside a tetrahedron, a face or a truncation triangle
have a chart by `IdealTriangulation.exists_chart_of_forall_ne_zero`. The chain around an edge closes
up in one of two ways (`IdealTriangulation.eqvGen_swap_iff`): to a chart
(`IdealTriangulation.exists_chart_of_not_eqvGen`), or, if the edge is reversed, to a ball whose
opposite points are identified (`IdealTriangulation.exists_antipodal_map_of_eqvGen`), which is an
open cone on the projective plane (`IdealTriangulation.exists_isOpen_homeomorph_openCone`).
Departures: the paper joins lunes in a small sphere about the midpoint, here the tetrahedra around
the edge are laid out as equal sectors about a line, so that the edge gets its charts at once; that
the apex of the cone has no chart, which the paper does not prove, is
`IdealTriangulation.notMem_source_of_eq_iff`, because over a simply connected punctured
neighbourhood the double covering by the punctured ball would have a section; the comparison with
truncated Euclidean tetrahedra is `IdealTriangulation.exists_idealTriangulation` and
`IdealTriangulation.forall_ideal_of_idealTriangulation`. -/
theorem isIdeal_iff_exists_idealTriangulation_proved {M : Type*} [TopologicalSpace M]
    (T : GluedTetrahedra M) :
    ((∀ t a, T.ideal t a) →
      (CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M) ∧
      (IsTopologicalManifold 3 M ↔ ∀ t b c, ¬ IsReversedEdge T t b c) ∧
      (∀ t b c, IsReversedEdge T t b c →
        ∀ x p, HasCoordinates T t x p → x b = 1 / 2 → x c = 1 / 2 →
          (∃ (P : Type) (_ : TopologicalSpace P), Surface.IsProjectivePlane P ∧
            ∀ U ∈ 𝓝 p, ∃ V ⊆ U, IsOpenConeNeighbourhood p V P) ∧
          ∀ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∉ Φ.source) ∧
      ((∀ t b c, ¬ IsReversedEdge T t b c) →
        boundary 3 M = {p | ∃ t x a, HasCoordinates T t x p ∧ x a = 2 / 3}) ∧
      (Nonempty T.Tet → (boundary 3 M).Nonempty)) ∧
    (T.IsIdeal ↔ ∃ (S : IdealTriangulation M) (e : T.Tet ≃ S.Tet), ∀ t x p,
      HasCoordinates T t x p ↔
        ∃ y : S.piece (e t), (∀ a, (S.vertex (e t)).coord a y = x a) ∧ S.proj ⟨e t, y⟩ = p) := by
  refine ⟨fun hI => ⟨compactSpace_t2Space_secondCountableTopology T hI,
    isTopologicalManifold_iff_forall_not_isReversedEdge T hI, fun t b c h x p hp hb hc => ⟨?_,
      notMem_source_of_isReversedEdge T hI h hp hb hc⟩,
    boundary_eq_of_forall_not_isReversedEdge T hI, fun _ => nonempty_boundary T hI⟩, ?_⟩
  · obtain ⟨P, _, hP⟩ := exists_isProjectivePlane
    exact ⟨P, _, hP, fun U hU => exists_isOpenConeNeighbourhood T hI h hp hb hc hP hU⟩
  rw [isIdeal_iff_isTopologicalManifold]
  constructor
  · rintro ⟨hI, hM⟩
    refine exists_idealTriangulation hI hM fun hM => ?_
    obtain ⟨q, -⟩ := T.homeo.surjective hM.some
    obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep q
    have : Nonempty T.Tet := ⟨t⟩
    exact nonempty_boundary T hI
  · rintro ⟨S, e, h⟩
    exact ⟨forall_ideal_of_idealTriangulation h, S.isManifold⟩

end ComparisonTheorems
