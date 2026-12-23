/-
Glued tetrahedra as ideal triangulations by truncated Euclidean tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EuclideanPieces
import Canon.TuraevViro.IdealTriangulation.Coordinates
import Canon.TuraevViro.IdealTriangulation.Euclidean

/-!
# Glued tetrahedra and ideal triangulations

Glued tetrahedra are an ideal triangulation by truncated Euclidean tetrahedra, with the same
barycentric coordinates, exactly when all their vertices are truncated and they triangulate a
3-manifold with boundary.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_idealTriangulation`: from glued tetrahedra to ideal
  triangulations.
* `ComparisonTheorems.IdealTriangulation.forall_ideal_of_idealTriangulation`: the converse.
-/

open Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **From glued tetrahedra to ideal triangulations.**  If all vertices of `T` are truncated and the
triangulated space is a manifold with boundary, `T` is an ideal triangulation by truncated Euclidean
tetrahedra. -/
theorem exists_idealTriangulation (hI : ∀ t a, T.ideal t a)
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (hB : Nonempty M → (TopManifold.boundary 3 M).Nonempty) :
    ∃ (S : IdealTriangulation M) (e : T.Tet ≃ S.Tet), ∀ (t : T.Tet) (x : Fin 4 → ℝ) (p : M),
      HasCoordinates T t x p ↔ ∃ y : S.piece (e t),
        (∀ a, (S.vertex (e t)).coord a y = x a) ∧ S.proj ⟨e t, y⟩ = p := by
  obtain ⟨v, cut, P, glue, proj, hv, hdisj, hP, hA, hq, hglue, hproj⟩ := exists_euclideanPieces hI
  refine ⟨{
    Tet := T.Tet
    vertex := fun _ => v
    piece := fun _ => P
    isTruncatedTetrahedron := fun _ => ⟨cut, hv, hdisj, hP⟩
    Pair := T.Face
    first := fun f => T.side (f, false)
    second := fun f => T.side (f, true)
    bijective_face := by
      have h : Sum.elim (fun f => T.side (f, false)) (fun f => T.side (f, true)) =
          T.side ∘ Sum.elim (fun f => (f, false)) (fun f => (f, true)) := by
        ext x : 1
        cases x <;> rfl
      rw [h]
      refine T.side.bijective.comp ⟨?_, ?_⟩
      · rintro (f | f) (g | g) <;> simp
      · rintro ⟨f, _ | _⟩
        · exact ⟨Sum.inl f, rfl⟩
        · exact ⟨Sum.inr f, rfl⟩
    glue := glue
    isAffine_glue := fun f => (hA f).imp fun A h => ⟨h.1, fun a _ => ⟨T.perm f a, h.2 a⟩⟩
    proj := proj
    isQuotientMap_proj := hq
    proj_eq_proj_iff := hglue
    isManifold := hM
    boundary_nonempty := hB }, Equiv.refl _, hproj⟩

/-- **From ideal triangulations to glued tetrahedra.**  If `T` is an ideal triangulation by
truncated Euclidean tetrahedra, all vertices of `T` are truncated. -/
theorem forall_ideal_of_idealTriangulation {S : IdealTriangulation M} {e : T.Tet ≃ S.Tet}
    (h : ∀ (t : T.Tet) (x : Fin 4 → ℝ) (p : M), HasCoordinates T t x p ↔ ∃ y : S.piece (e t),
      (∀ a, (S.vertex (e t)).coord a y = x a) ∧ S.proj ⟨e t, y⟩ = p) (t : T.Tet) (a : Fin 4) :
    T.ideal t a := by
  classical
  by_contra ha
  have hx : (Pi.single a 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t) :=
    ⟨single_mem_stdSimplex ℝ a, fun c hc => by
      have hca : c ≠ a := by
        rintro rfl
        exact ha hc
      rw [Pi.single_eq_of_ne hca]
      norm_num⟩
  obtain ⟨y, hy, -⟩ := (h t _ _).1 ⟨hx, rfl⟩
  obtain ⟨cut, hneg, -, hP⟩ := S.isTruncatedTetrahedron (e t)
  have hya : (y : EuclideanSpace ℝ (Fin 3)) = S.vertex (e t) a :=
    (S.vertex (e t)).ext_elem fun c => (hy c).trans (by
      rw [AffineBasis.coord_apply]
      exact Pi.single_apply a 1 c)
  exact absurd (hya ▸ (hP.subset y.2).2 a) (not_le.2 (hneg a))

end ComparisonTheorems.IdealTriangulation
