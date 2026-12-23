/-
The triangulated spaces are the polyhedra of finite geometric simplicial complexes.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Complex

/-!
# Triangulations and polyhedra

`TriangulationB X` consists of an abstract complex on numbered vertices and a homeomorphism from
its standard realisation onto `X`.  Textbooks take a finite geometric simplicial complex, its
simplices lying in some Euclidean space, and a homeomorphism from its underlying space onto `X`.
The two notions have the same triangulated spaces.

* `Checks.Triangulation.nonempty_triangulation_iff`: the agreement.
-/

namespace Checks.Triangulation

/-- **Triangulated spaces are polyhedra.** A space has a triangulation exactly when it is
homeomorphic to the underlying space of a finite geometric simplicial complex in some Euclidean
space. -/
theorem nonempty_triangulation_iff {X : Type*} [TopologicalSpace X] :
    Nonempty (TriangulationB X) ↔
      ∃ (n : ℕ) (C : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
        C.faces.Finite ∧ Nonempty (C.space ≃ₜ X) := by
  constructor
  · rintro ⟨T⟩
    obtain ⟨e⟩ := TriangulationB.nonempty_homeomorph_space_euclideanComplex T.complex
    exact ⟨_, TriangulationB.euclideanComplex T.complex,
      TriangulationB.finite_faces_euclideanComplex _, ⟨e.trans T.toHomeomorph⟩⟩
  · rintro ⟨_, C, hC, ⟨e⟩⟩
    obtain ⟨T, -⟩ := FurtherTheory.SmoothTriangulation.exists_triangulation_of_space C hC e
    exact ⟨T⟩

end Checks.Triangulation
