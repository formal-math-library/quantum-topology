/-
Computing the word of a triangulation of a knot exterior from a diagram of the knot.
-/
import Canon.Bridge.Proofs.Complexity.ListedFaceCode
import Canon.Bridge.Proofs.NormalSurface.DiagramTriangulation

/-!
# A polynomial-time triangulation of the exterior from a diagram

One algorithm carries the word of a link diagram to a word that, when the diagram is a knot
diagram with `n` crossings of a knot `K`, is the word of a triangulation of each exterior of `K`
with linearly many tetrahedra in `n`. The geometry is in
`Canon.Bridge.Proofs.NormalSurface.DiagramTriangulation` and the program in
`Canon.Bridge.Proofs.Complexity.ListedFaceCode`.

## Main results

* `Diagram.PD.exists_inFP_triangulation_code`.
-/

open Metric

namespace Diagram.PD

/-- There are a constant and a polynomial-time function from the words of diagrams whose value at
a knot diagram of a knot is the word of a triangulation of every exterior of the knot with at most
the constant times one more than the number of crossings tetrahedra, given that the code on bit
strings of a diagram is computed from its word in polynomial time. -/
theorem exists_inFP_triangulation_code
    (htr : ∃ g, Complexity.PolyFunOn (Set.range PD.code) g ∧
      ∀ P : PD, g P.code = P.toUnoriented.code) :
    ∃ (C : ℕ) (f : PD → List Computability.Γ'),
      (∃ q : Polynomial ℕ, ∀ (P : PD) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        P.IsDiagramOfKnot K → P.code.length ≤ q.eval P.numCrossings) ∧
      Complexity.InFP PD.code id f ∧
      ∀ (K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (P : PD),
        Knot.IsExterior K E → P.IsDiagramOfKnot K →
        ∃ T : TriangulationB ↥E, T.code = f P ∧
          Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} ≤
            C * (P.numCrossings + 1) := by
  refine ⟨6000 * 1025, _, exists_polynomial_length_code_le_of_isDiagramOfKnot,
    Complexity.inFP_listedFaceCode htr, fun K E P hE hP => ?_⟩
  obtain ⟨T, hn, hl, hcard⟩ := hP.exists_triangulationB_faceList hE
  refine ⟨T, ?_, hcard⟩
  rw [TriangulationB.code, T.codeList_eq_listedCodeList hn hl fun l hl =>
    Canon.Complexity.length_le_four_of_mem_faceList hl]

end Diagram.PD
