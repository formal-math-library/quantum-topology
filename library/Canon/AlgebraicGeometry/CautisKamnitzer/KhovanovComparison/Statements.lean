/-
The Cautis–Kamnitzer invariant of a link and Khovanov homology: the statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.Khovanov.Homology

/-!
# The Cautis–Kamnitzer invariant recovers Khovanov homology

One invertible linear change of the two gradings, the same for all links, carries the cohomology
of the kernel of a link to its Khovanov homology over the complex numbers.
-/

open FurtherTheory

open scoped Manifold

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer).** The torus acts by `t ^ (-2 i)` on the `i`-th vectors of both
blocks.  Every link `L` in `ℝ³` has a tangle diagram without ends and an oriented diagram, and there
is an invertible linear regrading `φ` of `ℤ × ℤ`, the same for all links, namely
`φ (i, j) = (i + j, j)`, such that for every tangle diagram `D` without ends and every oriented
diagram `(P, o)` of an oriented link the part of weight `j` of the cohomology in degree `i` of the
kernel of `D`, an object of the bounded derived category of equivariant coherent sheaves on a point,
is the complex Khovanov homology of `(P, o)` in bidegree `φ (i, j)`.  Diagrams of links that are
isotopic after a renumbering of the components have isomorphic cohomology.

Catalogue: qt-thm-w-cautiskamnitzer-link-invariant-recovers-khovanov
Convention: the varieties of a diagram lie in one space with two blocks of `N` vectors; any `N` bounding the width of the diagram may be used.
First proved or stated (we believe): Cautis–Kamnitzer (2007), Knot homology via derived categories of coherent sheaves I. -/
theorem exists_regrading_bigradedCohomology_equiv_khovanov :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ, (∀ i j : ℤ, φ (i, j) = (i + j, j)) ∧ ∀ (n : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ) (hN : D.width ≤ N) (i j : ℤ),
            Nonempty (TangleKernel.cohomology 1 ![-2, -2]
              (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ) (hN : D.width ≤ N) (hN' : D'.width ≤ N') (i j : ℤ),
          Nonempty (TangleKernel.cohomology 1 ![-2, -2]
            (TangleKernel.tangleKernel 1 ![-2, -2] D hN) i j ≃ₗ[ℂ]
              TangleKernel.cohomology 1 ![-2, -2]
                (TangleKernel.tangleKernel 1 ![-2, -2] D' hN') i j) :=
  sorry

end CautisKamnitzer
