/-
The action of sl₂(∧) on sutured annular Khovanov homology: statements.
-/
import Canon.Diagram.AnnularPresents
import Canon.Khovanov.AnnularAction
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The `sl₂(∧)` action on sutured annular Khovanov homology

Sutured annular Khovanov homology over `ℂ` carries an action of the exterior current algebra of
`sl₂`, an invariant of the annular link, whose weights are the annular gradings.
-/

open scoped Manifold

namespace KhovanovB

open FurtherTheory.AnnularCurrent

/-- **The exterior current algebra acts on sutured annular Khovanov homology.**  Every oriented
annular link has a diagram on the annulus.  For every diagram the Khovanov differential does not
raise `k`, the differential of the associated graded complex squares to zero and its homology
`SKh(L; ℂ)` is triply graded by `(i, j, k)`; the even part `sl₂ ⊗ 1` acts on the
chains through the tensor product of `V` and its dual and commutes with the sutured differential;
the operators `∂₊^Lee`, `∂₋` and `[e, ∂₋]` of `e ⊗ ω`, `f ⊗ ω` and `h ⊗ ω`, a basis of the odd
part, anticommute with it; and the map that they induce is a representation of
`sl₂(∧) = sl₂ ⊗ ℂ[ω]/(ω²)` on `SKh(L; ℂ)`.  For diagrams of annularly isotopic links there is an
isomorphism of their homologies that keeps the gradings `(i, j, k)` and commutes with the two
actions.

Catalogue: qt-thm-w-exterior-current-algebra-action-on-sutured-annul

First proved or stated (we believe): Grigsby, Licata, Wehrli (2018), Annular Khovanov homology and knotted Schur–Weyl representations.
See more: glw-annular-khovanov-homology p.4

Convention: the action is the chain level one of the source, the even part through V and its dual on essential circles; representations are on super vector spaces graded by the parity of i; sl₂(∧) is kept with its parity grading, as the catalogued text defines it. -/
theorem exists_isAnnularAction_and_equivariant {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℂ A p,
          differential ℂ A.toPD f ∈ annularFiltration ℂ A p) ∧
        annularDifferential ℂ A ∘ₗ annularDifferential ℂ A = 0 ∧
        DirectSum.IsInternal (fun t : ℤ × ℤ × ℤ => skhPiece ℂ A o t.1 t.2.1 t.2.2) ∧
        (∀ a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
          evenOperator ℂ A a.1 * annularDifferential ℂ A =
            annularDifferential ℂ A * evenOperator ℂ A a.1) ∧
        (∀ P : Module.End ℂ (EnhancedState A.toPD → ℂ),
          (P = raiseOperator A ∨ P = lowerOperator A ∨
            P = evenOperator ℂ A !![0, 1; 0, 0] * lowerOperator A -
              lowerOperator A * evenOperator ℂ A !![0, 1; 0, 0]) →
          P * annularDifferential ℂ A = -(annularDifferential ℂ A * P)) ∧
        slTwoWedge.IsModuleRepresentation (fun a : ZMod 2 =>
            ⨆ (i : ℤ) (_ : (i : ZMod 2) = a) (j : ℤ) (k : ℤ), skhPiece ℂ A o i j k)
          (annularAction A)) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∃ e : SKh ℂ A ≃ₗ[ℂ] SKh ℂ A',
              (∀ i j k : ℤ, (skhPiece ℂ A o i j k).map e.toLinearMap = skhPiece ℂ A' o' i j k) ∧
                ∀ x v, e (annularAction A x v) = annularAction A' x (e v) :=
  sorry

/-- **The `sl₂` weight is the annular grading.**  Let `(A, o)` be a diagram of an annular link;
there is one for every annular link.  The Khovanov differential does not raise `k`, and the
differential of the associated graded complex squares to zero.  The map of Grigsby, Licata and
Wehrli from `sl₂(∧)` to the endomorphisms of `SKh(L; ℂ)` is a representation, and in it the element
`h ⊗ 1` of the even part, for `h` the diagonal matrix with entries `1`, `-1`, is diagonalizable with
integer eigenvalues, its eigenspace for every integer `k` being exactly the summand `SKh(L; k)`.
These summands decompose the homology, and their isomorphism classes depend only on the annular
isotopy class of the link.

Catalogue: qt-thm-w-the-sl-2-weight-on-sutured-annular-khovanov-homo

First proved or stated (we believe): Grigsby, Licata, Wehrli (2018), Annular Khovanov homology and knotted Schur–Weyl representations.
See more: glw-annular-khovanov-homology p.15

Convention: h is the element with matrix diag(1, -1), so that [h, e] = 2e; weight k, not -k, on SKh(L; k), as the catalogued text reads the source. -/
theorem eigenspace_annularAction_eq_skhWeightPiece {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℂ A p,
          differential ℂ A.toPD f ∈ annularFiltration ℂ A p) ∧
        annularDifferential ℂ A ∘ₗ annularDifferential ℂ A = 0 ∧
        slTwoWedge.IsModuleRepresentation (fun a : ZMod 2 =>
            ⨆ (i : ℤ) (_ : (i : ZMod 2) = a) (j : ℤ) (k : ℤ), skhPiece ℂ A o i j k)
          (annularAction A) ∧
        DirectSum.IsInternal (skhWeightPiece ℂ A) ∧
        ∀ h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ), h.1 = !![1, 0; 0, -1] →
          (∀ k : ℤ,
              Module.End.eigenspace (annularAction A (h, 0)) (k : ℂ) = skhWeightPiece ℂ A k) ∧
            (⨆ k : ℤ, Module.End.eigenspace (annularAction A (h, 0)) (k : ℂ)) = ⊤ ∧
            ∀ μ : ℂ, Module.End.HasEigenvalue (annularAction A (h, 0)) μ → ∃ k : ℤ, μ = k) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∀ k : ℤ, Nonempty (skhWeightPiece ℂ A k ≃ₗ[ℂ] skhWeightPiece ℂ A' k) :=
  sorry

end KhovanovB
