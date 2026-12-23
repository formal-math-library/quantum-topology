/-
Invariance of the link homology of the universal rank two Frobenius system: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.RankTwoComplex
import Canon.Khovanov.RankTwoGrading
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Homology.Homotopy

/-!
# Invariance of the link homology of the universal rank two system

The complex of graded `ℤ[h, t]`-modules of an oriented diagram depends neither on the order of the
crossings and the signs, up to isomorphism, nor on the diagram of the link, up to homotopy
equivalence.  A diagram of a link is taken as in `Diagram.PD.IsDiagramOf`.
-/

open CategoryTheory

open scoped Manifold

namespace KhovanovB

/-- **Invariance of the link homology of Khovanov's universal system `F₅`.**  Over `ℤ[h, t]` with
`deg h = 2` and `deg t = 4`, which lie in those degrees:

1. for every order `π` of the crossings of a diagram the signs `-1` to the number of earlier
   crossings with the 1-smoothing are a sign assignment, and the complexes of graded modules of
   two sign assignments are isomorphic;
2. for diagrams `(D, o)`, `(D', o')` of isotopic oriented links, with any signs, these complexes
   are homotopy equivalent by maps and homotopies that keep the quantum degree; hence in every
   place the homology, which is the direct sum of its parts of one quantum degree, is carried by
   an isomorphism of modules onto that of the other diagram, part onto part.

Catalogue: qt-thm-w-invariance-of-the-link-homology-of-khovanov-s-un

First proved or stated (we believe): Bar-Natan (2005), Khovanov's homology for tangles and cobordisms; Khovanov (2006), Link homology and Frobenius extensions.
See more: khovanov-link-homology-frobenius p.5

Convention: `ℤ[h, t]` has `h` as the variable `0` and `t` as `1`; an order is a permutation of the numbers of the crossings; isotopic means joined by a smooth isotopy, for smooth links the same as ambient isotopy; the text's reading of "isomorphic" as homotopy equivalent is kept. -/
theorem nonempty_homotopyEquiv_rankTwoGradedComplex :
    ∃ (hh : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 2)
      (ht : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 4),
      (∀ (D : Diagram.PD) (o : D.Orientation),
        (∀ π : Equiv.Perm (Fin D.numCrossings),
          IsSignAssignment D fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
            (-1 : ℤ) ^ (Finset.univ.filter fun k => π k < π c ∧ s k = true).card) ∧
        ∀ (σ σ' : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
          (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ'),
          Nonempty (rankTwoGradedComplex _ _ universalGrading hh ht D o σ hσ ≅
            rankTwoGradedComplex _ _ universalGrading hh ht D o σ' hσ')) ∧
      ∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.IsotopicB L' →
        ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
          D.IsDiagramOf o L → D'.IsDiagramOf o' L' →
          ∀ (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ)
            (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D' σ'),
            Nonempty (HomotopyEquiv (rankTwoGradedComplex _ _ universalGrading hh ht D o σ hσ)
              (rankTwoGradedComplex _ _ universalGrading hh ht D' o' σ' hσ')) ∧
            ∀ i : ℤ,
              DirectSum.IsInternal (fun j : ℤ =>
                rankTwoHomologyPart _ _ universalGrading hh ht D o σ hσ i j) ∧
              ∃ e : (rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
                    D o σ hσ).homology i ≃ₗ[MvPolynomial (Fin 2) ℤ]
                  (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D' o' σ' hσ').homology i,
                ∀ j : ℤ, (rankTwoHomologyPart _ _ universalGrading hh ht D o σ hσ i j).map
                    e.toLinearMap.toAddMonoidHom =
                  rankTwoHomologyPart _ _ universalGrading hh ht D' o' σ' hσ' i j :=
  sorry

end KhovanovB
