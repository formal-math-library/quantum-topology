/-
Infinite families of prime links with the Jones polynomial of a trivial link: statement.
-/
import Canon.Diagram.Presents
import Canon.Knot.PrimeLink
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Canon.LinkPoly.Jones

/-!
# Prime links with the Jones polynomial of a trivial link

The Jones polynomial does not detect the trivial links with two or more components: for every
`k ≥ 2` there are infinitely many pairwise inequivalent links with `k` components that are prime,
are not split, and have the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)` of the
trivial link with `k` components.

The Jones polynomial of a link is computed from a diagram.  That a link has a given Jones
polynomial is therefore stated as: the link has an oriented diagram `(P, o)`, and every oriented
diagram of the link has this Jones polynomial.  The variable of `LinkPoly.jones` stands for
`t ^ (1 / 2)`.
-/

open scoped Manifold

namespace JonesUnknot

/-- Prime links with the Jones polynomial of a trivial link.  Let `k ≥ 2`.  There is an infinite
set `C` of oriented links with `k` components in `ℝ³` such that no two different links of `C` are
equivalent, and every link `L` of `C` is not split, is prime, and has the Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`: the link `L` has an oriented diagram, and this is the
Jones polynomial of every oriented diagram `(P, o)` of `L`.  It is also the Jones polynomial of
the trivial link with `k` components, in the same sense.

Catalogue: qt-thm-links-with-trivial-jones-polynomial

First proved or stated (we believe): Eliahou, Kauffman, Thistlethwaite (2003), Infinite families of links with trivial Jones polynomial.
Convention: the links are prime, as in the published theorem. -/
theorem exists_infinite_not_isSplit_jones_eq (k : ℕ) (hk : 2 ≤ k) :
    (∃ C : Set (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      C.Infinite ∧ C.Pairwise (fun L L' => ¬ L.Equivalent L') ∧
        ∀ L ∈ C, ¬ L.IsSplitLink ∧ L.toSphere.IsPrime ∧
          (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L) ∧
            ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L →
              LinkPoly.jones P o =
                (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ (k - 1)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k)) ∧
        ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k) →
          LinkPoly.jones P o = (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ (k - 1) :=
  sorry

end JonesUnknot
