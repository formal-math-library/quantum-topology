/-
Invariance of the Khovanov–Rozansky complex of a tangle diagram: statement.
-/
import Canon.KhovanovRozansky.DiagramPotential
import Canon.StandardForms.KhovanovRozansky
import Canon.Tangle.Presents
import Canon.Tangle.Isotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Ring.Parity

/-!
# Invariance of the complex of factorizations of a tangle diagram

The complexes of factorizations that Khovanov and Rozansky attach to any two marked diagrams of
one oriented tangle are compared in the homotopy category of complexes over the homotopy category
of graded factorizations of the potential of the end points.  They are isomorphic if the numbers
of crossings have the same parity, and isomorphic up to the shift `⟨1⟩` of the `ℤ/2`-grading
otherwise, since a move of type I shifts that grading.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- **Invariance of the Khovanov–Rozansky complex** (Khovanov–Rozansky, Theorem 2).  Let `L` be an
oriented tangle and let `(D, o)` and `(D', o')` be any two oriented diagrams of `L`, that is,
diagrams of tangles isotopic to `L` with fixed end points, with any markings `m` and `m'`.  Then
the two diagrams are directed alike at every end point, so that the complexes `C(D)` and `C(D')`
are complexes of graded factorizations of one potential, the potential `w = ∑ ± xᵢⁿ⁺¹` of `D`,
over the polynomial ring in the end points.  In the homotopy category of complexes over the
homotopy category of graded factorizations of `w`,

* `C(D)` and `C(D')` are isomorphic if the numbers of crossings of `D` and `D'` have the same
  parity;
* `C(D)` and `C(D')⟨1⟩` are isomorphic if they have different parities, as for a diagram and the
  same diagram with a single kink added.

Catalogue: qt-thm-invariance-of-the-khovanov-rozansky-complex-under-reidemeist

First proved or stated (we believe): Khovanov, Rozansky (2004), Matrix factorizations and link homology [published 2008].
See more: khovanov-rozansky-matrix-factorizations-i p.79
See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.84

Convention: for numbers of crossings of different parity the isomorphism is onto `C(D')⟨1⟩`, as a type I move shifts the grading (p.84); without the shift the claim fails there as we read it (p.79: parity = number of circles: the unknot is odd without crossings, even with one). Factorizations: no finiteness condition.
-/
theorem nonempty_complex_iso_of_presents {k l a b : ℕ} (n : ℕ) (L : TangleB k l)
    (D D' : TangleB.PD a b) (o : D.Orientation) (o' : D'.Orientation)
    (m : Marking D) (m' : Marking D')
    (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) :
    ∃ h : ∀ p : Fin a ⊕ Fin b,
        o'.out (Sum.inr p : (Fin D'.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) =
          o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
      let K := HomotopyCategory.quotient (hmfAll (Fin a ⊕ Fin b) n (potential n D o))
        (ComplexShape.up ℤ)
      let C := K.obj
        (complex n D o m
          (fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)))
          fun _ => rfl)
      let C' := K.obj
        (complex n D' o' m'
          (fun p => o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)))
          h)
      (Even (D.numCrossings + D'.numCrossings) → Nonempty (C ≅ C')) ∧
        (Odd (D.numCrossings + D'.numCrossings) →
          Nonempty (C ≅ (StandardForms.KhovanovRozansky.parityShift (Fin a ⊕ Fin b) n
            (potential n D o)).obj C')) :=
  sorry

end KhovanovRozansky
