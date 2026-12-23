/-
Khovanov–Rozansky homology for n = 2 and Khovanov homology: statement.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.KhovanovRozansky.ClosedGraph
import Canon.KhovanovRozansky.MarkedResolution
import Canon.KhovanovRozansky.CohomologyRing
import Canon.KhovanovRozansky.TensorPowerGrading
import Canon.Khovanov.Homology
import Canon.Diagram.Presents
import Canon.Knot.Standard
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The case `n = 2` of the link homology of Khovanov and Rozansky

For `n = 2` the cohomology of every resolution of a link diagram is, as a graded vector space, a
tensor power of the cohomology ring of the 2-sphere, and the link homology is the rational
Khovanov homology of the mirror image with the second grading reversed.
-/

open scoped TensorProduct DirectSum Manifold

namespace KhovanovRozansky

/-- **Khovanov–Rozansky homology for `n = 2`** (Khovanov–Rozansky, Section 1).  Let `(D, o)` be an
oriented diagram of a link `L`.

(1) For every resolution `Γ` of `D`, marked with one or more marks on each arc of `D`, in any
numbers, the cohomology `H(Γ)`, the direct sum of its graded pieces `Hʲ(Γ)`, is isomorphic as a
graded rational vector space to the `m`-th tensor power of the algebra `A₂ = ℚ[X]/(X²)`, where `m`
is the number of circles left when the wide edges of `Γ` are removed: there is an isomorphism that
carries `Hʲ(Γ)` onto the part of degree `j` of the tensor power for every `j`, with no shift.
Here `A₂`, the rational cohomology ring of the 2-sphere, is the algebra `(CohomologyRing 2).1`,
the quotient `ℚ[X]/(X²)`, graded as in the source, with `1` in degree `-1` and `X` in degree `1`.

(2) For every oriented diagram `(D', o')` of the mirror image of `L` and all integers `i`, `j`,
the space `H₂^{i,j}(D)` is isomorphic to `ℚ ⊗ H^{i,-j}(D')`, where `H` is the Khovanov homology
with integer coefficients.

Catalogue: qt-thm-equivalence-of-sl-2-khovanov-rozansky-homology-with-khovanov

First proved or stated (we believe): Khovanov, Rozansky (2004), Matrix factorizations and link homology [published 2008]; Hughes (2013), A note on Khovanov-Rozansky sl2-homology and ordinary Khovanov homology.
See more: khovanov-functor-valued-tangles p.8
See more: khovanov-rozansky-matrix-factorizations-i p.11
See more: khovanov-rozansky-matrix-factorizations-i p.12

Convention: (1) is graded, A₂ with 1 in degree -1, X in degree 1 (p.46); one or more marks on each arc; links via any diagram; Khovanov homology as in his first paper (38 in his p.672): 1 in degree 1, X in degree -1, shifts -n₋ in height, n₊ - 2n₋ in degree (its {n} lowers degrees), as Bar-Natan, p.339 n.1.
-/
theorem nonempty_cohomology_linearEquiv_and_linkHomology_linearEquiv {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) :
    (∀ (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool),
      ∃ e : (⨁ j : ℤ, (markedResolution D o r s).cohomology 2 j) ≃ₗ[ℚ]
          ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges) (CohomologyRing 2).1,
        ∀ (j : ℤ) (t : ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges)
            (CohomologyRing 2).1),
          t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2
              (markedResolution D o r s).numCirclesDeletingWideEdges j ↔
            ∃ x : (markedResolution D o r s).cohomology 2 j,
              e (DirectSum.of (fun j => (markedResolution D o r s).cohomology 2 j) j x) = t) ∧
    ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L.mirror → ∀ i j : ℤ,
      Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] ℚ ⊗[ℤ] KhovanovB.homology ℤ D' o' i (-j)) :=
  sorry

end KhovanovRozansky
