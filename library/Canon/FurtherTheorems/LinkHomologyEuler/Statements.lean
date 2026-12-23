/-
The sl(n) link homology of Khovanov and Rozansky is finite-dimensional and an invariant, and its
graded Euler characteristic is the quantum sl(n) link polynomial: statement.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Presents
import Canon.Homfly.QuantumLinkPolynomial
import Canon.KhovanovRozansky.LinkHomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The graded Euler characteristic of `sl(n)` link homology

* `FurtherTheorems.LinkHomologyEuler.linkHomology_eulerCharacteristic`: for `n ≥ 1` the homology
  `Hₙ(D)` of an oriented link diagram is finite-dimensional, up to isomorphism it depends only on
  the link, and its graded Euler characteristic is the quantum `sl(n)` link polynomial.
-/

open scoped DirectSum Manifold

namespace FurtherTheorems.LinkHomologyEuler

open KhovanovRozansky

/-- **The `sl(n)` link homology categorifies the quantum `sl(n)` link polynomial.**  Let `n` be a
positive integer.

(1) For every diagram `D` of an oriented link `L`, the sum `Hₙ(D)` of the spaces `Hₙ^{i,j}(D)`
over all integers `i` and `j` is a finite-dimensional rational vector space.  For every other
diagram `D'` of `L` and all `i` and `j`, the space `Hₙ^{i,j}(D')` is isomorphic to `Hₙ^{i,j}(D)`.

(2) If `L` has at least one component, then the graded Euler characteristic of `Hₙ(D)`, the sum
`∑ (-1) ^ i * q ^ j * dim Hₙ^{i,j}(D)` over all `i` and `j`, is the `sl(n)` specialisation `Pₙ(L)`
of the HOMFLY polynomial with the value `[n]` on the unknot.

Catalogue: qt-thm-w-part-khovanov-rozansky-1
Convention: `Pₙ(L)` is `invert (Homfly.quantumLinkPolynomial n L.toSphere)`: the source has `qⁿ` at the left-handed crossings, which its homology counts as positive, and `Homfly.quantumLinkPolynomial` has `qⁿ` at the right-handed ones. -/
theorem linkHomology_eulerCharacteristic (n : ℕ) (hn : 0 < n) :
    (∀ {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
      FiniteDimensional ℚ (⨁ p : ℤ × ℤ, linkHomology n D o p.1 p.2) ∧
      ∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L → ∀ i j : ℤ,
        Nonempty (linkHomology n D' o' i j ≃ₗ[ℚ] linkHomology n D o i j)) ∧
    ∀ {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
      Module.gradedEulerChar ℚ (fun i j : ℤ => linkHomology n D o i j) =
        LaurentPolynomial.invert (Homfly.quantumLinkPolynomial n L.toSphere) :=
  sorry

end FurtherTheorems.LinkHomologyEuler
