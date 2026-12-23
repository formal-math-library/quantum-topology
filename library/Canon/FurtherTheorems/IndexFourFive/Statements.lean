/-
The members of the list of subfactor standard invariants of index between four and five: statement.
-/
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Subfactor.ComplexConjugation
import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.Extremal
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.StandardInvariantClass
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The standard invariants of index strictly between four and five, by name

Standard invariants are counted up to isomorphism; the numbers in `Fin 10` stand for subfactors
that represent them.

* `FurtherTheorems.IndexFourFive.exists_ten_standardInvariants`: besides the Haagerup, extended
  Haagerup and Asaeda–Haagerup pairs, the list of ten consists of the 3311 invariant of Goodman,
  de la Harpe and Jones with its dual and of Izumi's 2221 invariant with its complex conjugate.
-/

open scoped ENNReal
open Subfactor

namespace FurtherTheorems.IndexFourFive

universe u

/-- **The ten standard invariants of index strictly between four and five.** Let `T` be the set of
the standard invariants, up to isomorphism, of extremal subfactors with index in `(4, 5)`, other
than the Temperley–Lieb–Jones ones, whose principal graph is `A∞`. There are ten extremal subfactors
whose standard invariants lie in `T`, are pairwise not isomorphic and exhaust `T`, and they are the
following.

* Number `0` is the 3311 subfactor of Goodman, de la Harpe and Jones: its index is `3 + √3` and its
  principal and its dual principal graph are both the graph 3311. Its standard invariant is not
  self-dual, and number `1` has the dual of it.
* Number `2` is Izumi's 2221 subfactor: its index is `(5 + √21) / 2`, its principal and its dual
  principal graph are both the graph 2221, and its standard invariant is self-dual. Number `3` is a
  complex conjugate of number `2`.
* Numbers `4`, `6` and `8` are the Haagerup, the extended Haagerup and the Asaeda–Haagerup
  subfactor, given by their indices and their pairs of graphs, and numbers `5`, `7` and `9` have the
  duals of their standard invariants.

Catalogue: qt-thm-w-part-subfactors-index-at-most-5-1 -/
theorem exists_ten_standardInvariants :
    ∃ (H : Fin 10 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsExtremal (N k) (M k) ∧ 4 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) < 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), IsExtremal P Q → 4 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q < 5 →
        (IsTemperleyLiebJones P Q ∧
            VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty) ∨
          ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      (VonNeumannAlgebra.jonesIndex (N 0) (M 0) = ENNReal.ofReal (3 + √3) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 0) (M 0) PointedGraph.ghj3311 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 0) (M 0) PointedGraph.ghj3311 ∧
        ¬ HaveDualStandardInvariants (N 0) (M 0) (N 0) (M 0) ∧
        HaveDualStandardInvariants (N 0) (M 0) (N 1) (M 1)) ∧
      (VonNeumannAlgebra.jonesIndex (N 2) (M 2) = ENNReal.ofReal ((5 + √21) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 2) (M 2) PointedGraph.izumi2221 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 2) (M 2) PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants (N 2) (M 2) (N 2) (M 2) ∧
        ∃ θ : (M 2).toStarSubalgebra ≃+* (M 3).toStarSubalgebra,
          IsComplexConjugateVia (N 2) (M 2) (N 3) (M 3) θ) ∧
      (VonNeumannAlgebra.jonesIndex (N 4) (M 4) = ENNReal.ofReal ((5 + √13) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 4) (M 4) PointedGraph.haagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 4) (M 4) PointedGraph.haagerupDual ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 5) (M 5)) ∧
      (VonNeumannAlgebra.jonesIndex (N 6) (M 6) = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 6) (M 6) PointedGraph.extendedHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 6) (M 6) PointedGraph.extendedHaagerupDual ∧
        HaveDualStandardInvariants (N 6) (M 6) (N 7) (M 7)) ∧
      VonNeumannAlgebra.jonesIndex (N 8) (M 8) = ENNReal.ofReal ((5 + √17) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 8) (M 8) PointedGraph.asaedaHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 8) (M 8) PointedGraph.asaedaHaagerupDual ∧
        HaveDualStandardInvariants (N 8) (M 8) (N 9) (M 9) :=
  sorry

end FurtherTheorems.IndexFourFive
