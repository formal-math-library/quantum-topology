import Canon.AffineVariety.AlgebraicSet
import Canon.BMW.ShortPresentation
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple modules of the Birman–Wenzl algebras at generic parameters
-/

namespace BMWShortAlgebra

/-- Catalogue: qt-thm-w-generic-semisimplicity-of-bmw-algebras-and-label

For `n ≥ 1` there is a nonempty Zariski-open set of pairs of nonzero complex numbers `(l, m)`,
the complement of an algebraic set `Z`, on which the algebra `BMW_n(l, m)` is finite-dimensional
and semisimple and has its simple modules, up to isomorphism, in bijection with the partitions of
the numbers `n - 2 k`, `0 ≤ k ≤ n / 2`.
First proved or stated (we believe): Birman, Wenzl (1989), Braids, link polynomials and a new algebra [generic structure, over fraction field]; Morton, Wassermann (1989), A basis for the Birman-Wenzl algebra [semisimplicity on Zariski-open parameter set]; Wenzl (1990), Quantum groups and subfactors of type B, C, and D [semisimplicity for explicit parameter range]. -/
theorem generic_finite_semisimple_simpleClass.{v} (n : ℕ) (hn : 1 ≤ n) :
    ∃ Z : Set (Fin 2 → ℂ), AffineVariety.IsAlgebraicSet Z ∧
      (∃ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z) ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z →
        Module.Finite ℂ (BMWShortAlgebra ℂ l m n) ∧
        IsSemisimpleRing (BMWShortAlgebra ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          TensorCat.SimpleClass (ModuleCat.{v} (BMWShortAlgebra ℂ l m n))) := sorry

end BMWShortAlgebra
