/-
Levine's homomorphism from the knot concordance group to the algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Knot.ConcordanceGroup
import Canon.Knot.SphereSeifertMatrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Levine's homomorphism

The Seifert form of a knot on a Seifert surface is an abstract Seifert form, and its class in the
algebraic concordance group depends only on the concordance class of the knot.  Levine's
homomorphism is the homomorphism from the knot concordance group that results.

## Main definitions

* `MixedLemmas.IsLevineHomomorphism c φ`: the homomorphism `φ` from the concordance group sends the
  class `c K` of every knot `K` to the class of its Seifert forms.
-/

open Metric
open scoped Manifold

namespace MixedLemmas

/-- The group `G` with the class map `c` is the knot concordance group, and the homomorphism `φ`
from `G` to the algebraic concordance group is **Levine's homomorphism**: for every Seifert surface
of a knot `K`, with Seifert matrix `S` in some basis of its first homology, the Seifert form is an
abstract Seifert form, and `φ` sends the class `c K` to its algebraic concordance class.

See more: livingston-survey-knot-concordance p.5
Convention: the Seifert form is read in coordinates, as the form `(x, y) ↦ xᵀ S y` on `ℤ ^ r`; all Seifert surfaces are asked for, not one that is chosen. -/
def IsLevineHomomorphism {G : Type*} [AddCommGroup G]
    (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G)
    (φ : G →+ Knot.AlgebraicConcordanceGroup) : Prop :=
  Knot.IsConcordanceGroup G c ∧
    ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r : ℕ)
      (S : Matrix (Fin r) (Fin r) ℤ), Knot.IsSphereSeifertMatrix K S →
        ∃ h : LinearMap.BilinForm.IsSeifertForm (Matrix.toBilin' S),
          φ (c K) = Knot.AlgebraicConcordanceGroup.mk ⟨r, Matrix.toBilin' S, h⟩

end MixedLemmas
