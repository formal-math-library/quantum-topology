/-
Algebraically slice knots.
-/
import Canon.Knot.SphereSeifertMatrix
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraically slice knots

A Seifert surface of genus `g` of a knot carries the Seifert form on its first homology, a free
abelian group of rank `2 g`.  The knot is algebraically slice when, for some Seifert surface, the
Seifert form is metabolic: it vanishes on a direct summand of rank `g`.  Every slice knot is
algebraically slice; the converse fails.

## Main definitions

* `Knot.IsAlgebraicallySlice K`: the knot `K` of the 3-sphere is algebraically slice.
-/

open scoped Manifold Matrix
open Metric

namespace Knot

/-- A knot `K` of the 3-sphere is **algebraically slice** if it has a Seifert surface whose
Seifert form is metabolic: for some Seifert matrix `S` of `K` of size `2 g`, the matrix of the
Seifert form of a surface of genus `g` in a basis of its first homology, the lattice `ℤ^{2g}` of
coordinates is the direct sum of a submodule `M` of rank `g` and another submodule, and
`xᵀ S y = 0` for all `x` and `y` in `M`.  Such an `M` is a metabolizer of the form.

See more: livingston-survey-knot-concordance p.5
Convention: the Seifert form is read in coordinates through a Seifert matrix; one Seifert surface with a metabolizer is asked for, and the direct summand is given by a complementary submodule. -/
def IsAlgebraicallySlice (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (g : ℕ) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
    IsSphereSeifertMatrix K S ∧
      ∃ M N : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl M N ∧ Module.finrank ℤ M = g ∧
        ∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ S *ᵥ y = 0

end Knot
