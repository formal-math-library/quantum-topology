/-
The graded Euler characteristic of a cochain complex of graded vector spaces.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The graded Euler characteristic of a complex of graded vector spaces

Let `C` be a cochain complex of vector spaces over a field `k`, each `C^i` graded by the group
`(1/D)ℤ` of rational numbers with denominator dividing `D`, with homogeneous differentials.  Its
cohomology `H^i(C) = ker d^i / im d^(i-1)` is graded by the degrees of homogeneous cycles, and
the graded Euler characteristic of `C` is the formal series `∑_j c_j q^j` with
`c_j = ∑_i (-1)^i dim H^i(C)_j`.

## Main definitions

* `CochainComplex.IsGrading D C 𝒜`: the family of subspaces `𝒜 i j` grades the terms of `C` by
  `(1/D)ℤ` and the differentials are homogeneous; `CochainComplex.Grading D C` is the type of
  these families.
* `CochainComplex.gradedCohomology C 𝒜 i j`: the piece `H^i(C)_j` of the cohomology of `C`, the
  classes of the cycles in the piece `𝒜 i j` of `C^i`.
* `CochainComplex.gradedEulerChar D C 𝒜`: the graded Euler characteristic of `C`, as the
  function that sends a degree `j` in `(1/D)ℤ` to the coefficient `c_j` of `q^j`.
-/

namespace CochainComplex

universe v u

variable {k : Type u} [Field k]

/-- A family `𝒜` of subspaces `𝒜 i j` of the terms `C^i` of a cochain complex `C` of vector
spaces, with `j` in the subgroup `(1/D)ℤ` of the rational numbers, is a grading of `C` if it
makes `C` a cochain complex of `(1/D)ℤ`-graded vector spaces: each term `C^i` is the direct sum
of its pieces `𝒜 i j`, and each differential `d^i : C^i → C^(i+1)` is homogeneous, carrying the
piece of each degree `j` into the piece of degree `j + δ` for a fixed `δ`, its degree. -/
def IsGrading (D : ℕ+) (C : CochainComplex (ModuleCat.{v} k) ℤ)
    (𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i)) : Prop :=
  (∀ i : ℤ, DirectSum.IsInternal (𝒜 i)) ∧
    ∀ i : ℤ, ∃ δ : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
      ∀ j : AddSubgroup.zmultiples ((D : ℚ)⁻¹),
        (𝒜 i j).map (C.d i (i + 1)).hom ≤ 𝒜 (i + 1) (j + δ)

/-- The gradings by `(1/D)ℤ` of a cochain complex `C` of vector spaces: the families of
subspaces that make `C` a cochain complex of `(1/D)ℤ`-graded vector spaces. -/
abbrev Grading (D : ℕ+) (C : CochainComplex (ModuleCat.{v} k) ℤ) : Type v :=
  {𝒜 : ∀ i : ℤ, AddSubgroup.zmultiples ((D : ℚ)⁻¹) → Submodule k (C.X i) // IsGrading D C 𝒜}

/-- The piece `H^i(C)_j` of the `i`-th cohomology `H^i(C) = ker d^i / im d^(i-1)` of a cochain
complex `C` of vector spaces whose terms `C^i` come with families of subspaces `𝒜 i j`, the
pieces of degree `j` of a grading: the classes in `C^i / im d^(i-1)` of the cycles that lie
in `𝒜 i j`. -/
def gradedCohomology (C : CochainComplex (ModuleCat.{v} k) ℤ) {G : Type*}
    (𝒜 : ∀ i : ℤ, G → Submodule k (C.X i)) (i : ℤ) (j : G) :
    Submodule k (C.X i ⧸ LinearMap.range (C.d (i - 1) i).hom) :=
  Submodule.map (LinearMap.range (C.d (i - 1) i).hom).mkQ
    (LinearMap.ker (C.d i (i + 1)).hom ⊓ 𝒜 i j)

/-- The graded Euler characteristic `χ_q(C) = ∑_j c_j q^j` of a cochain complex `C` of
`(1/D)ℤ`-graded vector spaces over a field `k`, for a positive integer `D`: the formal series
in `q^(1/D)` with the integer coefficients `c_j = ∑_i (-1)^i dim H^i(C)_j`, where `H^i(C)_j` is
the piece of degree `j` of the cohomology `H^i(C) = ker d^i / im d^(i-1)`, spanned by the
classes of the homogeneous cycles of degree `j`.  The complex is a cochain complex of
`k`-vector spaces indexed by the integers with a grading `𝒜` by the subgroup `(1/D)ℤ` of the
rational numbers for which the differentials are homogeneous (`CochainComplex.IsGrading`), and
the series is given as the function `j ↦ c_j` on `(1/D)ℤ`, its family of coefficients.  When
only finitely many `H^i(C)_j` are non-zero it is the Laurent polynomial
`∑_i (-1)^i qdim H^i(C)`.

See more: bar-natan-khovanov-2002 p.5
See more: bar-natan-khovanov-2002 p.5
Convention: the series `∑_j c_j q^j` is given as its coefficient function `j ↦ c_j` on `(1/D)ℤ`; `c_j` is `0` if `H^i(C)_j ≠ 0` for infinitely many `i`, and an infinite-dimensional `H^i(C)_j` counts as `0` (the source has `⊕_i H^i(C)_j` finite-dimensional). -/
noncomputable def gradedEulerChar (D : ℕ+) (C : CochainComplex (ModuleCat.{v} k) ℤ)
    (𝒜 : Grading D C) : AddSubgroup.zmultiples ((D : ℚ)⁻¹) → ℤ :=
  fun j ↦ ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (gradedCohomology C 𝒜.1 i j) : ℤ)

end CochainComplex
