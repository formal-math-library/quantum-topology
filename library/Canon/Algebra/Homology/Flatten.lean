/-
The flattening (totalization) of a double complex into a single complex.
-/
import Mathlib.Algebra.Homology.TotalComplex

/-!
# The flattening of a double complex

A double complex has objects `C^{i,j}` indexed by pairs of integers, horizontal differentials
`C^{i,j} ⟶ C^{i+1,j}` and vertical differentials `C^{i,j} ⟶ C^{i,j+1}`, each of square zero and
commuting with each other.  Its flattening, or totalization, is the single complex whose object in
degree `n` is the direct sum of the `C^{i,j}` with `i + j = n` and whose differential is the
horizontal differential plus `(-1)^i` times the vertical one on the summand `C^{i,j}`.  Mathlib
has this as the total complex `HomologicalComplex₂.total`; this file gives the integer-graded
cohomological case the name used for Khovanov's cube of resolutions.

## Main definitions

* `HomologicalComplex₂.flatten K`: the flattening of the double complex `K`.
-/

namespace HomologicalComplex₂

open CategoryTheory

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The flattening, or totalization, of a double complex `K` with objects `K^{i,j}` indexed by
pairs of integers, horizontal differentials `d_h : K^{i,j} ⟶ K^{i+1,j}` and vertical differentials
`d_v : K^{i,j} ⟶ K^{i,j+1}` that commute with each other.  It is the cochain complex whose object
in degree `n` is the direct sum of the objects `K^{i,j}` with `i + j = n`, which is assumed to
exist, and whose differential is `d_h + (-1)^i d_v` on the summand `K^{i,j}`.

See more: bar-natan-khovanov-2002 p.2
See more: bar-natan-khovanov-2002 p.10
Convention: a double complex is a complex of complexes, so that its two differentials commute; the first index is the horizontal one; this is Mathlib's total complex `HomologicalComplex₂.total` for the cohomological grading by the integers, whose sign rule is the one stated. -/
noncomputable abbrev flatten (K : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] : CochainComplex A ℤ :=
  K.total (ComplexShape.up ℤ)

end HomologicalComplex₂
