import Canon.Lemmas.Burau.Reduced
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The Burau representations of the braid groups

The Burau representation sends a braid on `m` strands to an invertible `m`-by-`m` matrix of
integral Laurent polynomials in one variable `t`; the reduced Burau representation sends it to
an invertible matrix of size `m - 1`.

## Main definitions

* `Burau.generatorMatrix m i`: the Burau matrix of the Artin generator `σ i`.
* `Burau.burau m`: the Burau representation of the braid group on `m` strands.
* `Burau.reducedGeneratorMatrix m i`: the reduced Burau matrix of the Artin generator `σ i`.
* `Burau.reducedBurau m`: the reduced Burau representation of the braid group on `m` strands.

The Alexander polynomial of a closed braid, which is computed from the reduced Burau
representation, is in `Canon.Burau.Alexander`. The properties of these notions are proved in
`Canon.Lemmas.Burau`.
-/

open LaurentPolynomial

namespace Burau

/-- The Burau matrix of the Artin generator `σ i` of the braid group on `m` strands. It is the
identity matrix, except that the two-by-two block in the rows and columns `i`, `i + 1` has the
rows `(1 - t, t)` and `(1, 0)`. -/
noncomputable def generatorMatrix (m : ℕ) (i : Fin (m - 1)) :
    Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ) :=
  Matrix.of fun k l : Fin m =>
    if k.val = i.val then
      if l.val = i.val then 1 - T 1 else if l.val = i.val + 1 then T 1 else 0
    else if k.val = i.val + 1 then
      if l.val = i.val then 1 else 0
    else if k = l then 1 else 0

/-- The Burau matrix of a generator is the two-parameter block matrix of
`Canon.Lemmas.Burau.Basic` with parameters `t` and `1`. -/
theorem generatorMatrix_eq_blockMat (m : ℕ) (i : Fin (m - 1)) :
    generatorMatrix m i = blockMat (block (T 1) 1) i := by
  refine Matrix.ext fun k l => ?_
  simp only [generatorMatrix, blockMat, block, Matrix.of_apply, Fin.ext_iff, lo_val, hi_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    mul_one, ite_self]

/-- The Burau matrix of a generator is invertible. -/
theorem isUnit_generatorMatrix (m : ℕ) (i : Fin (m - 1)) : IsUnit (generatorMatrix m i) := by
  have h := (gen (isUnit_T (R := ℤ) 1).unit 1 i).isUnit
  rwa [gen_val, IsUnit.unit_spec, Units.val_one, ← generatorMatrix_eq_blockMat] at h

/-- The Burau matrices of two generators that are not neighbours commute. -/
theorem generatorMatrix_comm (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 2 ≤ j.val) :
    generatorMatrix m i * generatorMatrix m j = generatorMatrix m j * generatorMatrix m i := by
  rw [generatorMatrix_eq_blockMat, generatorMatrix_eq_blockMat]
  exact blockMat_comm _ _ h

/-- The Burau matrices of two neighbouring generators satisfy the braid relation. -/
theorem generatorMatrix_braid (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 1 = j.val) :
    generatorMatrix m i * generatorMatrix m j * generatorMatrix m i =
      generatorMatrix m j * generatorMatrix m i * generatorMatrix m j := by
  rw [generatorMatrix_eq_blockMat, generatorMatrix_eq_blockMat]
  exact blockMat_block_braid _ _ h

/-- The Burau representation of the braid group on `m` strands: the homomorphism to the
invertible `m`-by-`m` matrices over the integral Laurent polynomials in `t` that sends the
generator `σ i` to the matrix `I ⊕ M ⊕ I`, where `M` is the two-by-two matrix with rows
`(1 - t, t)` and `(1, 0)`, placed in the rows and columns `i`, `i + 1`.

See more: birman-brendle-braids-survey p.46
Convention: generators are numbered from 0, so `σ i` is the σ_{i+1} of the source and its block sits in the rows and columns `i`, `i + 1` (counted from 0); the block is written by rows, with `1 - t` in the upper left corner.
-/
noncomputable def burau (m : ℕ) : Braid.BraidGroup m →* GL (Fin m) (LaurentPolynomial ℤ) :=
  Braid.BraidGroup.lift (fun i => (isUnit_generatorMatrix m i).unit)
    (fun i j h => Units.ext (generatorMatrix_comm m i j h))
    (fun i j h => Units.ext (generatorMatrix_braid m i j h))

/-- The reduced Burau matrix of the Artin generator `σ i` of the braid group on `m` strands. It
is the identity matrix of size `m - 1`, except for its column `i`, which has the entry `-t` in
the rows `i - 1` and `i` and the entry `-1` in the row `i + 1`, as far as these rows exist. -/
noncomputable def reducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun k l : Fin (m - 1) =>
    if l = i then
      if k.val + 1 = i.val then -T 1 else if k = i then -T 1
      else if k.val = i.val + 1 then -1 else 0
    else if k = l then 1 else 0

/-- The reduced Burau matrix of a generator is the reduced matrix of
`Canon.Lemmas.Burau.Reduced` with parameter `t`. -/
theorem reducedGeneratorMatrix_eq_reducedMat (m : ℕ) (i : Fin (m - 1)) :
    reducedGeneratorMatrix m i = reducedMat (T 1) i := rfl

/-- The reduced Burau matrix of a generator is invertible. -/
theorem isUnit_reducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    IsUnit (reducedGeneratorMatrix m i) := by
  have h := isUnit_reducedMat (isUnit_T (R := ℤ) 1).unit i
  rwa [IsUnit.unit_spec, ← reducedGeneratorMatrix_eq_reducedMat] at h

/-- The reduced Burau matrices of two generators that are not neighbours commute. -/
theorem reducedGeneratorMatrix_comm (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 2 ≤ j.val) :
    reducedGeneratorMatrix m i * reducedGeneratorMatrix m j =
      reducedGeneratorMatrix m j * reducedGeneratorMatrix m i := by
  rw [reducedGeneratorMatrix_eq_reducedMat, reducedGeneratorMatrix_eq_reducedMat]
  exact reducedMat_comm _ i j h

/-- The reduced Burau matrices of two neighbouring generators satisfy the braid relation. -/
theorem reducedGeneratorMatrix_braid (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 1 = j.val) :
    reducedGeneratorMatrix m i * reducedGeneratorMatrix m j * reducedGeneratorMatrix m i =
      reducedGeneratorMatrix m j * reducedGeneratorMatrix m i * reducedGeneratorMatrix m j := by
  rw [reducedGeneratorMatrix_eq_reducedMat, reducedGeneratorMatrix_eq_reducedMat]
  exact reducedMat_braid _ i j h

/-- The reduced Burau representation of the braid group on `m` strands: the homomorphism to
the invertible matrices of size `m - 1` over the integral Laurent polynomials in `t` that
sends the generator `σ i` to the identity matrix with its column `i` replaced by the column
with `-t` in the rows `i - 1` and `i` and `-1` in the row `i + 1`. For a generator that is
neither the first nor the last, this is the matrix `I ⊕ N ⊕ I` for the three-by-three matrix
`N` with rows `(1, -t, 0)`, `(0, -t, 0)`, `(0, -1, 1)`, whose middle entry `-t` sits in the
row and column `i`.

See more: birman-brendle-braids-survey p.46
Convention: generators are numbered from 0, so `σ i` is the σ_{i+1} of the source and the middle entry `-t` of its block is in the row and column `i` (counted from 0); the matrices have size `m - 1`, and for the first and the last generator the block is cut off at the border of the matrix.
-/
noncomputable def reducedBurau (m : ℕ) :
    Braid.BraidGroup m →* GL (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  Braid.BraidGroup.lift (fun i => (isUnit_reducedGeneratorMatrix m i).unit)
    (fun i j h => Units.ext (reducedGeneratorMatrix_comm m i j h))
    (fun i j h => Units.ext (reducedGeneratorMatrix_braid m i j h))

end Burau
