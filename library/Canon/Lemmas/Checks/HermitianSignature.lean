/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.LevineTristram.Realification
import Canon.LinearAlgebra.Matrix.HermitianSignature

/-!
# Signatures of hermitian matrices

The signature of a hermitian matrix is half that of its realification.  So it is additive, and on
real symmetric matrices it is their signature.

## Main results

* `Checks.HermitianSignature.hermitianSignature_fromBlocks_neg`
* `Checks.HermitianSignature.hermitianSignature_map_ofReal`
-/

open Matrix

namespace Checks.HermitianSignature

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The signature is half that of the realification. -/
theorem two_mul_hermitianSignature {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    2 * B.hermitianSignature = B.realification.signature :=
  (signature_realification_eq_roots hB).symm

/-- The signature of the difference of two hermitian matrices. -/
theorem hermitianSignature_fromBlocks_neg {B : Matrix m m ℂ} {C : Matrix n n ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (fromBlocks B 0 0 (-C)).hermitianSignature = B.hermitianSignature - C.hermitianSignature := by
  have h := two_mul_hermitianSignature (hB.fromBlocks conjTranspose_zero hC.neg)
  rw [signature_realification_fromBlocks_zero, realification_neg, signature_neg,
    ← two_mul_hermitianSignature hB, ← two_mul_hermitianSignature hC] at h
  linarith

/-- On real symmetric matrices it is their signature. -/
theorem hermitianSignature_map_ofReal {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (B.map Complex.ofReal).hermitianSignature = B.signature := by
  have hC : (B.map Complex.ofReal).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      ← hB.apply i j, star_trivial]
  have h := two_mul_hermitianSignature hC
  have e : (B.map Complex.ofReal).realification = fromBlocks B 0 0 B := by
    ext (i | i) (j | j) <;> simp [realification]
  rw [e, signature, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero] at h
  rw [signature]
  push_cast at h
  linarith

end Checks.HermitianSignature
