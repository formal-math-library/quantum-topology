import Canon.Braid.Basic
import Canon.Lemmas.Braid.Basic
import Canon.LawrenceKrammer.Matrix
import Canon.Lemmas.LawrenceKrammer.Relations

/-!
# The Lawrence–Krammer representation in matrix form

For a commutative ring `R` and two units `q`, `t` of `R`, the matrices
`LawrenceKrammer.genMatrix q t n i` of Bigelow's Theorem 4.1 are invertible and satisfy Artin's
braid relations (`Canon.Lemmas.LawrenceKrammer.Relations`). They therefore define a
representation of the braid group on `n` strands by invertible matrices of size `n (n - 1) / 2`,
the Lawrence–Krammer representation.

## Main definitions

* `LawrenceKrammer.genUnit q t n i`: the matrix of the generator `σ i` as an invertible matrix.
* `LawrenceKrammer.rep q t n`: the representation, a homomorphism from `Braid.BraidGroup n` to
  the group `GL _ R` of invertible matrices indexed by the pairs `(j, k)`, `j < k < n`.
-/

namespace LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The matrix `genMatrix q t n i` of the Artin generator `σ i` as an invertible matrix, for
units `q` and `t`: a unit of the ring of matrices with rows and columns indexed by the pairs
`(j, k)`, `j < k < n`. Its inverse is `(t q³)⁻¹ (σ² + (q + t q² - 1) σ + (t q³ - q - t q²))`, by
the cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0`. -/
noncomputable def genUnit (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :=
  Units.mk (genMatrix (q : R) (t : R) n i)
    (((t * q ^ 3)⁻¹ : Rˣ).val • genAdjoint (q : R) (t : R) n i)
    (by
      rw [Matrix.mul_smul, genMatrix_mul_genAdjoint, smul_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (by
      rw [Matrix.smul_mul, genAdjoint_mul_genMatrix, smul_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

/-- The Lawrence–Krammer representation of the braid group on `n` strands, in matrix form, with
parameters two units `q`, `t` of a commutative ring `R`: the homomorphism from `B_n` to the
invertible matrices over `R` with rows and columns indexed by the pairs `(j, k)`, `j < k < n`,
that sends each Artin generator `σ i` to the matrix `genMatrix q t n i` of Theorem 4.1. Over
the ring of Laurent polynomials in two indeterminates `q`, `t` with integer coefficients this is
the action of `B_n` on the basis `v_{j,k}` of the theorem.

See more: bigelow-braid-groups-linear p.10
Convention: generators and basis vectors are numbered from 0 and the case `i = k - 1 ≠ j` carries `-(q² - q) t`, as for `genMatrix`; the ring and the units `q`, `t` are arbitrary, the source's case being the Laurent polynomials in `q` and `t` over the integers. -/
noncomputable def rep (q t : Rˣ) (n : ℕ) :=
  Braid.BraidGroup.lift (genUnit q t n)
    (fun _ _ h => Units.ext (genMatrix_comm (q : R) (t : R) h))
    (fun _ _ h => Units.ext (genMatrix_braid (q : R) (t : R) h))

end LawrenceKrammer
