/-
The roots of unity and normalising Gauss sums of the abelian invariants of 3-manifolds.
-/
import Canon.Lemmas.AbelianInvariant.PrimitiveRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The roots of unity of the abelian invariants

The root `q = MurakamiOhtsukiOkada.root N` has `q ^ (2 N) = q ^ (N N) = 1`, and the Gauss sums of
`(1)` and `(-1)` at it are not zero and multiply to `N`.

## Main results

* `MurakamiOhtsukiOkada.isPrimitiveRoot_root`.
* `MurakamiOhtsukiOkada.root_pow_two_mul`, `MurakamiOhtsukiOkada.gaussSum_root_one_mul_neg_one`.
-/

namespace MurakamiOhtsukiOkada

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- For odd `N` the root is a primitive root of unity of order `N`, for even `N` one of order
`2 N`. -/
theorem isPrimitiveRoot_root (hN : N ≠ 0) :
    IsPrimitiveRoot (root N) (if Odd N then N else 2 * N) := by
  unfold root
  split_ifs with h
  · exact Complex.isPrimitiveRoot_exp N hN
  · convert Complex.isPrimitiveRoot_exp (2 * N) (by omega) using 2
    push_cast
    field_simp

/-- The root of unity `q = root N` has `q ^ (2 N) = 1`. -/
theorem root_pow_two_mul : root N ^ (2 * N) = 1 :=
  (pow_eq_one_of_admissible (admissible_of_isPrimitiveRoot
    (isPrimitiveRoot_root (NeZero.ne N)))).1

/-- The root of unity `q = root N` has `q ^ (N N) = 1`. -/
theorem root_pow_mul_self : root N ^ (N * N) = 1 :=
  (pow_eq_one_of_admissible (admissible_of_isPrimitiveRoot
    (isPrimitiveRoot_root (NeZero.ne N)))).2

/-- The Gauss sums of `(1)` and `(-1)` at `root N` multiply to `N`. -/
theorem gaussSum_root_one_mul_neg_one :
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) *
      gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) = N :=
  gaussSum_one_mul_neg_one_of_isPrimitiveRoot (isPrimitiveRoot_root (NeZero.ne N))

/-- The Gauss sum of `(1)` at `root N` is not zero. -/
theorem gaussSum_root_one_ne_zero :
    gaussSum N (root N) (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 :=
  left_ne_zero_of_mul
    ((gaussSum_root_one_mul_neg_one (N := N)).trans_ne (Nat.cast_ne_zero.2 (NeZero.ne N)))

/-- The Gauss sum of `(-1)` at `root N` is not zero. -/
theorem gaussSum_root_neg_one_ne_zero :
    gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 :=
  right_ne_zero_of_mul
    ((gaussSum_root_one_mul_neg_one (N := N)).trans_ne (Nat.cast_ne_zero.2 (NeZero.ne N)))

end MurakamiOhtsukiOkada
