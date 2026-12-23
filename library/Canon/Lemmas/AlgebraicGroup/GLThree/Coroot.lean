/-
Opposite root subgroups of `GL₃` and the coroot.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Torus

/-!
# Opposite root subgroups of `GL₃` and the coroot

For a root `r = e_a - e_b` of `GL₃` the root subgroups `x_r` and `x_{-r}` are matched as the upper
and lower unipotent subgroups of `SL₂` are: over the Laurent polynomials in `T`,
`x_r(T) x_{-r}(-T⁻¹) x_r(T) = r^∨(T) · x_r(1) x_{-r}(-1) x_r(1)`, where `r^∨` is the coroot.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k]

/-- The negative of the `r`-th root of `GL₃`, the root with the index `gl3.reflectionPerm r r`,
has the transposed position: it is `e_b - e_a` when the `r`-th root is `e_a - e_b`. -/
lemma pos_reflectionPerm_self (r : Fin 6) : pos (gl3.reflectionPerm r r) = (pos r).swap := by
  revert r
  decide

/-- The value of the cocharacter of the coroot of the `r`-th root of `GL₃` at a unit `u` on the
character `e_c`: the power of `u` whose exponent is the `c`-th coordinate of the coroot. -/
lemma cocharacterPoint_coroot'_e {R : Type*} [CommRing R] (r : Fin 6) (u : Rˣ) (c : Fin 3) :
    cocharacterPoint (gl3.coroot' r) u (Multiplicative.ofAdd (e c)) =
      ((u ^ (![(gl3Root r).1, (gl3Root r).2.1, (gl3Root r).2.2] c : ℤ) : Rˣ) : R) := by
  have h : gl3.coroot' r (e c) = ![(gl3Root r).1, (gl3Root r).2.1, (gl3Root r).2.2] c := by
    rw [gl3_coroot']
    fin_cases c <;> simp [e]
  rw [← h]
  rfl

/-- The root subgroups of a root `r` of `GL₃` and of its negative (the root with the index
`gl3.reflectionPerm r r`) satisfy the relation of `SL₂` that gives the coroot:
`x_r(T) x_{-r}(-T⁻¹) x_r(T) · (x_r(1) x_{-r}(-1) x_r(1))⁻¹ = r^∨(T)`. -/
theorem coroot_gl3 (r : Fin 6) :
    (rootPoint (rootHomGL3 k r) (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL3 k (gl3.reflectionPerm r r))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL3 k r) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (rootHomGL3 k r) (1 : LaurentPolynomial k) *
        rootPoint (rootHomGL3 k (gl3.reflectionPerm r r)) (-1 : LaurentPolynomial k) *
        rootPoint (rootHomGL3 k r) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torusGL3 k : GL3 k →ₐ[k] _)
        (cocharacterPoint (gl3.coroot' r) (universalUnit k)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  simp only [mul_val, Fin.sum_univ_three, rootPoint_rootHomGL3_x, torusPoint_torusGL3_x,
    pos_reflectionPerm_self, cocharacterPoint_coroot'_e]
  fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [elementary, pos, gl3Root]

end HopfAlgebra.GLThree
