/-
The diagonal torus and the root subgroups of `GL₃`.
-/
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.Lemmas.AlgebraicGroup.GLThree.Hopf
import Canon.Lemmas.RootSystem.GL3Weyl

/-!
# The diagonal torus and the root subgroups of `GL₃`

For the Hopf algebra `k[GL₃]` of `Canon.Lemmas.AlgebraicGroup.GLThree.Hopf` and the root datum
`RootPairingExamples.gl3` of `GL₃` (characters `ℤ³`, roots `e_a - e_b`):

* `torusGL3 k` is the diagonal torus, the bialgebra map `k[GL₃] → k[ℤ³]` sending `x_{aa}` to the
  character `e_a` and the other matrix coefficients to `0`;
* `rootHomGL3 k r` is the one-parameter subgroup of the root `r`, the unitriangular matrices
  `1 + y E_{ab}` for the root `e_a - e_b`;
* `rootPoint_rootHomGL3_x` and `torusPoint_torusGL3_x` give the entries of the points of the
  root subgroups and of the torus.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k]

/-- The character lattice `ℤ³` of the diagonal torus of `GL₃`. -/
abbrev XG := ℤ × ℤ × ℤ

/-- The character `e_a` of the diagonal torus: the `a`-th diagonal entry. -/
def e : Fin 3 → XG := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The position `(a, b)` of the off-diagonal entry of the root subgroup of the `r`-th root
`e_a - e_b` of `RootPairingExamples.gl3`. -/
def pos : Fin 6 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2), (1, 0), (2, 1), (2, 0)]

/-- The `r`-th root of `gl3` is `e a - e b`, where `(a, b) = pos r`. -/
lemma gl3_root_eq (r : Fin 6) : gl3.root r = e (pos r).1 - e (pos r).2 := by
  fin_cases r <;> decide

/-- In the group algebra of the character lattice, the basis elements of `χ` and of `-χ` are inverse
to each other. -/
lemma single_mul_neg (χ : XG) :
    (AddMonoidAlgebra.single χ 1 : AddMonoidAlgebra k XG) * AddMonoidAlgebra.single (-χ) 1 =
      1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

variable (k) in
/-- The diagonal matrix of the characters `e₁, e₂, e₃`. -/
def torusMatrix (i j : Fin 3) : AddMonoidAlgebra k XG :=
  if i = j then AddMonoidAlgebra.single (e i) 1 else 0

/-- The determinant of `torusMatrix k` is the basis element of the character `e 0 + e 1 + e 2`. -/
lemma det3_torusMatrix : det3 (torusMatrix k) = AddMonoidAlgebra.single (e 0 + e 1 + e 2) 1 := by
  simp [det3, torusMatrix, AddMonoidAlgebra.single_mul_single, add_assoc]

variable (k) in
/-- The diagonal torus `k[GL₃] → k[ℤ³]`, `x_{aa} ↦ e_a`. -/
def torusAlgHom : GL3 k →ₐ[k] AddMonoidAlgebra k XG :=
  liftGL3 (torusMatrix k) (by
    rw [det3_torusMatrix]
    exact IsUnit.of_mul_eq_one _ (single_mul_neg _))

/-- The map `torusAlgHom k` sends the coordinate function `x i j` to the `(i, j)` entry of
`torusMatrix k`. -/
lemma torusAlgHom_x (i j : Fin 3) : torusAlgHom k (x i j) = torusMatrix k i j :=
  liftGL3_x _ _ i j

variable (k) in
/-- The diagonal torus as a bialgebra map. -/
def torusGL3 : GL3 k →ₐc[k] AddMonoidAlgebra k XG :=
  BialgHom.ofAlgHom (torusAlgHom k)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, torusAlgHom_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp [torusMatrix])
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, torusAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, torusAlgHom_x, torusMatrix, Bialgebra.comulAlgHom_apply])

/-- The unitriangular matrix `1 + y E_{ab}` over a commutative ring. -/
def elementary {A : Type*} [CommRing A] (ab : Fin 3 × Fin 3) (y : A) (i j : Fin 3) : A :=
  if i = j then 1 else if (i, j) = ab then y else 0

/-- The determinant of the unitriangular matrix `elementary (pos r) y` is `1`. -/
lemma det3_elementary {A : Type*} [CommRing A] (r : Fin 6) (y : A) :
    det3 (elementary (pos r) y) = 1 := by
  fin_cases r <;> simp [det3, elementary, pos]

variable (k) in
/-- The one-parameter subgroup of the `r`-th root `e_a - e_b` of `GL₃`: the matrices
`1 + y E_{ab}`. -/
def rootHomGL3 (r : Fin 6) : GL3 k →ₐ[k] Polynomial k :=
  liftGL3 (elementary (pos r) Polynomial.X) (by rw [det3_elementary]; exact isUnit_one)

/-- The map `rootHomGL3 k r` sends the coordinate function `x i j` to the `(i, j)` entry of
`elementary (pos r) X`. -/
lemma rootHomGL3_x (r : Fin 6) (i j : Fin 3) :
    rootHomGL3 k r (x i j) = elementary (pos r) Polynomial.X i j := by
  rw [rootHomGL3, liftGL3_x]

/-- The point `rootPoint u y` takes on a function `h` the value at `y` of the polynomial `u h`. -/
lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R] (u : GL3 k →ₐ[k] Polynomial k)
    (y : R) (h : GL3 k) : (rootPoint u y).val.ofConv h = Polynomial.aeval y (u h) := rfl

/-- The point of the diagonal torus of `GL₃` given by `t` takes on a function `h` the image of
`torusAlgHom k h` under the algebra map that `t` induces on the group algebra. -/
lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative XG →* R)
    (h : GL3 k) : (torusPoint (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv h =
      AddMonoidAlgebra.lift k R XG t (torusAlgHom k h) := rfl

/-- The entries of a point of a root subgroup of `GL₃`. -/
lemma rootPoint_rootHomGL3_x {R : Type*} [CommRing R] [Algebra k R] (r : Fin 6) (y : R)
    (i j : Fin 3) :
    (rootPoint (rootHomGL3 k r) y).val.ofConv (x i j) = elementary (pos r) y i j := by
  rw [rootPoint_val, rootHomGL3_x]
  unfold elementary
  split_ifs <;> simp

/-- The entries of a point of the diagonal torus of `GL₃`. -/
lemma torusPoint_torusGL3_x {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative XG →* R)
    (i j : Fin 3) :
    (torusPoint (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv (x i j) =
      if i = j then t (Multiplicative.ofAdd (e i)) else 0 := by
  rw [torusPoint_val, torusAlgHom_x]
  unfold torusMatrix
  split_ifs <;> simp [AddMonoidAlgebra.lift_single]

/-- The pairing of the `r`-th coroot of `gl3` with a character `χ` is the sum of the products of the
three coordinates of `χ` and of `gl3Root r`. -/
lemma gl3_coroot' (r : Fin 6) (χ : XG) :
    gl3.coroot' r χ = χ.1 * (gl3Root r).1 + χ.2.1 * (gl3Root r).2.1 +
      χ.2.2 * (gl3Root r).2.2 := rfl

end HopfAlgebra.GLThree
