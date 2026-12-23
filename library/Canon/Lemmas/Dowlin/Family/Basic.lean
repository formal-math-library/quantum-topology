/-
Families of matrix factorisations over the choices at finitely many blocks, and their resolution.
-/
import Canon.Lemmas.Dowlin.Interpolation
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Families of matrix factorisations

A `Dowlin.Family` over `m` blocks gives for every choice `Fin m → Bool` a square matrix over
polynomials in one variable per block, with square a scalar affine in each variable, and for each
block a diagonal matrix intertwining the two choices at the value zero of its variable.
Interpolation at a block `j` gives a map between the two choices, and `Dowlin.Family.res` puts
the three matrices into a family in the other blocks, on three copies of the index type.

## Main declarations

* `Dowlin.Family`, `Dowlin.Family.evalMat`, `Dowlin.Family.edgeMap`.
* `Dowlin.Family.evalMat_mul_edgeMap`: the map between the two choices is a chain map.
* `Dowlin.Family.res`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

/-- A family of matrix factorisations over the choices at `m` blocks: `mat c` squares to
`omega + ∑ j, X j * slope j (c j)`, and `gauge j` intertwines the two choices at the block `j`
at `X j = 0`. -/
structure Family (R : Type*) [CommRing R] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The matrices, rows indexed by the source. -/
  mat : (Fin m → Bool) → Matrix ι ι (MvPolynomial (Fin m) R)
  /-- The square at the value zero of all variables. -/
  omega : R
  /-- The coefficient of a variable in the square. -/
  slope : Fin m → Bool → R
  /-- The diagonal intertwiners. -/
  gauge : Fin m → ι → R
  sq : ∀ c, mat c * mat c = (C omega + ∑ j, X j * C (slope j (c j))) • 1
  intertwine : ∀ c j, diagonal (fun x => C (gauge j x)) *
      (mat (update c j true)).map (substVar j 0) =
    (mat (update c j false)).map (substVar j 0) * diagonal (fun x => C (gauge j x))

/-- An algebra map applied to a scalar matrix. -/
theorem map_smul_one {A : Type*} [CommRing A] {R : Type*} [CommRing R] [Algebra R A] {ι : Type*}
    [DecidableEq ι] (f : A →ₐ[R] A) (a : A) :
    (a • (1 : Matrix ι ι A)).map f = f a • (1 : Matrix ι ι A) := by
  refine Matrix.ext fun x y => ?_
  by_cases h : x = y <;> simp [h]

/-- An algebra map applied to a scalar multiple of a matrix. -/
theorem map_smul_matrix {A : Type*} [CommRing A] {R : Type*} [CommRing R] [Algebra R A]
    {ι : Type*} (f : A →ₐ[R] A) (a : A) (M : Matrix ι ι A) :
    (a • M).map f = f a • M.map f := by
  refine Matrix.ext fun x y => ?_
  simp

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (j : Fin m) (c : Fin m → Bool)

/-- The square with the variable of the block `j` left out. -/
noncomputable def potentialExcept : MvPolynomial (Fin m) R :=
  C F.omega + ∑ i ∈ Finset.univ.erase j, X i * C (F.slope i (c i))

/-- The square splits off the variable of one block. -/
theorem sq_eq_potentialExcept (b : Bool) :
    F.mat (update c j b) * F.mat (update c j b) =
      (F.potentialExcept j c + X j * C (F.slope j b)) • 1 := by
  rw [F.sq, potentialExcept, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self]
  congr 1
  rw [Finset.sum_congr rfl (g := fun i => X i * C (F.slope i (c i))) fun i hi => by
    rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

/-- The value at the block `j` of the choice `b`, at the point where the interpolation map meets
it. -/
noncomputable def evalMat (b : Bool) : Matrix ι ι (MvPolynomial (Fin m) R) :=
  (F.mat (update c j b)).map (substVar j (C (κ * F.slope j (!b))))

/-- The divided difference at the block `j`, evaluated at the same point. -/
noncomputable def evalDiff (b : Bool) : Matrix ι ι (MvPolynomial (Fin m) R) :=
  (F.mat (update c j b)).map fun p => substVar j (C (κ * F.slope j (!b))) (divDiff j p)

/-- The value at zero. -/
noncomputable def zeroMat (b : Bool) : Matrix ι ι (MvPolynomial (Fin m) R) :=
  (F.mat (update c j b)).map (substVar j 0)

/-- The map between the two choices at the block `j`. -/
noncomputable def edgeMap : Matrix ι ι (MvPolynomial (Fin m) R) :=
  diagonal (fun x => C (F.gauge j x)) + (C κ : MvPolynomial (Fin m) R) •
    (F.evalDiff κ j c false * diagonal (fun x => C (F.gauge j x)) * F.evalDiff κ j c true)

/-- The evaluated matrix is the value at zero plus a multiple of the divided difference. -/
theorem evalMat_eq (b : Bool) : F.evalMat κ j c b =
    F.zeroMat j c b + ((C κ * C (F.slope j (!b)) : MvPolynomial (Fin m) R)) • F.evalDiff κ j c b := by
  refine Matrix.ext fun x y => ?_
  have h := congrArg (substVar j (C (κ * F.slope j (!b))))
    (X_mul_divDiff j (F.mat (update c j b) x y))
  have h0 := substVar_substVar_self j (C (κ * F.slope j (!b))) 0 (F.mat (update c j b) x y)
  simp only [map_zero] at h0
  rw [map_mul, substVar_X_self, map_sub, h0] at h
  simp only [evalMat, zeroMat, evalDiff, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, ← C_mul, h]
  ring

/-- The substitution at the block `j` fixes the rest of the square. -/
theorem substVar_potentialExcept (x : MvPolynomial (Fin m) R) :
    substVar j x (F.potentialExcept j c) = F.potentialExcept j c := by
  simp only [potentialExcept, map_add, map_sum, map_mul, substVar_C]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [substVar_X_of_ne (Finset.ne_of_mem_erase hi)]

/-- The value at zero squares to the rest of the square. -/
theorem zeroMat_mul_self (b : Bool) :
    F.zeroMat j c b * F.zeroMat j c b = F.potentialExcept j c • 1 := by
  rw [zeroMat, ← Matrix.map_mul, F.sq_eq_potentialExcept, map_smul_one, map_add, map_mul,
    substVar_X_self, zero_mul, add_zero, F.substVar_potentialExcept]

/-- The linear part of the square. -/
theorem zeroMat_mul_evalDiff_add (b : Bool) :
    F.zeroMat j c b * F.evalDiff κ j c b + F.evalDiff κ j c b * F.zeroMat j c b +
        ((C κ * C (F.slope j (!b)) : MvPolynomial (Fin m) R)) • (F.evalDiff κ j c b * F.evalDiff κ j c b) =
      (C (F.slope j b) : MvPolynomial (Fin m) R) • 1 := by
  set M := F.mat (update c j b) with hM
  set D := F.zeroMat j c b with hD
  set K : Matrix ι ι (MvPolynomial (Fin m) R) := M.map (divDiff j) with hK
  have h1 : M = D + (X j : MvPolynomial (Fin m) R) • K := by
    refine Matrix.ext fun x y => ?_
    simp only [hD, zeroMat, hK, ← hM, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, X_mul_divDiff, add_sub_cancel]
  have key : D * K + K * D + (X j : MvPolynomial (Fin m) R) • (K * K) =
      (C (F.slope j b) : MvPolynomial (Fin m) R) • 1 := by
    have h2 := F.sq_eq_potentialExcept j c b
    rw [← hM, h1] at h2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hD,
      F.zeroMat_mul_self j c b, add_smul] at h2
    rw [← hD] at h2
    refine Matrix.ext fun x y => eq_of_X_mul_eq (j := j) ?_
    have h3 := congrFun (congrFun h2 x) y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h3 ⊢
    linear_combination h3
  have hz : D.map (substVar j (C (κ * F.slope j (!b)))) = D := by
    refine Matrix.ext fun x y => ?_
    have := substVar_substVar_self j (C (κ * F.slope j (!b))) 0 (M x y)
    simpa [hD, zeroMat, ← hM] using this
  have hk : K.map (substVar j (C (κ * F.slope j (!b)))) = F.evalDiff κ j c b := by
    refine Matrix.ext fun x y => ?_
    simp [hK, evalDiff, hM]
  have h3 := congrArg (fun A : Matrix ι ι (MvPolynomial (Fin m) R) =>
    A.map (substVar j (C (κ * F.slope j (!b))))) key
  simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, map_smul_matrix,
    Matrix.map_one _ (map_zero _) (map_one _), hz, hk, substVar_X_self, substVar_C] at h3
  rw [C_mul] at h3
  exact h3

/-- **The map between the two choices is a chain map.** -/
theorem evalMat_mul_edgeMap :
    F.evalMat κ j c false * F.edgeMap κ j c = F.edgeMap κ j c * F.evalMat κ j c true := by
  rw [F.evalMat_eq, F.evalMat_eq, edgeMap]
  exact interpolation (F.zeroMat_mul_evalDiff_add κ j c false)
    (F.zeroMat_mul_evalDiff_add κ j c true) (F.intertwine c j)

/-- The square of the evaluated matrices, the same for the two choices. -/
theorem evalMat_mul_self (b : Bool) : F.evalMat κ j c b * F.evalMat κ j c b =
    (F.potentialExcept j c + C (κ * F.slope j true * F.slope j false)) • 1 := by
  rw [evalMat, ← Matrix.map_mul, F.sq_eq_potentialExcept, map_smul_one, map_add,
    F.substVar_potentialExcept, map_mul (substVar j _), substVar_X_self, substVar_C, ← C_mul]
  cases b
  · rfl
  · rw [Bool.not_true, mul_right_comm]

end Family

end Dowlin
