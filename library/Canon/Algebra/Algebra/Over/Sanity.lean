import Canon.Algebra.Algebra.Over
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for algebras over a not necessarily commutative algebra

* Examples of `AlgebraOver k A`: `A` itself, the polynomial algebra `A[X]`, the matrix algebras
  over `A`, and any `k`-algebra that receives a morphism from `A`; for `A` the `2 × 2` matrices
  the image of `A` is not central.
* The structure morphism is compatible with the scalars of `k`, its range is a subalgebra
  containing them, and over `A = k` it is the only possible one.
* Non-examples: the rational numbers carry no algebra structure over the `2 × 2` rational
  matrices, and complex conjugation does not make `ℂ` an algebra over `ℂ`.
* For commutative `A` and central image this is Mathlib's `Algebra A B`, and in general the
  `A`-algebras are the objects of the category of `k`-algebras under `A`.
-/

namespace AlgebraOver

universe u v w

section General

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]

theorem structureMorphism_algebraMap (X : AlgebraOver k A) (r : k) :
    X.structureMorphism (algebraMap k A r) = algebraMap k X.carrier r :=
  X.structureMorphism.commutes r

theorem algebraMap_mem_range_structureMorphism (X : AlgebraOver k A) (r : k) :
    algebraMap k X.carrier r ∈ AlgHom.range X.structureMorphism :=
  ⟨algebraMap k A r, X.structureMorphism.commutes r⟩

theorem structureMorphism_comp_ofId (X : AlgebraOver k A) :
    AlgHom.comp X.structureMorphism (Algebra.ofId k A) = Algebra.ofId k X.carrier :=
  Subsingleton.elim _ _

theorem structureMorphism_eq_ofId (X : AlgebraOver k k) :
    X.structureMorphism = Algebra.ofId k X.carrier :=
  Subsingleton.elim _ _

/-- The `A`-algebra given by a `k`-algebra `B` and a morphism of `k`-algebras `A → B`. -/
def ofAlgHom {B : Type w} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) : AlgebraOver.{u, v, w} k A :=
  ⟨B, φ⟩

variable (k A)

/-- The algebra `A` as an algebra over itself, through the identity. -/
def self : AlgebraOver.{u, v, v} k A :=
  ofAlgHom (AlgHom.id k A)

/-- The polynomial algebra `A[X]` as an algebra over `A`, through the constant polynomials. -/
noncomputable def polynomial : AlgebraOver.{u, v, v} k A :=
  ofAlgHom (Polynomial.CAlgHom : A →ₐ[k] Polynomial A)

/-- The algebra of `n × n` matrices over `A` as an algebra over `A`, through the scalar
matrices. -/
def matrix (n : Type) [Fintype n] [DecidableEq n] : AlgebraOver.{u, v, v} k A :=
  ofAlgHom (Matrix.scalarAlgHom n k : A →ₐ[k] Matrix n n A)

variable {k A}

theorem self_structureMorphism_apply (a : A) : (self k A).structureMorphism a = a :=
  rfl

theorem polynomial_structureMorphism_apply (a : A) :
    (polynomial k A).structureMorphism a = Polynomial.C a :=
  rfl

theorem polynomial_structureMorphism_injective :
    Function.Injective (polynomial k A).structureMorphism :=
  Polynomial.C_injective

theorem matrix_structureMorphism_apply (n : Type) [Fintype n] [DecidableEq n] (a : A) (i j : n) :
    (matrix k A n).structureMorphism a i j = if i = j then a else 0 := by
  change Matrix.scalar n a i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]

end General

section Examples

open Matrix

theorem exists_structureMorphism_mul_ne :
    ∃ (a : Matrix (Fin 2) (Fin 2) ℚ) (x : (self ℚ (Matrix (Fin 2) (Fin 2) ℚ)).carrier),
      (self ℚ (Matrix (Fin 2) (Fin 2) ℚ)).structureMorphism a * x ≠
        x * (self ℚ (Matrix (Fin 2) (Fin 2) ℚ)).structureMorphism a := by
  refine ⟨!![0, 1; 0, 0], (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ), fun h => ?_⟩
  have h00 : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 =
      (!![0, 0; 1, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 :=
    congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem not_exists_algEquiv_rat :
    ¬ ∃ X : AlgebraOver ℚ (Matrix (Fin 2) (Fin 2) ℚ), Nonempty (X.carrier ≃ₐ[ℚ] ℚ) := by
  rintro ⟨X, ⟨e⟩⟩
  -- a morphism to a commutative algebra identifies the two diagonal idempotents
  let φ : Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] ℚ := e.toAlgHom.comp X.structureMorphism
  have h1 : φ !![1, 0; 0, 0] = φ !![0, 0; 0, 1] := by
    have e1 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 0, 0] * !![0, 0; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e2 : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e1, e2, map_mul, map_mul, mul_comm]
  have h2 : φ !![1, 0; 0, 0] * φ !![0, 0; 0, 1] = 0 := by
    rw [← map_mul]
    have : (!![1, 0; 0, 0] * !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, map_zero]
  have h3 : φ !![1, 0; 0, 0] + φ !![0, 0; 0, 1] = 1 := by
    rw [← map_add]
    have : (!![1, 0; 0, 0] + !![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, map_one]
  rw [← h1] at h2 h3
  have h4 : φ !![1, 0; 0, 0] = 0 := by simpa using h2
  rw [h4] at h3
  norm_num at h3

theorem not_exists_structureMorphism_eq_conj :
    ¬ ∃ (X : AlgebraOver ℂ ℂ) (e : X.carrier ≃ₐ[ℂ] ℂ),
      ∀ z, e (X.structureMorphism z) = starRingEnd ℂ z := by
  rintro ⟨X, e, h⟩
  have h1 := h Complex.I
  have h2 : e (X.structureMorphism Complex.I) = Complex.I := by
    have := (e.toAlgHom.comp X.structureMorphism).commutes Complex.I
    simpa using this
  rw [h2, Complex.conj_I] at h1
  have := congrArg Complex.im h1
  norm_num at this

end Examples

section Mathlib

variable {k : Type u} [CommRing k]

/-- An algebra in the sense of Mathlib over a commutative `k`-algebra `A`, in a tower over `k`,
as an algebra over `A`. -/
def ofAlgebra (A : Type v) (B : Type w) [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] : AlgebraOver.{u, v, w} k A :=
  ofAlgHom (IsScalarTower.toAlgHom k A B)

theorem ofAlgebra_structureMorphism_apply (A : Type v) (B : Type w) [CommRing A] [Algebra k A]
    [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (a : A) :
    (ofAlgebra (k := k) A B).structureMorphism a = algebraMap A B a :=
  rfl

theorem exists_algebra_of_central {A : Type v} [CommRing A] [Algebra k A] (X : AlgebraOver k A)
    (h : ∀ a b, X.structureMorphism a * b = b * X.structureMorphism a) :
    ∃ inst : Algebra A X.carrier, ∀ a, @algebraMap A X.carrier _ _ inst a = X.structureMorphism a :=
  ⟨X.structureMorphism.toRingHom.toAlgebra' h, fun _ => rfl⟩

open CategoryTheory

variable {A : Type v} [Ring A] [Algebra k A]

/-- The object of the category of `k`-algebras under `A` given by an `A`-algebra. -/
def toUnder (X : AlgebraOver.{u, v, v} k A) : Under (AlgCat.of k A) :=
  Under.mk (AlgCat.ofHom X.structureMorphism)

/-- The `A`-algebra given by an object of the category of `k`-algebras under `A`. -/
def ofUnder (Y : Under (AlgCat.of k A)) : AlgebraOver.{u, v, v} k A :=
  ⟨Y.right, Y.hom.hom⟩

theorem ofUnder_toUnder (X : AlgebraOver.{u, v, v} k A) : ofUnder (toUnder X) = X :=
  rfl

theorem toUnder_ofUnder (Y : Under (AlgCat.of k A)) : toUnder (ofUnder Y) = Y :=
  rfl

end Mathlib

end AlgebraOver
