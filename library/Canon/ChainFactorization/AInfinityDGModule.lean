/-
A-infinity modules over differential graded algebras.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# A∞ modules over differential graded algebras

A left A∞ module over a differential graded algebra `A` on a chain complex `B` consists of
operations with any number of inputs from `A` and one from `B`.  The one without inputs from `A` is
the differential of `B`, the one with a single input is the action, and the next is a homotopy
between the two ways of acting with two inputs; all of them satisfy one family of relations.

## Main definitions

* `ChainFactorization.AInfinityModule A B`: A∞ module structures on `B` over `A`.
-/

open CategoryTheory MonoidalCategory DirectSum

universe u

noncomputable section

namespace ChainFactorization

variable {R : Type u} [CommRing R]

/-- The graded module of a chain complex. -/
abbrev totalModule (X : ChainComplex (ModuleCat.{u} R) ℕ) : Type u := DirectSum ℕ fun p => X.X p

/-- The differential on the graded module of a chain complex. -/
def totalD (X : ChainComplex (ModuleCat.{u} R) ℕ) : totalModule X →ₗ[R] totalModule X :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.lof R ℕ (fun p => X.X p) (p - 1) ∘ₗ (X.d p (p - 1)).hom

/-- The product of a differential graded algebra on its graded module. -/
def totalMul (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)) :
    totalModule A.X →ₗ[R] totalModule A.X →ₗ[R] totalModule A.X :=
  DirectSum.toModule R ℕ _ fun p => LinearMap.flip (DirectSum.toModule R ℕ _ fun q =>
    LinearMap.flip ((TensorProduct.mk R (A.X.X p) (A.X.X q)).compr₂
      (DirectSum.lof R ℕ (fun n => A.X.X n) (p + q) ∘ₗ ((MonObj.mul (X := A.X)).f (p + q)).hom ∘ₗ
        (HomologicalComplex.ιTensorObj A.X A.X p q (p + q) rfl).hom)))

/-- A **left A∞ module** structure over a differential graded algebra `A` on a chain complex `B`:
operations `m_{j+1}` that take `j` elements of `A` and one element of `B`, raise the degree by
`j - 1`, have the differential of `B` as `m_1`, and satisfy, for every number of inputs, the
relation whose first instance says that `m_2` is a chain map and whose second that `m_3` is a
homotopy between the two ways of acting with a product.

See more: morrison-walker-blob-complex p.40
See more: standard textbooks
Convention: homological grading in non-negative degrees; Stasheff's signs `(-1)^(r + s t)` for the term that has `r` inputs before and `t` after an inner operation with `s` inputs, with the Koszul sign of moving that operation past the first `r` inputs; no unit condition is imposed. -/
structure AInfinityModule (A : Mon (ChainComplex (ModuleCat.{u} R) ℕ))
    (B : ChainComplex (ModuleCat.{u} R) ℕ) where
  /-- `op j` is the operation with `j` inputs from the algebra. -/
  op : ∀ j : ℕ,
    MultilinearMap R (fun _ : Fin j => DirectSum ℕ fun p => A.X.X p)
      ((DirectSum ℕ fun p => B.X p) →ₗ[R] DirectSum ℕ fun p => B.X p)
  /-- The operation with `j` inputs raises the degree by `j - 1`. -/
  degree : ∀ (j : ℕ) (p : Fin j → ℕ) (x : ∀ i, A.X.X (p i)) (b : ℕ) (y : B.X b),
    op j (fun i => DirectSum.lof R ℕ (fun n => A.X.X n) (p i) (x i))
        (DirectSum.lof R ℕ (fun n => B.X n) b y) ∈
      LinearMap.range (DirectSum.lof R ℕ (fun n => B.X n) (∑ i, p i + b + j - 1))
  /-- Without inputs from the algebra the operation is the differential. -/
  op_zero : op 0 Fin.elim0 = totalD B
  /-- The A∞ relation on `j + 1` inputs from the algebra of degrees `p` and one from the module. -/
  relation : ∀ (j : ℕ) (p : Fin (j + 1) → ℕ) (a : Fin (j + 1) → DirectSum ℕ fun q => A.X.X q)
    (_ : ∀ i, a i ∈ LinearMap.range (DirectSum.lof R ℕ (fun n => A.X.X n) (p i)))
    (y : DirectSum ℕ fun q => B.X q),
    (∑ r : Fin (j + 2),
        (-1 : R) ^ ((r : ℕ) + (j + 2 - r) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => (i : ℕ) < r), p i) •
          op r (fun i => a (i.castLE (Nat.le_of_lt_succ r.isLt)))
            (op (j + 1 - r)
              (fun i => a ⟨r + i, by have h1 := i.isLt; have h2 := r.isLt; omega⟩) y)) +
      (-1 : R) ^ (j + 1) • (∑ i : Fin (j + 1),
        (-1 : R) ^ (∑ l ∈ Finset.univ.filter (· < i), p l) •
          op (j + 1) (Function.update a i (totalD A.X (a i))) y) +
      (∑ i : Fin j, (-1 : R) ^ (i : ℕ) •
        op j (Fin.contractNth i.castSucc (totalMul A · ·) a) y) = 0

end ChainFactorization
