/-
The torus algebra of bordered Heegaard Floer homology.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The torus algebra

The algebra that bordered Floer homology attaches to a parametrised torus is the part with one
moving strand of the algebra of the pointed matched circle of the torus.  A diagram with one
strand from the point `i` to the point `j ≥ i` of the four points is a matrix unit `Eᵢⱼ`, so this
algebra consists of the upper triangular `4 × 4` matrices over the field with two elements whose
diagonal takes equal values at matched points.  It has a basis of two idempotents and six Reeb
elements, named by runs of consecutive digits among `1, 2, 3`: the run from `i + 1` to `j` is
`Eᵢⱼ`.

## Main definitions

* `BorderedFloer.torusSubalgebra`: the algebra, as a subalgebra of the matrices.
* `BorderedFloer.TorusAlgebra`: its short name.
* `BorderedFloer.TorusAlgebra.ι`: the two idempotents.
* `BorderedFloer.TorusAlgebra.ρ`: the Reeb element of a run of digits.
-/

namespace BorderedFloer

/-- The torus algebra `A` over `F₂`: the algebra with basis `ι₀, ι₁, ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃`,
here the matrices `E₀₀ + E₂₂, E₁₁ + E₃₃, E₀₁, E₁₂, E₂₃, E₀₂, E₁₃, E₀₃`.  The idempotents are
orthogonal with sum one, `ρ₁` and `ρ₃` go from `ι₀` to `ι₁` and `ρ₂` from `ι₁` to `ι₀`, and the
only products of two Reeb elements that do not vanish are `ρ₁ρ₂ = ρ₁₂`, `ρ₂ρ₃ = ρ₂₃` and
`ρ₁ρ₂₃ = ρ₁₂ρ₃ = ρ₁₂₃`.

See more: lot-bordered-heegaard-floer p.128 ; hrw-bordered-floer-homology p.11
Convention: A(T, 0), with zero differential, as matrices: a diagram with one strand from point i to point j of 0,…,3 is the matrix unit E_ij, matched points are 0,2 and 1,3, so ι₀ = E₀₀+E₂₂, ι₁ = E₁₁+E₃₃ and the Reeb elements are the E_ij with i < j; the field is ZMod 2. -/
def torusSubalgebra : Subalgebra (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := {M | (∀ i j, j < i → M i j = 0) ∧ M 0 0 = M 2 2 ∧ M 1 1 = M 3 3}
  mul_mem' {M N} hM hN := by
    refine ⟨fun i j hij => ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k i with h | h
      · rw [hM.1 i k h, zero_mul]
      · rw [hN.1 k j (lt_of_lt_of_le hij h), mul_zero]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, hM.1, hN.1, hM.2.1, hN.2.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, hM.1, hN.1, hM.2.2, hN.2.2]
  add_mem' {M N} hM hN :=
    ⟨fun i j hij => by simp [hM.1 i j hij, hN.1 i j hij],
      congrArg₂ (· + ·) hM.2.1 hN.2.1, congrArg₂ (· + ·) hM.2.2 hN.2.2⟩
  algebraMap_mem' c :=
    ⟨fun i j hij => by simp [Matrix.algebraMap_matrix_apply, hij.ne'], by
      simp [Matrix.algebraMap_matrix_apply], by simp [Matrix.algebraMap_matrix_apply]⟩

/-- The algebra `A` of the parametrised torus: the `F₂`-subalgebra `torusSubalgebra` of the
matrices, with product and unit.  In a place where a type is expected it stands for its elements.

See more: lot-bordered-heegaard-floer p.128 ; hrw-bordered-floer-homology p.11
Convention: the short name of `torusSubalgebra`, equal to it by definition. -/
abbrev TorusAlgebra : Subalgebra (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  torusSubalgebra

namespace TorusAlgebra

instance : DecidableEq TorusAlgebra := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- The coefficient of `ι₀`. -/
def e₀ (a : TorusAlgebra) : ZMod 2 := a.1 0 0

/-- The coefficient of `ι₁`. -/
def e₁ (a : TorusAlgebra) : ZMod 2 := a.1 1 1

/-- The coefficient of `ρ₁`. -/
def r₁ (a : TorusAlgebra) : ZMod 2 := a.1 0 1

/-- The coefficient of `ρ₂`. -/
def r₂ (a : TorusAlgebra) : ZMod 2 := a.1 1 2

/-- The coefficient of `ρ₃`. -/
def r₃ (a : TorusAlgebra) : ZMod 2 := a.1 2 3

/-- The coefficient of `ρ₁₂`. -/
def r₁₂ (a : TorusAlgebra) : ZMod 2 := a.1 0 2

/-- The coefficient of `ρ₂₃`. -/
def r₂₃ (a : TorusAlgebra) : ZMod 2 := a.1 1 3

/-- The coefficient of `ρ₁₂₃`. -/
def r₁₂₃ (a : TorusAlgebra) : ZMod 2 := a.1 0 3

/-- The element with given coefficients at `ι₀, ι₁, ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃`. -/
def ofCoeffs (x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : ZMod 2) : TorusAlgebra :=
  ⟨!![x₀, y₁, y₁₂, y₁₂₃; 0, x₁, y₂, y₂₃; 0, 0, x₀, y₃; 0, 0, 0, x₁],
    fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | simp at hij, rfl, rfl⟩

section Coefficients

variable (x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : ZMod 2)

@[simp] theorem e₀_ofCoeffs : e₀ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = x₀ := rfl

@[simp] theorem e₁_ofCoeffs : e₁ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = x₁ := rfl

@[simp] theorem r₁_ofCoeffs : r₁ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₁ := rfl

@[simp] theorem r₂_ofCoeffs : r₂ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₂ := rfl

@[simp] theorem r₃_ofCoeffs : r₃ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₃ := rfl

@[simp] theorem r₁₂_ofCoeffs : r₁₂ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₁₂ := rfl

@[simp] theorem r₂₃_ofCoeffs : r₂₃ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₂₃ := rfl

@[simp] theorem r₁₂₃_ofCoeffs : r₁₂₃ (ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃) = y₁₂₃ := rfl

end Coefficients

/-- Every element is given by its coefficients. -/
theorem ofCoeffs_coeff (a : TorusAlgebra) :
    ofCoeffs (e₀ a) (e₁ a) (r₁ a) (r₂ a) (r₃ a) (r₁₂ a) (r₂₃ a) (r₁₂₃ a) = a :=
  Subtype.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact a.2.2.1 | exact a.2.2.2 | exact (a.2.1 _ _ (by decide)).symm

@[ext]
theorem ext {a b : TorusAlgebra} (h₀ : e₀ a = e₀ b) (h₁ : e₁ a = e₁ b) (k₁ : r₁ a = r₁ b)
    (k₂ : r₂ a = r₂ b) (k₃ : r₃ a = r₃ b) (k₁₂ : r₁₂ a = r₁₂ b) (k₂₃ : r₂₃ a = r₂₃ b)
    (k₁₂₃ : r₁₂₃ a = r₁₂₃ b) : a = b := by
  rw [← ofCoeffs_coeff a, ← ofCoeffs_coeff b, h₀, h₁, k₁, k₂, k₃, k₁₂, k₂₃, k₁₂₃]

theorem add_def (a b : TorusAlgebra) :
    a + b = ofCoeffs (e₀ a + e₀ b) (e₁ a + e₁ b) (r₁ a + r₁ b) (r₂ a + r₂ b) (r₃ a + r₃ b)
      (r₁₂ a + r₁₂ b) (r₂₃ a + r₂₃ b) (r₁₂₃ a + r₁₂₃ b) := by
  ext <;> rfl

theorem zero_def : (0 : TorusAlgebra) = ofCoeffs 0 0 0 0 0 0 0 0 := by
  ext <;> rfl

theorem one_def : (1 : TorusAlgebra) = ofCoeffs 1 1 0 0 0 0 0 0 := by
  ext <;> rfl

theorem mul_def (a b : TorusAlgebra) :
    a * b = ofCoeffs (e₀ a * e₀ b) (e₁ a * e₁ b) (e₀ a * r₁ b + r₁ a * e₁ b)
      (e₁ a * r₂ b + r₂ a * e₀ b) (e₀ a * r₃ b + r₃ a * e₁ b)
      (e₀ a * r₁₂ b + r₁₂ a * e₀ b + r₁ a * r₂ b) (e₁ a * r₂₃ b + r₂₃ a * e₁ b + r₂ a * r₃ b)
      (e₀ a * r₁₂₃ b + r₁₂₃ a * e₁ b + r₁ a * r₂₃ b + r₁₂ a * r₃ b) := by
  have h : ∀ i j, (a * b).1 i j = ∑ k, a.1 i k * b.1 k j := fun i j => Matrix.mul_apply
  ext <;> simp only [e₀_ofCoeffs, e₁_ofCoeffs, r₁_ofCoeffs, r₂_ofCoeffs, r₃_ofCoeffs,
    r₁₂_ofCoeffs, r₂₃_ofCoeffs, r₁₂₃_ofCoeffs] <;>
    simp [e₀, e₁, r₁, r₂, r₃, r₁₂, r₂₃, r₁₂₃, h, Fin.sum_univ_four, a.2.1, b.2.1, a.2.2.1, a.2.2.2,
      b.2.2.1, b.2.2.2] <;> ring

/-- The idempotent `ι₀` or `ι₁`.

See more: lot-bordered-heegaard-floer p.128
Convention: indexed by `ZMod 2`. -/
def ι (i : ZMod 2) : TorusAlgebra :=
  if i = 0 then ofCoeffs 1 0 0 0 0 0 0 0 else ofCoeffs 0 1 0 0 0 0 0 0

/-- The element of the torus algebra named by a set of labels: the unit for the empty set and
`ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃` at the six nonempty runs of consecutive labels among `1, 2, 3`.

See more: lot-bordered-heegaard-floer p.128
See more: hrw-bordered-floer-homology p.13
Convention: labels are the elements of `ZMod 4`, the label `0` being that of the base point; `ρ ∅ = ι₀ + ι₁`, the unit, as on p.13; a nonempty set that is no such run is sent to zero. -/
def ρ (S : Finset (ZMod 4)) : TorusAlgebra :=
  if S = ∅ then ofCoeffs 1 1 0 0 0 0 0 0
  else
    ofCoeffs 0 0 (if S = {1} then 1 else 0) (if S = {2} then 1 else 0) (if S = {3} then 1 else 0)
      (if S = {1, 2} then 1 else 0) (if S = {2, 3} then 1 else 0)
      (if S = {1, 2, 3} then 1 else 0)

end TorusAlgebra

end BorderedFloer
