import Canon.Algebra.Algebra.UnitalStructure
import Canon.Algebra.Algebra.OverField
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `UnitalAlgebraStructure`

* The laws on elements: `(a b) c = a (b c)`, `η(c) a = c a = a η(c)`; `η 1` is a two-sided unit,
  `η c = c • η 1`, and the unit map is determined by the multiplication.
* Comparison with Mathlib: a ring with an `Algebra k` instance gives such a structure, a
  structure gives a ring with an `Algebra k` instance, and the two passages are mutually
  inverse.
* Comparison with monoid objects: a structure on `A` is the same as a monoid object structure
  on `A` in the monoidal category of `k`-vector spaces.
* Comparison with `AlgebraOverField`, the form by a bilinear multiplication `A × A → A` with an
  identity element: the two forms correspond one to one, by `a b = μ (a ⊗ b)`.
* Examples: the field itself, polynomials (an infinite-dimensional algebra), square matrices (a
  non-commutative algebra).
* Non-examples: the zero multiplication (no unit), the products `a · b = b₁ a` and
  `a · b = a₁ b` on the plane (associative, with a unit on one side only), the Jordan product
  `(a b + b a) / 2` of matrices (unital and not associative).
-/

namespace UnitalAlgebraStructure

open scoped TensorProduct

section Laws

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A]
  (S : UnitalAlgebraStructure k A)

/-- Associativity on elements: `(a b) c = a (b c)`. -/
theorem μ_μ_tmul (a b c : A) : S.μ (S.μ (a ⊗ₜ b) ⊗ₜ c) = S.μ (a ⊗ₜ S.μ (b ⊗ₜ c)) :=
  LinearMap.congr_fun S.assoc ((a ⊗ₜ b) ⊗ₜ c)

/-- The left unit law on elements: `η(c) a = c a`. -/
theorem μ_η_tmul (c : k) (a : A) : S.μ (S.η c ⊗ₜ a) = c • a :=
  LinearMap.congr_fun S.unit_left (c ⊗ₜ a)

/-- The right unit law on elements: `a η(c) = c a`. -/
theorem μ_tmul_η (a : A) (c : k) : S.μ (a ⊗ₜ S.η c) = c • a :=
  LinearMap.congr_fun S.unit_right (a ⊗ₜ c)

/-- `η 1` is a left unit. -/
theorem μ_one_tmul (a : A) : S.μ (S.η 1 ⊗ₜ a) = a := by
  rw [μ_η_tmul, one_smul]

/-- `η 1` is a right unit. -/
theorem μ_tmul_one (a : A) : S.μ (a ⊗ₜ S.η 1) = a := by
  rw [μ_tmul_η, one_smul]

/-- The unit map is `c ↦ c • η 1`. -/
theorem η_apply (c : k) : S.η c = c • S.η 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The unit map is determined by the multiplication: a multiplication has at most one unit. -/
theorem η_eq_of_μ_eq {S T : UnitalAlgebraStructure k A} (h : S.μ = T.μ) : S.η = T.η := by
  have h1 := T.μ_tmul_one (S.η 1)
  have h2 := S.μ_one_tmul (T.η 1)
  rw [h] at h2
  ext
  exact h1.symm.trans h2

/-- Two structures with the same multiplication are equal. -/
theorem eq_of_μ_eq {S T : UnitalAlgebraStructure k A} (h : S.μ = T.μ) : S = T := by
  have h' := η_eq_of_μ_eq h
  cases S
  cases T
  simp only [mk.injEq]
  exact ⟨h, h'⟩

/-- On a non-zero space the multiplication is not zero. -/
theorem μ_ne_zero [Nontrivial A] : S.μ ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h1 := S.μ_one_tmul a
  rw [h, LinearMap.zero_apply] at h1
  exact ha h1.symm

end Laws

/-! ### Comparison with Mathlib's rings with an `Algebra` instance -/

section Mathlib

variable (k : Type*) [Field k] (A : Type*)

/-- A ring that is an algebra over `k` in Mathlib's sense carries the structure, with
`μ (a ⊗ b) = a * b` and `η c = algebraMap k A c`. -/
def ofAlgebra [Ring A] [Algebra k A] : UnitalAlgebraStructure k A where
  μ := LinearMap.mul' k A
  η := Algebra.linearMap k A
  assoc := TensorProduct.ext_threefold fun a b c => by simp [mul_assoc]
  unit_left := TensorProduct.ext' fun c a => by simp [Algebra.smul_def]
  unit_right := TensorProduct.ext' fun a c => by simp [Algebra.smul_def, Algebra.commutes]

/-- The multiplication of `ofAlgebra` is that of the ring. -/
theorem ofAlgebra_μ_tmul [Ring A] [Algebra k A] (a b : A) :
    (ofAlgebra k A).μ (a ⊗ₜ b) = a * b :=
  LinearMap.mul'_apply

/-- The unit of `ofAlgebra` is the structure map of the algebra. -/
theorem ofAlgebra_η [Ring A] [Algebra k A] (c : k) : (ofAlgebra k A).η c = algebraMap k A c :=
  rfl

variable {k A} [AddCommGroup A] [Module k A]

/-- Conversely a structure makes `A` a ring, with `a * b = μ (a ⊗ b)` and `1 = η 1`. -/
abbrev toRing (S : UnitalAlgebraStructure k A) : Ring A :=
  { (inferInstance : AddCommGroup A) with
    mul := fun a b => S.μ (a ⊗ₜ b)
    one := S.η 1
    mul_assoc := S.μ_μ_tmul
    one_mul := S.μ_one_tmul
    mul_one := S.μ_tmul_one
    left_distrib := fun a b c => by
      change S.μ (a ⊗ₜ (b + c)) = S.μ (a ⊗ₜ b) + S.μ (a ⊗ₜ c)
      rw [TensorProduct.tmul_add, map_add]
    right_distrib := fun a b c => by
      change S.μ ((a + b) ⊗ₜ c) = S.μ (a ⊗ₜ c) + S.μ (b ⊗ₜ c)
      rw [TensorProduct.add_tmul, map_add]
    zero_mul := fun a => by
      change S.μ ((0 : A) ⊗ₜ a) = 0
      rw [TensorProduct.zero_tmul, map_zero]
    mul_zero := fun a => by
      change S.μ (a ⊗ₜ (0 : A)) = 0
      rw [TensorProduct.tmul_zero, map_zero] }

/-- And an algebra over `k` in Mathlib's sense on that ring, with the given scalar
multiplication. -/
abbrev toAlgebra (S : UnitalAlgebraStructure k A) : @Algebra k A _ S.toRing.toSemiring :=
  letI := S.toRing
  Algebra.ofModule
    (fun r a b => by
      change S.μ ((r • a) ⊗ₜ b) = r • S.μ (a ⊗ₜ b)
      rw [← TensorProduct.smul_tmul', map_smul])
    (fun r a b => by
      change S.μ (a ⊗ₜ (r • b)) = r • S.μ (a ⊗ₜ b)
      rw [TensorProduct.tmul_smul, map_smul])

/-- From a structure to a ring with an algebra instance and back: the same structure. -/
theorem ofAlgebra_toAlgebra (S : UnitalAlgebraStructure k A) :
    @ofAlgebra k _ A S.toRing S.toAlgebra = S := by
  let := S.toRing
  let := S.toAlgebra
  refine eq_of_μ_eq (TensorProduct.ext' fun a b => ?_)
  exact LinearMap.mul'_apply

end Mathlib

/-! ### Comparison with monoid objects of the category of vector spaces -/

section MonObj

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {A : Type u} [AddCommGroup A] [Module k A]

/-- A structure makes the vector space `A` a monoid object of the monoidal category of
`k`-vector spaces under the tensor product, with multiplication `μ` and unit `η`. -/
abbrev toMonObj (S : UnitalAlgebraStructure k A) : MonObj (ModuleCat.of k A) where
  one := ModuleCat.ofHom S.η
  mul := ModuleCat.ofHom S.μ
  one_mul := ModuleCat.hom_ext S.unit_left
  mul_one := ModuleCat.hom_ext S.unit_right
  mul_assoc := ModuleCat.hom_ext S.assoc

/-- A monoid object structure on the vector space `A` is such a structure. -/
def ofMonObj (M : MonObj (ModuleCat.of k A)) : UnitalAlgebraStructure k A where
  μ := M.mul.hom
  η := M.one.hom
  assoc := congrArg ModuleCat.Hom.hom M.mul_assoc
  unit_left := congrArg ModuleCat.Hom.hom M.one_mul
  unit_right := congrArg ModuleCat.Hom.hom M.mul_one

/-- From a structure to a monoid object and back: the same structure. -/
theorem ofMonObj_toMonObj (S : UnitalAlgebraStructure k A) : ofMonObj S.toMonObj = S :=
  rfl

/-- From a monoid object to a structure and back: the same multiplication and unit. -/
theorem toMonObj_ofMonObj (M : MonObj (ModuleCat.of k A)) :
    (ofMonObj M).toMonObj.mul = M.mul ∧ (ofMonObj M).toMonObj.one = M.one :=
  ⟨rfl, rfl⟩

end MonObj

/-! ### Comparison with the form by a bilinear multiplication -/

section OverField

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A]

/-- A structure gives an algebra structure in the form of a bilinear multiplication on `A`:
the product of `a` and `b` is `μ (a ⊗ b)`, and `η 1` is an identity element. -/
def toAlgebraOverField (S : UnitalAlgebraStructure k A) : AlgebraOverField k A where
  mul := (TensorProduct.mk k A A).compr₂ S.μ
  mul_assoc := S.μ_μ_tmul
  exists_one := ⟨S.η 1, fun a => ⟨S.μ_one_tmul a, S.μ_tmul_one a⟩⟩

/-- The bilinear multiplication of `toAlgebraOverField` is `(a, b) ↦ μ (a ⊗ b)`. -/
theorem toAlgebraOverField_mul (S : UnitalAlgebraStructure k A) (a b : A) :
    S.toAlgebraOverField.mul a b = S.μ (a ⊗ₜ b) :=
  rfl

/-- Conversely a bilinear associative multiplication with an identity element gives a structure:
`μ` is the linear map on `A ⊗ A` induced by the multiplication, and `η c = c • e` for an
identity element `e` (there is only one). -/
noncomputable def ofAlgebraOverField (B : AlgebraOverField k A) : UnitalAlgebraStructure k A where
  μ := TensorProduct.lift B.mul
  η := LinearMap.toSpanSingleton k A B.exists_one.choose
  assoc := TensorProduct.ext_threefold fun a b c => by simp [B.mul_assoc]
  unit_left := TensorProduct.ext' fun c a => by simp [(B.exists_one.choose_spec a).1]
  unit_right := TensorProduct.ext' fun a c => by simp [(B.exists_one.choose_spec a).2]

/-- The multiplication of `ofAlgebraOverField` is the given one. -/
theorem ofAlgebraOverField_μ_tmul (B : AlgebraOverField k A) (a b : A) :
    (ofAlgebraOverField B).μ (a ⊗ₜ b) = B.mul a b :=
  TensorProduct.lift.tmul a b

/-- The unit of `ofAlgebraOverField` at `1` is the identity element of the multiplication: it is
equal to every identity element. -/
theorem ofAlgebraOverField_η_one (B : AlgebraOverField k A) (e : A)
    (he : ∀ a : A, B.mul e a = a ∧ B.mul a e = a) : (ofAlgebraOverField B).η 1 = e := by
  have h1 := (B.exists_one.choose_spec e).1
  have h2 := (he B.exists_one.choose).2
  change (1 : k) • B.exists_one.choose = e
  rw [one_smul]
  exact h2.symm.trans h1

/-- From a bilinear multiplication to a structure and back: the same multiplication. -/
theorem toAlgebraOverField_ofAlgebraOverField (B : AlgebraOverField k A) :
    (ofAlgebraOverField B).toAlgebraOverField = B := by
  obtain ⟨m, hm, he⟩ := B
  have h : (TensorProduct.mk k A A).compr₂ (TensorProduct.lift m) = m :=
    LinearMap.ext₂ fun a b => TensorProduct.lift.tmul a b
  simp only [toAlgebraOverField, ofAlgebraOverField, h]

/-- From a structure to a bilinear multiplication and back: the same structure. -/
theorem ofAlgebraOverField_toAlgebraOverField (S : UnitalAlgebraStructure k A) :
    ofAlgebraOverField S.toAlgebraOverField = S :=
  eq_of_μ_eq (TensorProduct.ext' fun a b => ofAlgebraOverField_μ_tmul _ a b)

end OverField

/-! ### Examples -/

section Examples

/-- The field itself: the product of `2` and `3` is `6`, and the unit is `1`. -/
theorem ofAlgebra_rat : (ofAlgebra ℚ ℚ).μ ((2 : ℚ) ⊗ₜ (3 : ℚ)) = 6 ∧ (ofAlgebra ℚ ℚ).η 1 = 1 := by
  refine ⟨?_, rfl⟩
  rw [ofAlgebra_μ_tmul]
  norm_num

/-- Polynomials, an algebra of infinite dimension: the product of `X` and `X` is `X ^ 2`. -/
theorem ofAlgebra_polynomial :
    (ofAlgebra ℚ (Polynomial ℚ)).μ ((Polynomial.X : Polynomial ℚ) ⊗ₜ Polynomial.X) =
      Polynomial.X ^ 2 := by
  rw [ofAlgebra_μ_tmul, pow_two]

/-- Square matrices of size two carry an algebra structure with the matrix product. -/
theorem exists_matrix_mul :
    ∃ S : UnitalAlgebraStructure ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, S.μ (a ⊗ₜ b) = a * b :=
  ⟨ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ), fun a b => ofAlgebra_μ_tmul ℚ _ a b⟩

/-- The algebra of square matrices is not commutative: commutativity is no part of the notion. -/
theorem ofAlgebra_matrix_not_comm :
    (ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).μ (!![0, 1; 0, 0] ⊗ₜ !![0, 0; 1, 0]) ≠
      (ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).μ (!![0, 0; 1, 0] ⊗ₜ !![0, 1; 0, 0]) := by
  rw [ofAlgebra_μ_tmul, ofAlgebra_μ_tmul]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Examples

/-! ### Non-examples -/

section NonExamples

/-- The zero multiplication on the line has no unit. -/
theorem not_exists_μ_eq_zero : ¬ ∃ S : UnitalAlgebraStructure ℚ ℚ, S.μ = 0 :=
  fun ⟨S, h⟩ => S.μ_ne_zero h

/-- The product `a · b = b₁ a` on the plane is associative and has the right unit `(1, 0)`;
it has no left unit, so it is no algebra structure. -/
theorem not_exists_fst_smul :
    ¬ ∃ S : UnitalAlgebraStructure ℚ (ℚ × ℚ), ∀ a b : ℚ × ℚ, S.μ (a ⊗ₜ b) = b.1 • a := by
  rintro ⟨S, h⟩
  have h1 := S.μ_one_tmul ((0, 1) : ℚ × ℚ)
  rw [h] at h1
  have h2 := congrArg Prod.snd h1
  simp at h2

/-- The product `a · b = a₁ b` on the plane is associative and has the left unit `(1, 0)`;
it has no right unit, so it is no algebra structure. -/
theorem not_exists_smul_fst :
    ¬ ∃ S : UnitalAlgebraStructure ℚ (ℚ × ℚ), ∀ a b : ℚ × ℚ, S.μ (a ⊗ₜ b) = a.1 • b := by
  rintro ⟨S, h⟩
  have h1 := S.μ_tmul_one ((0, 1) : ℚ × ℚ)
  rw [h] at h1
  have h2 := congrArg Prod.snd h1
  simp at h2

/-- The Jordan product `(a b + b a) / 2` of square matrices has the identity matrix as unit and
is not associative, so it is no algebra structure. -/
theorem not_exists_jordan :
    ¬ ∃ S : UnitalAlgebraStructure ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, S.μ (a ⊗ₜ b) = (2⁻¹ : ℚ) • (a * b + b * a) := by
  rintro ⟨S, h⟩
  have h1 := S.μ_μ_tmul !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0]
  simp only [h] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp at h00

end NonExamples

end UnitalAlgebraStructure
