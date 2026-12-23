import Canon.Algebra.Algebra.OverField
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for `AlgebraOverField`

Every algebra of Mathlib over a field gives such a structure, and every such structure is the
multiplication of a ring structure on the vector space. The identity element is unique and the
bilinearity is written out. The field itself, square matrices (not commutative) and polynomials
are algebras; the zero multiplication, the commutator, the Jordan product of matrices and a
multiplication with left identities only are not algebra structures.
-/

namespace AlgebraOverField

open Polynomial

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-! ### First properties -/

/-- The identity element of an algebra structure is unique. -/
theorem existsUnique_one (s : AlgebraOverField F V) :
    ∃! e : V, ∀ a : V, s.mul e a = a ∧ s.mul a e = a := by
  obtain ⟨e, he⟩ := s.exists_one
  exact ⟨e, he, fun e' he' ↦ by rw [← (he e').1, (he' e).2]⟩

/-- The multiplication distributes over addition on the left. -/
theorem mul_add (s : AlgebraOverField F V) (a b c : V) :
    s.mul a (b + c) = s.mul a b + s.mul a c :=
  map_add _ _ _

/-- The multiplication distributes over addition on the right. -/
theorem add_mul (s : AlgebraOverField F V) (a b c : V) :
    s.mul (a + b) c = s.mul a c + s.mul b c := by
  rw [map_add, LinearMap.add_apply]

/-- Scalars can be moved into either factor of a product. -/
theorem smul_mul (s : AlgebraOverField F V) (α : F) (a b : V) :
    α • s.mul a b = s.mul (α • a) b ∧ α • s.mul a b = s.mul a (α • b) := by
  constructor
  · rw [map_smul, LinearMap.smul_apply]
  · rw [map_smul]

/-- Multiplying by a scalar multiple of the identity element is multiplying by the scalar. -/
theorem mul_smul_one (s : AlgebraOverField F V) (e : V) (he : ∀ a : V, s.mul e a = a ∧ s.mul a e = a)
    (α : F) (a : V) : s.mul (α • e) a = α • a := by
  rw [map_smul, LinearMap.smul_apply, (he a).1]

/-! ### Comparison with Mathlib -/

/-- An algebra of Mathlib over a field, with its product, is an algebra structure on its
underlying vector space. -/
def ofAlgebra (F A : Type*) [Field F] [Ring A] [Algebra F A] : AlgebraOverField F A where
  mul := LinearMap.mul F A
  mul_assoc := _root_.mul_assoc
  exists_one := ⟨1, fun a ↦ ⟨one_mul a, mul_one a⟩⟩

/-- The multiplication of the structure coming from an algebra of Mathlib is its product. -/
theorem ofAlgebra_mul (F A : Type*) [Field F] [Ring A] [Algebra F A] (a b : A) :
    (ofAlgebra F A).mul a b = a * b :=
  rfl

/-- Every algebra structure is the multiplication of a ring structure on the vector space that
has the given addition. With the two scalar laws of `smul_mul`, this is the datum from which
Mathlib builds an `Algebra`. -/
theorem exists_ring {F : Type*} [Field F] {V : Type*} [addCommGroup : AddCommGroup V]
    [Module F V] (s : AlgebraOverField F V) :
    ∃ r : Ring V, r.toAddCommGroup = addCommGroup ∧ ∀ a b : V, r.mul a b = s.mul a b := by
  obtain ⟨e, he⟩ := s.exists_one
  exact ⟨{ addCommGroup with
    mul := fun a b ↦ s.mul a b
    one := e
    mul_assoc := s.mul_assoc
    one_mul := fun a ↦ (he a).1
    mul_one := fun a ↦ (he a).2
    left_distrib := s.mul_add
    right_distrib := s.add_mul
    zero_mul := fun a ↦ LinearMap.map_zero₂ s.mul a
    mul_zero := fun a ↦ map_zero _ }, rfl, fun _ _ ↦ rfl⟩

/-! ### Examples -/

/-- In the algebra of `2 × 2` rational matrices the multiplication is not commutative. -/
theorem matrix_not_comm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ,
      (ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).mul a b ≠
        (ofAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).mul b a := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h ↦ ?_⟩
  have h1 := congrFun (congrFun h 0) 0
  rw [ofAlgebra_mul, ofAlgebra_mul] at h1
  simp [Matrix.mul_apply] at h1

/-- In the algebra of rational polynomials, which has infinite dimension, the product of the
variable with itself is its square. -/
theorem polynomial_mul_X : (ofAlgebra ℚ ℚ[X]).mul X X = X ^ 2 :=
  (sq X).symm

/-- A field is an algebra over itself, with its own multiplication. -/
theorem self_mul (a b : F) : (ofAlgebra F F).mul a b = a * b :=
  rfl

/-! ### Multiplications that are not algebra structures -/

/-- The zero multiplication on a non-zero vector space has no identity element. -/
theorem not_zero_mul [Nontrivial V] (s : AlgebraOverField F V) : ¬ ∀ a b : V, s.mul a b = 0 := by
  intro h
  obtain ⟨e, he⟩ := s.exists_one
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  exact ha ((he a).1.symm.trans (h e a))

/-- The commutator `(a, b) ↦ a b - b a` of `2 × 2` matrices is bilinear, but it is not an algebra
structure: an identity element `e` would satisfy `e = e e - e e = 0`. -/
theorem not_commutator (s : AlgebraOverField ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    ¬ ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, s.mul a b = a * b - b * a := by
  intro h
  obtain ⟨e, he⟩ := s.exists_one
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
    rw [← (he 1).1, h, mul_one, one_mul, sub_self]
  exact one_ne_zero h1

/-- The Jordan product `(a, b) ↦ (a b + b a) / 2` of `2 × 2` matrices is bilinear and has the
identity matrix as identity element, but it is not associative. -/
theorem not_jordan (s : AlgebraOverField ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
    ¬ ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, s.mul a b = (2⁻¹ : ℚ) • (a * b + b * a) := by
  intro h
  have h1 := s.mul_assoc !![0, 1; 0, 0] !![0, 0; 1, 0] !![1, 0; 0, 0]
  rw [h, h, h, h] at h1
  have h2 := congrFun (congrFun h1 1) 1
  simp at h2

/-- The multiplication `(a, b) ↦ a₁ b` on the plane is bilinear and associative and has left
identity elements, but no right identity element. -/
theorem not_fst_smul (s : AlgebraOverField ℚ (ℚ × ℚ)) :
    ¬ ∀ a b : ℚ × ℚ, s.mul a b = a.1 • b := by
  intro h
  obtain ⟨e, he⟩ := s.exists_one
  have h1 := (he (0, 1)).2
  rw [h] at h1
  have h2 := congrArg Prod.snd h1
  simp at h2

end AlgebraOverField
