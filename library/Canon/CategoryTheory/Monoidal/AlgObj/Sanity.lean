import Canon.CategoryTheory.Monoidal.AlgObj
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for `CategoryTheory.AlgObj`

In any symmetric monoidal category a commutative monoid is an algebra over itself, every monoid
is an algebra over the unit object in exactly one way, a morphism of monoids into a commutative
monoid is an algebra structure, an algebra is a module, and the multiplication of an algebra
equalizes the two actions on `A ⊗ R ⊗ A`. In the category of sets an algebra structure is a
homomorphism of monoids with central image. The integers act on the two by two integer matrices
through the scalar matrices; three maps fail one requirement each.
-/

namespace CategoryTheory.AlgObj

open CategoryTheory MonoidalCategory MonObj

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  {R A : C} [MonObj R] [IsCommMonObj R] [MonObj A]

/-- An algebra structure is determined by its structure morphism. -/
theorem ext {s t : AlgObj R A} (h : s.unit = t.unit) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- The structure morphism of an algebra preserves the unit. -/
theorem one_unit (s : AlgObj R A) : η[R] ≫ s.unit = η[A] :=
  s.isMonHom.one_hom

/-- The structure morphism of an algebra preserves the multiplication. -/
theorem mul_unit (s : AlgObj R A) : μ[R] ≫ s.unit = (s.unit ⊗ₘ s.unit) ≫ μ[A] :=
  s.isMonHom.mul_hom

/-- A commutative monoid is an algebra over itself, with the identity as structure morphism. -/
def self (R : C) [MonObj R] [IsCommMonObj R] : AlgObj R R where
  unit := 𝟙 R
  isMonHom := inferInstance
  central := by simp

/-- Every monoid is an algebra over the unit object, with its unit as structure morphism. -/
def ofUnit (A : C) [MonObj A] : AlgObj (𝟙_ C) A where
  unit := η[A]
  isMonHom := ⟨by simp, by simp [unitors_equal]⟩
  central := by simp

/-- The structure morphism of an algebra over the unit object is the unit of the monoid. -/
theorem unit_eq_one (s : AlgObj (𝟙_ C) A) : s.unit = η[A] := by
  simpa using one_unit s

/-- A monoid has exactly one algebra structure over the unit object. -/
theorem existsUnique_unit (A : C) [MonObj A] : ∃! s : AlgObj (𝟙_ C) A, s.unit = η[A] :=
  ⟨ofUnit A, rfl, fun _ ht => ext ht⟩

/-- Commutative algebras: every morphism of monoids from `R` to a commutative monoid is an
algebra structure. -/
def ofIsCommMonObj [IsCommMonObj A] (f : R ⟶ A) [IsMonHom f] : AlgObj R A where
  unit := f
  isMonHom := inferInstance
  central := by
    rw [← IsCommMonObj.mul_comm A]
    simp [← BraidedCategory.braiding_naturality_left_assoc]

/-- Over a commutative monoid `A` the algebra structures are the morphisms of monoids `R ⟶ A`:
each of them is the structure morphism of one and only one algebra structure. -/
theorem existsUnique_of_isCommMonObj [IsCommMonObj A] (f : R ⟶ A) [IsMonHom f] :
    ∃! s : AlgObj R A, s.unit = f :=
  ⟨ofIsCommMonObj f, rfl, fun _ ht => ext ht⟩

/-- Restriction of scalars: an algebra over an `R`-algebra `S` is an algebra over `R`. -/
def restrictScalars {S : C} [MonObj S] [IsCommMonObj S] (s : AlgObj R S) (t : AlgObj S A) :
    AlgObj R A where
  unit := s.unit ≫ t.unit
  isMonHom :=
    ⟨by rw [reassoc_of% one_unit s, one_unit t],
      by rw [reassoc_of% mul_unit s, mul_unit t, tensorHom_comp_tensorHom_assoc]⟩
  central := by
    rw [comp_whiskerRight, Category.assoc, t.central]
    simp [← BraidedCategory.braiding_naturality_left_assoc]

/-- The structure morphism makes `A` a module over `R`, acting through multiplication on the
left. -/
abbrev toModObj (s : AlgObj R A) : ModObj R A where
  smul := s.unit ▷ A ≫ μ[A]
  one_smul := by
    change η[R] ▷ A ≫ s.unit ▷ A ≫ μ[A] = (λ_ A).hom
    rw [← comp_whiskerRight_assoc, one_unit s, MonObj.one_mul]
  mul_smul := by
    change μ[R] ▷ A ≫ s.unit ▷ A ≫ μ[A] =
      (α_ R R A).hom ≫ R ◁ (s.unit ▷ A ≫ μ[A]) ≫ s.unit ▷ A ≫ μ[A]
    rw [← comp_whiskerRight_assoc, mul_unit s, tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, whiskerLeft_comp]
    rw [associator_naturality_middle_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- The multiplication of an algebra equalizes the two morphisms `A ⊗ R ⊗ A ⟶ A ⊗ A` given by
the action of `R` on the right of the first factor and on the left of the second one. This is
the condition for the multiplication to descend to the tensor product of `A` with itself over
`R`. -/
theorem mul_balanced (s : AlgObj R A) :
    (α_ A R A).hom ≫ A ◁ (s.unit ▷ A ≫ μ[A]) ≫ μ[A] =
      ((β_ A R).hom ≫ s.unit ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  have h : (β_ A R).hom ≫ s.unit ▷ A ≫ μ[A] = A ◁ s.unit ≫ μ[A] := by
    rw [s.central, SymmetricCategory.symmetry_assoc]
  rw [h]
  simp [MonObj.mul_assoc]

end General

section Sets

/-- In the category of sets, where a monoid object is a monoid, a map `f : R ⟶ A` is the
structure morphism of an algebra structure exactly when it is a homomorphism of monoids whose
values commute with every element of `A`. -/
theorem exists_iff_type {R A : Type} [MonObj R] [IsCommMonObj R] [MonObj A] (f : R ⟶ A) :
    (∃ s : AlgObj R A, s.unit = f) ↔
      f 1 = 1 ∧ (∀ x y, f (x * y) = f x * f y) ∧ ∀ r a, f r * a = a * f r := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨ConcreteCategory.congr_hom (CC := fun X ↦ X) (one_unit s) PUnit.unit,
      fun x y => ConcreteCategory.congr_hom (CC := fun X ↦ X) (mul_unit s) (x, y),
      fun r a => ConcreteCategory.congr_hom (CC := fun X ↦ X) s.central (r, a)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{ unit := f, isMonHom := ⟨?_, ?_⟩, central := ?_ }, rfl⟩
    · ext x
      exact h1
    · ext ⟨x, y⟩
      exact h2 x y
    · ext ⟨r, a⟩
      exact h3 r a

/-- The integers under multiplication act on the two by two integer matrices, a monoid that is
not commutative, through the scalar matrices. -/
theorem exists_scalar :
    ∃ s : AlgObj (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X
        (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Matrix (Fin 2) (Fin 2) ℤ))).X,
      s.unit = ↾fun r : ℤ => (Matrix.diagonal ![r, r] : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine (exists_iff_type _).2 ⟨?_, ?_, ?_⟩
  · show (Matrix.diagonal ![(1 : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro (x : ℤ) (y : ℤ)
    show (Matrix.diagonal ![x * y, x * y] : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.diagonal ![x, x] * Matrix.diagonal ![y, y]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro (r : ℤ) (a : Matrix (Fin 2) (Fin 2) ℤ)
    show (Matrix.diagonal ![r, r] : Matrix (Fin 2) (Fin 2) ℤ) * a = a * Matrix.diagonal ![r, r]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The map sending `r` to the diagonal matrix with entries `r` and `1` is a homomorphism of
monoids from the integers to the two by two matrices, but it is not central, so it is not an
algebra structure. -/
theorem not_diagonal :
    ¬ ∃ s : AlgObj (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X
        (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Matrix (Fin 2) (Fin 2) ℤ))).X,
      s.unit = ↾fun r : ℤ => (Matrix.diagonal ![r, 1] : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have h3 : (Matrix.diagonal ![(2 : ℤ), 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] =
      !![0, 1; 0, 0] * Matrix.diagonal ![(2 : ℤ), 1] :=
    ((exists_iff_type _).1 h).2.2 (2 : ℤ) (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
  have h4 := congrFun (congrFun h3 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h4

/-- The zero map of the integers under multiplication is multiplicative and central, but it
does not preserve the unit, so it is not an algebra structure. -/
theorem not_zero :
    ¬ ∃ s : AlgObj (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X
        (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X,
      s.unit = ↾fun _ : ℤ => (0 : ℤ) := by
  intro h
  have h1 : (0 : ℤ) = 1 := ((exists_iff_type _).1 h).1
  exact zero_ne_one h1

/-- The map `r ↦ 2 * r - 1` of the integers under multiplication preserves the unit and is
central, but it is not multiplicative, so it is not an algebra structure. -/
theorem not_affine :
    ¬ ∃ s : AlgObj (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X
        (CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℤ)).X,
      s.unit = ↾fun r : ℤ => 2 * r - 1 := by
  intro h
  have h2 : (2 : ℤ) * (2 * 2) - 1 = (2 * 2 - 1) * (2 * 2 - 1) :=
    ((exists_iff_type _).1 h).2.1 (2 : ℤ) (2 : ℤ)
  exact absurd h2 (by decide)

end Sets

end CategoryTheory.AlgObj
