import Canon.CategoryTheory.Monoidal.TensorCategory.AddMonoidGradedVect
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.AddMonoidGradedVectSanity

universe u w

section Unfolding

variable (k : Type u) [Field k] (A : Type w)

/-- The definition is Mathlib's graded objects in `k`-vector spaces. -/
theorem addMonoidGradedVect_eq : AddMonoidGradedVect k A = GradedObject A (ModuleCat.{u} k) :=
  rfl

/-- An object is a family of vector spaces, one for each degree. -/
theorem obj_eq : AddMonoidGradedVect k A = (A → ModuleCat.{u} k) :=
  rfl

variable {k A}

/-- A morphism is a family of linear maps, one for each degree. -/
theorem hom_eq (V W : AddMonoidGradedVect k A) : (V ⟶ W) = (∀ a, V a ⟶ W a) :=
  rfl

/-- Composition is degree by degree. -/
theorem comp_apply {V W X : AddMonoidGradedVect k A} (f : V ⟶ W) (g : W ⟶ X) (a : A) :
    (f ≫ g) a = f a ≫ g a :=
  rfl

/-- The identity is the identity in every degree. -/
theorem id_apply (V : AddMonoidGradedVect k A) (a : A) : (𝟙 V : V ⟶ V) a = 𝟙 (V a) :=
  rfl

/-- Two morphisms that agree in every degree are equal. -/
theorem hom_ext_of_apply {V W : AddMonoidGradedVect k A} (f g : V ⟶ W) (h : ∀ a, f a = g a) :
    f = g := by
  ext a : 1
  exact h a

end Unfolding

section TwoDegrees

/-- The `ℤ/2`-graded space over `ℚ` with `ℚ` in degree `0` and `ℚ × ℚ` in degree `1`. -/
def twoDegrees : AddMonoidGradedVect ℚ (ZMod 2) :=
  fun a => if a = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (ℚ × ℚ)

/-- Its degree `0` is `ℚ`. -/
theorem twoDegrees_zero : twoDegrees 0 = ModuleCat.of ℚ ℚ :=
  show (if (0 : ZMod 2) = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (ℚ × ℚ)) = _ from
    if_pos rfl

/-- Its degree `1` is `ℚ × ℚ`. -/
theorem twoDegrees_one : twoDegrees 1 = ModuleCat.of ℚ (ℚ × ℚ) :=
  show (if (1 : ZMod 2) = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ (ℚ × ℚ)) = _ from
    if_neg (by decide)

/-- Degree `0` of the example is not the zero space. -/
theorem twoDegrees_zero_not_isZero : ¬ IsZero (twoDegrees 0) := by
  rw [twoDegrees_zero]
  intro h
  have h1 : (1 : ℚ) = 0 := @Subsingleton.elim ℚ (ModuleCat.isZero_iff_subsingleton.1 h) 1 0
  exact one_ne_zero h1

/-- Degree `1` of the example is not the zero space. -/
theorem twoDegrees_one_not_isZero : ¬ IsZero (twoDegrees 1) := by
  rw [twoDegrees_one]
  intro h
  have h2 : ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (0 : ℚ)) :=
    @Subsingleton.elim (ℚ × ℚ) (ModuleCat.isZero_iff_subsingleton.1 h) (1, 0) (0, 0)
  have h1 : (1 : ℚ) = 0 := (Prod.mk.inj h2).1
  exact one_ne_zero h1

/-- The `ℤ/2`-graded space over `ℚ` with the zero space in degree `0` and `ℚ` in
degree `1`. -/
def oddLine : AddMonoidGradedVect ℚ (ZMod 2) :=
  fun a => if a = 0 then ModuleCat.of ℚ PUnit.{1} else ModuleCat.of ℚ ℚ

/-- The odd line is zero in degree `0`. -/
theorem oddLine_zero_isZero : IsZero (oddLine 0) := by
  have h : oddLine 0 = ModuleCat.of ℚ PUnit.{1} :=
    show (if (0 : ZMod 2) = 0 then ModuleCat.of ℚ PUnit.{1} else ModuleCat.of ℚ ℚ) = _ from
      if_pos rfl
  rw [h]
  exact ModuleCat.isZero_iff_subsingleton.2 (inferInstanceAs (Subsingleton PUnit.{1}))

/-- The odd line is not zero in degree `1`: the grading is remembered. -/
theorem oddLine_one_not_isZero : ¬ IsZero (oddLine 1) := by
  have h : oddLine 1 = ModuleCat.of ℚ ℚ :=
    show (if (1 : ZMod 2) = 0 then ModuleCat.of ℚ PUnit.{1} else ModuleCat.of ℚ ℚ) = _ from
      if_neg (by decide)
  rw [h]
  intro h0
  have h1 : (1 : ℚ) = 0 := @Subsingleton.elim ℚ (ModuleCat.isZero_iff_subsingleton.1 h0) 1 0
  exact one_ne_zero h1

/-- Spaces of infinite dimension are allowed: the polynomials over `ℚ` in every degree. -/
theorem exists_not_finite :
    ∃ V : AddMonoidGradedVect ℚ (ZMod 2), ¬ Module.Finite ℚ (V 0) :=
  ⟨fun _ => ModuleCat.of ℚ (Polynomial ℚ), Polynomial.not_finite⟩

end TwoDegrees

section Universes

/-- Degrees in the lowest universe over `ℚ`: the definition lives in `Type 1`. -/
example : Type 1 := AddMonoidGradedVect ℚ (ZMod 2)

/-- The type of degrees may live in a universe above that of the field. -/
example (A : Type 3) : Type 3 := AddMonoidGradedVect ℚ A

/-- The universe of the definition is the larger of that of the degrees and the successor of
that of the field. -/
example (k : Type u) [Field k] (A : Type w) : Type (max w (u + 1)) := AddMonoidGradedVect k A

end Universes

end CategoryTheory.AddMonoidGradedVectSanity

#print axioms CategoryTheory.AddMonoidGradedVectSanity.addMonoidGradedVect_eq
#print axioms CategoryTheory.AddMonoidGradedVectSanity.obj_eq
#print axioms CategoryTheory.AddMonoidGradedVectSanity.hom_eq
#print axioms CategoryTheory.AddMonoidGradedVectSanity.comp_apply
#print axioms CategoryTheory.AddMonoidGradedVectSanity.id_apply
#print axioms CategoryTheory.AddMonoidGradedVectSanity.hom_ext_of_apply
#print axioms CategoryTheory.AddMonoidGradedVectSanity.twoDegrees_zero
#print axioms CategoryTheory.AddMonoidGradedVectSanity.twoDegrees_one
#print axioms CategoryTheory.AddMonoidGradedVectSanity.twoDegrees_zero_not_isZero
#print axioms CategoryTheory.AddMonoidGradedVectSanity.twoDegrees_one_not_isZero
#print axioms CategoryTheory.AddMonoidGradedVectSanity.oddLine_zero_isZero
#print axioms CategoryTheory.AddMonoidGradedVectSanity.oddLine_one_not_isZero
#print axioms CategoryTheory.AddMonoidGradedVectSanity.exists_not_finite
