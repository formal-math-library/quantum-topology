import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.GradedWords.Pivotal

/-!
# The 2-spherical traces of the 2-category of words

In the pivotal 2-category of words of graded finite sets the back and the front 2-spherical
trace of a 2-endomorphism of a word are both the trace of its matrix.  So the pivotal
2-category of words is spherical.

## Main results

* `GradedWords.toFun_backTrace_apply`, `GradedWords.toFun_frontTrace_apply`: the 2-spherical
  traces are the trace of the matrix.
* `GradedWords.isSpherical`: the pivotal 2-category of words is spherical.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

open SemistrictMonoidal

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The row of the right planar trace of a 2-endomorphism of a word, as a sum over the
multi-indices of the word. -/
theorem toFun_rightTrace_eq_sum {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planar G k).rightTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  rw [toFun_rightTrace]
  exact congrArg (· • (Pi.single [] 1 : List (G × ℕ) → k))
    (Finset.sum_coe_sort (Ix (Word.letters f)) fun x => Hom.toFun α x x)

variable (c : Bichar G k)

/-- The row of the back 2-spherical trace of a 2-endomorphism of a word: the trace of its
matrix times the basis vector of the empty multi-index. -/
theorem toFun_backTrace {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotal c).backTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have h := toFun_rightTrace_eq_sum
    (((semistrict c).tensorRight X).map α ▷
      fold ((semistrict c).tensorObj X X) (semistrict c).tensorUnit)
  rw [toFun_whiskerRight_of_letters_eq_nil _ _ (letters_fold _ _), toFun_tensorRight_map,
    letters_comp, letters_tensorRight_obj, letters_fold, List.append_nil] at h
  exact h

/-- The row of the front 2-spherical trace of a 2-endomorphism of a word: the trace of its
matrix times the basis vector of the empty multi-index. -/
theorem toFun_frontTrace {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotal c).frontTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have h := toFun_rightTrace_eq_sum
    (((semistrict c).tensorLeft ((pivotal c).dualObj X)).map α ▷ (pivotal c).evDual X)
  have he : Word.letters ((pivotal c).evDual X) = [] := rfl
  rw [toFun_whiskerRight_of_letters_eq_nil _ ((pivotal c).evDual X) he, toFun_tensorLeft_map,
    letters_comp, letters_tensorLeft_obj, he, List.append_nil] at h
  exact h

/-- The back 2-spherical trace of a 2-endomorphism of a word is the trace of its matrix. -/
theorem toFun_backTrace_apply {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotal c).backTrace α) [] [] = ∑ x ∈ Ix (Word.letters f), Hom.toFun α x x := by
  rw [toFun_backTrace, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- The front 2-spherical trace of a 2-endomorphism of a word is the trace of its matrix. -/
theorem toFun_frontTrace_apply {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotal c).frontTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), Hom.toFun α x x := by
  rw [toFun_frontTrace, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- In the pivotal 2-category of words the front and the back 2-spherical trace of every
2-endomorphism agree. -/
theorem frontTrace_eq_backTrace {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    (pivotal c).frontTrace α = (pivotal c).backTrace α := by
  apply hom_ext_row
  intro x hx
  obtain rfl : x = [] := mem_Ix_nil.1 hx
  rw [toFun_frontTrace, toFun_backTrace]

/-- The pivotal 2-category of words is spherical. -/
theorem isSpherical : (pivotal c).IsSpherical :=
  fun _ α => frontTrace_eq_backTrace c α

end GradedWords
