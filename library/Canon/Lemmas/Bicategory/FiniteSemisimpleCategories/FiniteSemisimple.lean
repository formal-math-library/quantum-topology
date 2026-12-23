/-
Finite semisimple categories form a finite semisimple 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Objects

/-!
# The 2-category of finite semisimple categories

Over an algebraically closed field the finite semisimple categories, linear functors and natural
transformations form a finite semisimple 2-category with one simple object up to equivalence,
the category of finite-dimensional vector spaces.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.separableMonadsSplit`
* `CategoryTheory.FinSemisimpleLinCat.isFiniteSemisimpleTwoCategory`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v u

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type v} [Field k] [IsAlgClosed k]

/-- Separable monads split in the bicategory of finite semisimple categories over an algebraically
closed field. -/
theorem separableMonadsSplit :
    SeparableMonadsSplit (FinSemisimpleLinCat.{v, v, max u v} k) :=
  fun C p _ hp => exists_monadSplitting C p hp

/-- Over an algebraically closed field the finite semisimple categories form a finite semisimple
2-category. -/
theorem isFiniteSemisimpleTwoCategory (k : Type v) [Field k] [IsAlgClosed k] :
    haveI := locallyLinear.{v, v, max u v} k
    IsFiniteSemisimpleTwoCategory (FinSemisimpleLinCat.{v, v, max u v} k) k := by
  have := locallyLinear.{v, v, max u v} k
  refine ⟨fun C D => ?_, fun F => hasAdjoints F, hasFiniteDirectSums,
    separableMonadsSplit, ?_⟩
  · have := isFiniteSemisimpleCategory_hom C D
    exact linearIsFiniteSemisimple_of_isFiniteSemisimpleCategory _
  · have : Subsingleton (Quot fun X Y : {X : FinSemisimpleLinCat.{v, v, max u v} k //
        Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)) := ⟨fun a b => by
      induction a using Quot.ind with
      | mk X =>
        induction b using Quot.ind with
        | mk Y =>
          have := X.2
          have := Y.2
          exact Quot.sound nonempty_equivalence_of_simple_id⟩
    exact Finite.of_subsingleton

end CategoryTheory.FinSemisimpleLinCat
