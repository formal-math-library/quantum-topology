import Canon.CobordismLurie.OneMorphism
import Canon.CobordismProgram.OneMorphisms

/-!
# The space of 1-morphisms

The 1-morphisms of an n-uple simplicial space, read in the bisimplicial space of its 1- and
2-morphisms, are the points of the level `(1, 0, …, 0)`.

## Main results

* `CobordismLurie.oneMorphism_eq`.
-/

universe u

open CategoryTheory HigherCat Opposite Simplicial

/-- The 1-morphisms of an n-uple simplicial space are the points of the space of 1-morphisms. -/
theorem CobordismLurie.oneMorphism_eq {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) :
    OneMorphism X = (CobordismProgram.oneMorphisms X) _⦋0⦌ := by
  have h : (cellIndexFunctor 1 (N + 1)).obj (⦋1⦌, ⦋0⦌) =
      (consFunctor N).obj (⦋1⦌, zeroIndex N) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => by_cases hi : (i : ℕ) = 0 <;> simp [cellIndexFunctor, consFunctor, hi]
  exact congrArg (fun i => (X.obj (op i)) _⦋0⦌) h
