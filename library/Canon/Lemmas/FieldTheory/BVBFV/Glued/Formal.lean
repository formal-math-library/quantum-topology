/-
Moving an entry of a formal functional to the front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Mathlib.Tactic.LinearCombination

/-!
# Exchanges of entries

* `BVBFV.formalFunctionals_perm_cons`: an entry may be moved to the front past a list.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R] {f : List W.Point → R}

/-- An entry may be moved to the front past a list. -/
theorem formalFunctionals_perm_cons (hf : f ∈ formalFunctionals W R) (A B : List W.Point)
    (x : W.Point) :
    f (A ++ x :: B) = koszulSign R (W.listDegree A) (W.degree x.1) * f (x :: (A ++ B)) := by
  induction A generalizing f with
  | nil => simp [GradedSpace.listDegree]
  | cons a A ih =>
    have h1 : f (a :: (A ++ x :: B)) =
        koszulSign R (W.listDegree A) (W.degree x.1) * f (a :: x :: (A ++ B)) :=
      ih (insertion_mem hf a)
    have h2 : f (a :: x :: (A ++ B)) =
        koszulSign R (W.degree a.1) (W.degree x.1) * f (x :: a :: (A ++ B)) :=
      hf.2.2 [] (A ++ B) a x
    rw [List.cons_append, h1, h2, listDegree_cons, koszulSign_add_left, List.cons_append]
    ring

end BVBFV
