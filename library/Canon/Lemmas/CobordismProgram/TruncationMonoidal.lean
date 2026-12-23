import Canon.HigherCat.GammaComplete
import Canon.HigherCat.Truncation

/-!
# The truncation of a symmetric monoidal 2-fold Segal space

The underlying simplicial space of a symmetric monoidal 2-fold Segal space, with the second
index zero, is a symmetric monoidal Segal space.

## Main results

* `CobordismProgram.isSymmetricMonoidal_truncationOne`
* `CobordismProgram.isSymmetricMonoidalComplete_truncationOne`: when it is complete, so is the
  truncation.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

/-- The truncation to one direction of a symmetric monoidal 2-fold Segal space is a symmetric
monoidal Segal space. -/
theorem isSymmetricMonoidal_truncationOne {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    (hC : IsSymmetricMonoidal C) : IsSymmetricMonoidal (C ⋙ truncation 1 1) := by
  refine ⟨fun m => ⟨fun i k => ?_, fun i k l => ?_⟩, fun m K => hC.2 m _⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : sliceFunctor (0 : Fin 2) (zeroIndex 2) =
        sliceFunctor (0 : Fin 1) k ⋙ appendZeroFunctor 1 1 :=
      Functor.pi_ext _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have h := (hC.1 m).1 0 (zeroIndex 2)
    rw [NUpleSimplicialSpace.slice, e] at h
    exact h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have hf : ∀ j : Fin 1, Subsingleton ((freezeFunctor (0 : Fin 1) k).obj l j ⟶
        (freezeFunctor (0 : Fin 1) k).obj (zeroIndex 1) j) := fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact inferInstanceAs (Subsingleton (⦋0⦌ ⟶ ⦋0⦌))
    have : IsIso ((freezeFunctor (0 : Fin 1) k).map (toZero l)) := by
      refine ⟨⟨fun j => eqToHom (by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl),
        funext fun j => ?_, funext fun j => ?_⟩⟩ <;>
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
    have : IsIso ((((freezeFunctor (0 : Fin 1) k).op ⋙ (C ⋙ truncation 1 1).obj m)).map
        (toZero l).op) :=
      inferInstanceAs (IsIso (((C ⋙ truncation 1 1).obj m).map
        ((freezeFunctor (0 : Fin 1) k).map (toZero l)).op))
    exact isWeakEquivalence_of_isIso
      ((((freezeFunctor (0 : Fin 1) k).op ⋙ (C ⋙ truncation 1 1).obj m)).map (toZero l).op)

/-- The truncation to one direction of a symmetric monoidal complete 2-fold Segal space is a
symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_truncationOne {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    (hC : IsSymmetricMonoidalComplete C) : IsSymmetricMonoidalComplete (C ⋙ truncation 1 1) := by
  have h := isSymmetricMonoidal_truncationOne hC.1
  refine ⟨h, fun m => ⟨h.1 m, fun k => (hC.2 m).2.1 _, fun i k => ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e : sliceFunctor (0 : Fin 2) (zeroAfter 0 (zeroIndex 2)) =
      sliceFunctor (0 : Fin 1) (zeroAfter 0 k) ⋙ appendZeroFunctor 1 1 :=
    Functor.pi_ext _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h' := (hC.2 m).2.2 0 (zeroIndex 2)
  rw [NUpleSimplicialSpace.slice, e] at h'
  exact h'

end CobordismProgram
