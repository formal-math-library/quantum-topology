/-
Symmetric monoidal structures on complete n-fold Segal spaces, given as towers of deloopings.
-/
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.LoopingAt

/-!
# Towers of monoidal Segal spaces

A symmetric monoidal higher category can be delooped arbitrarily often.  Conversely, the sequence of
its deloopings determines the symmetric monoidal structure: every delooping has one direction more
than the one before, it has essentially one object, and the endomorphisms of that object are the one
before.  Calaque and Scheimbauer give symmetric monoidal structures in this form.

## Main definitions

* `FurtherTheorems.MonoidalTower.IsSymmetricMonoidalTower X`: the sequence `X` is a symmetric
  monoidal structure on `X 0`.
-/

universe u

open HigherCat

namespace FurtherTheorems.MonoidalTower

variable {n : ℕ}

/-- The sequence `X`, whose term `X i` is an (n+i)-uple simplicial space, is a **symmetric monoidal
structure on the complete n-fold Segal space `X 0`, given as a tower**: for every `i ≥ 0` the term
`X (i + 1)` is a monoidal i-hybrid (n+i)-fold Segal space, that is, an (i+1)-hybrid (n+i+1)-fold
Segal space with essentially one object, and its looping at that object is weakly equivalent to
`X i`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.28
See more: calaque-scheimbauer-infinity-n-cobordisms p.26
Convention: i runs over all numbers from 0 on, as in Proposition 3.24, where Definition 3.33 prints "i > 0"; the looping is taken at every object, all being equivalent; the new direction comes first; weakly equivalent means connected by a zigzag of levelwise weak homotopy equivalences. -/
def IsSymmetricMonoidalTower (X : ∀ i : ℕ, NUpleSimplicialSpace.{u} (n + i)) : Prop :=
  IsCompleteNFoldSegal (X 0) ∧ ∀ i : ℕ, IsKMonoidal 1 i (X (i + 1)) ∧
    ∀ x : (X (i + 1)).Obj, CobordismProgram.AreWeaklyEquivalent (X i) ((X (i + 1)).looping x)

end FurtherTheorems.MonoidalTower
