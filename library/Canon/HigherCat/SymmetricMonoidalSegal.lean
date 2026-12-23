import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Gamma

/-!
# Symmetric monoidal n-fold Segal spaces up to Dwyer–Kan equivalence

A symmetric monoidal n-fold Segal space is a functor `A` from Segal's category `Γ` to n-fold
Segal spaces whose Segal maps, from `A⟨m⟩` to the product of `m` copies of `A⟨1⟩`, are
equivalences of n-fold Segal spaces. For n-fold Segal spaces that need not be complete these
equivalences are the Dwyer–Kan equivalences, which is the condition of this file; the condition
`HigherCat.IsSymmetricMonoidal`, with levelwise weak homotopy equivalences, is stronger.

## Main definitions

* `HigherCat.IsSymmetricMonoidalSegal A`: the functor `A` out of `Γ` is a symmetric monoidal
  n-fold Segal space, its Segal maps being Dwyer–Kan equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a symmetric monoidal
n-fold Segal space, with Dwyer–Kan equivalences as the equivalences of n-fold Segal spaces, when
every value `A⟨m⟩` is an n-fold Segal space and, for every `m`, the map of n-uple simplicial
spaces from `A⟨m⟩` to the product of `m` copies of `A⟨1⟩` whose components are the images of the
`m` Segal morphisms is a Dwyer–Kan equivalence. For `m = 0` the product is the terminal n-uple
simplicial space. The n-fold Segal space underlying `A` is `A⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the values need not be complete, and an equivalence of n-fold Segal spaces is a Dwyer–Kan equivalence, `IsDwyerKanEquivalence`; stated for every `n`, where the source takes `n ≥ 1`: for `n = 0` the values are spaces and the Segal maps are weak homotopy equivalences. -/
def IsSymmetricMonoidalSegal (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  (∀ m : SegalGamma, IsNFoldSegal (A.obj m)) ∧
    ∀ m : ℕ, IsDwyerKanEquivalence
      (Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β))

end HigherCat
