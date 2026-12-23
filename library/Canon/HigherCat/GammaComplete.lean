import Canon.HigherCat.Gamma

/-!
# Symmetric monoidal complete n-fold Segal spaces

A symmetric monoidal complete n-fold Segal space is a functor from Segal's category `Γ` to
complete n-fold Segal spaces whose Segal maps are equivalences.  It is the case of
`HigherCat.IsSymmetricMonoidal` in which all values are complete.

## Main definitions

* `HigherCat.IsSymmetricMonoidalComplete A`: a functor from `Γ` to n-uple simplicial spaces is a
  symmetric monoidal complete n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a *symmetric monoidal
complete n-fold Segal space* when it is a symmetric monoidal n-fold Segal space all of whose
values `A⟨m⟩` are complete.  So every `A⟨m⟩` is a complete n-fold Segal space, and for every
`m` the images under `A` of the `m` Segal morphisms `γ_β : ⟨m⟩ ⟶ ⟨1⟩` together form a map from
`A⟨m⟩` to the `m`-fold product of `A⟨1⟩` with itself that is an equivalence.  The value `A⟨1⟩`
is the complete n-fold Segal space that underlies `A`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
See more: calaque-scheimbauer-infinity-n-cobordisms p.21
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the functor is taken with values in all n-uple simplicial spaces and the completeness of its values is part of the condition; an equivalence of complete n-fold Segal spaces is a map that is a weak homotopy equivalence at every multi-index, the form in which `IsSymmetricMonoidal` asks it of the Segal maps. -/
def IsSymmetricMonoidalComplete (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidal A ∧ ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)

end HigherCat
