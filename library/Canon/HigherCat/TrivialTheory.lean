/-
The trivial field theory: the symmetric monoidal functor that factors through the point, up to
equivalence.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.MonoidalFun

/-!
# Trivial field theories

A field theory is a symmetric monoidal functor `Z` from a bordism category to a symmetric
monoidal higher category `C`.  Among the field theories with values in `C` there is the trivial
one: the bordism category has exactly one functor to the terminal symmetric monoidal higher
category, the point, and a symmetric monoidal functor from the point to `C` picks out the unit
of `C`; the trivial theory is their composite.  It sends every object to the unit and every
bordism to an identity of the unit.  A field theory is trivial when it is equivalent to this one.

In the model of `Canon.HigherCat` the source and the target are functors `A`, `C` from Segal's
category `Γ` to n-uple simplicial spaces and `Z` is an object of `symmMonoidalFun A C`.  The
point is the functor that is constant at the one-point space.

## Main definitions

* `HigherCat.symmMonoidalFun.IsTrivialTheory Z`: the symmetric monoidal functor `Z` is trivial.

The helpers are `HigherCat.pointGamma n`, the point, and `HigherCat.toPointGamma A`, the
natural transformation from `A` to it.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

variable {n : ℕ}

/-- The point among the functors from Segal's category `Γ` to n-uple simplicial spaces: the
functor all of whose values are the n-uple simplicial space all of whose levels are the
one-point simplicial set `Δ[0]`.  It is the terminal such functor, and it is symmetric
monoidal. -/
def pointGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n Δ[0])

/-- The natural transformation from a functor `A` on Segal's category to the point: every cell
of every value of `A` goes to the only cell of its degree. -/
def toPointGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : A ⟶ pointGamma n where
  app _ := { app := fun _ => SSet.const (SSet.yonedaEquiv (𝟙 Δ[0])) }

/-- The symmetric monoidal functor `Z` from `A` to `C`, an object of `symmMonoidalFun A C`, is
**trivial**: it is equivalent, among the symmetric monoidal functors from `A` to `C`, to the
composite of the natural transformation from `A` to the point, the terminal functor from Segal's
category `Γ` to n-uple simplicial spaces, with a natural transformation `F` from the point to `C`.

Such an `F` is the same as an object of `C⟨0⟩`, whose image in `C⟨1⟩` is a unit object of `C`:
for a symmetric monoidal `C` the space `C⟨0⟩` is contractible, the unit object is determined up
to a contractible choice, and `F` is the symmetric monoidal functor that picks it out.  The
composite sends every object of `A⟨1⟩` to that unit object and every cell of `A⟨1⟩` to the
degenerate cell on it, the iterated identity of the unit.  For a bordism category `A` it is the
trivial field theory with values in `C`, the unit for the tensor product of theories, which is
itself determined up to equivalence; so a theory is trivial when it is equivalent to it.

See more: standard textbooks
See more: freed-hopkins-reflection-positivity-invertible-phases p.33
Convention: symmetric monoidal (∞,n)-categories are functors from Γ to n-uple simplicial spaces, the terminal one constant at a point; A is any such functor, in the source a bordism category; a map from the terminal one to C is a unit of C, an object of C⟨0⟩; Z is equivalent to such a composite. -/
def symmMonoidalFun.IsTrivialTheory {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A C).Obj) : Prop :=
  ∃ F : pointGamma n ⟶ C,
    IsEquivalentObj (symmMonoidalFun A C) Z (symmMonoidalFun.ofNatTrans (toPointGamma A ≫ F))

end HigherCat
