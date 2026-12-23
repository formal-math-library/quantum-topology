import Canon.Bordism.Higher.Framed
import Canon.CobordismGeneral.ClassifyingSpace
import Canon.HigherCat.Gamma

/-!
# The classifying spaces of tuples of bordisms

The classifying diagonals of the tuples of framed bordisms form a `Γ`-object in simplicial sets.
Its maps into a `Γ`-object of Kan complexes are field theories with values in the target that is
constant at it in every direction of composition.

## Main definitions

* `CobordismGeneral.classifyingDiagonalFunctor n`: the classifying diagonal as a functor.
* `CobordismGeneral.bordismDiagonal n`: the classifying diagonals of the tuples of framed bordisms.
* `CobordismGeneral.constTarget n T`: the target constant at `T` in every direction.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral

open HigherCat HigherBord

/-- The classifying diagonal as a functor of the `n`-uple simplicial space. -/
def classifyingDiagonalFunctor (n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ SSet.{u} where
  obj := classifyingDiagonal
  map f := Functor.whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (Functor.uncurry.map
      (Functor.whiskerLeft (Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).op f))

/-- The `Γ`-object of the classifying diagonals of tuples of framed bordisms. -/
noncomputable def bordismDiagonal (n : ℕ) : SegalGamma ⥤ SSet.{0} :=
  PBordFrGamma n n ⋙ classifyingDiagonalFunctor n

/-- A `Γ`-space regarded as an `n`-uple `Γ`-object, constant in all `n` directions. -/
def constTarget (n : ℕ) (T : SegalGamma ⥤ SSet.{u}) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  T ⋙ Functor.const _

end CobordismGeneral
