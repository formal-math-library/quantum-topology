import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.ClosedCellsStrict
import Canon.Lemmas.HigherCat.LineNerveKMonoidal

/-!
# The 2-category of graded lines as a target

The double nerve of the lines graded by a monoid `A` as a 2-uple simplicial space, with the arrow
of each degree between its one object and itself.  Between any two 1-morphisms there is the zero
2-morphism, so every pair of 1-morphisms has a unit and a counit, while only inverse degrees are
adjoint.

## Main definitions

* `CobordismProgram.lineTarget A`: the 2-uple simplicial space.
* `CobordismProgram.lineObj A`, `CobordismProgram.lineHom`: its object and its arrows.
-/

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

variable (A : Type) [Monoid A]

/-- The double nerve of graded lines as a 2-uple simplicial space. -/
abbrev lineTarget : NUpleSimplicialSpace.{0} 2 :=
  lineNerveSet A ⋙ discrete

/-- The object of the truncation of the 2-category of graded lines. -/
def lineObj : ((truncation 1 1).obj (lineTarget A)).Obj :=
  ((lineTarget A).map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌)
    (lineNerve.point (MonoidChain.ofList ([] : List A) 0) :)

variable {A}

/-- The arrow of degree `x`. -/
def lineHom (x : A) :
    (((truncation 1 1).obj (lineTarget A)).homSpace (lineObj A) (lineObj A)).Obj :=
  hoPullback.vertex (lineNerve.arrow x :) (SSet.yonedaEquiv (𝟙 Δ[0])) (by
    have h : ∀ k : Fin 2 → SimplexCategory, (k 0).len = 0 →
        Subsingleton (((lineTarget A).obj (op k)) _⦋0⦌) := lineNerveSet_subsingleton A
    exact Prod.ext ((h _ rfl).elim _ _) ((h _ rfl).elim _ _))

end CobordismProgram

end
