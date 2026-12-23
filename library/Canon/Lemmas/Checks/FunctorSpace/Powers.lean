import Canon.Lemmas.Checks.FunctorSpace.Representables

/-!
# Powers of simplicial spaces by represented diagrams

For an object `c` and a diagram `Y` of simplicial sets on `C` the diagram `powerAt c Y` sends `a`
to the space of maps from the product of the diagrams represented by `c` and `a` to `Y`.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite

universe u

namespace Checks.FunctorSpace

open HigherCat HigherFusion

variable {C : Type} [SmallCategory C]

/-- The diagram of the spaces of maps from the products of the diagram represented by `c` with
the other represented diagrams. -/
def powerAt (c : C) (Y : C ⥤ SSet.{u}) : C ⥤ SSet.{u} where
  obj a := (power (corepresented a) Y).obj c
  map f := (power.res (corepresented.map f) Y).app c
  map_id a := by
    refine (congrArg (fun α => shapeSpace.res (pairShape.map c α) Y)
      (corepresented.map_id a)).trans ?_
    exact shapeSpace.res_id (P := pairShape c (corepresented a))
  map_comp f g := by
    refine (congrArg (fun α => shapeSpace.res (pairShape.map c α) Y)
      (corepresented.map_comp f g)).trans ?_
    exact shapeSpace.res_comp (pairShape.map c (corepresented.map g))
      (pairShape.map c (corepresented.map f))

end Checks.FunctorSpace
