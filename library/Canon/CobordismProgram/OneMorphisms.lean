import Canon.HigherCat.NUple

/-!
# The space of all 1-morphisms

In an `(n + 1)`-fold Segal space `X` the 1-morphisms, between any two objects, form the level
`(1, 0, …, 0)`, with the source and the target as its two faces in the first direction.

## Main definitions

* `CobordismProgram.oneMorphisms X`: the space of all 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismProgram

open HigherCat

/-- The space of all 1-morphisms of an `(n + 1)`-uple simplicial space `X`: its level
`(1, 0, …, 0)`, one in the first direction and `0` in the others.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: 1-morphisms are those of the first direction, as usual for n-fold Segal spaces; for any n-uple simplicial space, the intended case being a complete n-fold Segal space. -/
def oneMorphisms {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) : SSet.{u} :=
  X.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))

end CobordismProgram
