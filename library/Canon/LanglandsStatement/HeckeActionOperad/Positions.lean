import Canon.LanglandsStatement.HeckeActionOperad

/-!
# The positions of a tuple of Hecke-action colours

A position of an object of the operad of Hecke actions is a colour of the factorisation part, a
scalar colour or the module.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.Slot`: the three kinds of positions.
* `LanglandsStatement.HeckeActionOperad.slot`: the kind of a position.
-/

universe w

namespace LanglandsStatement.HeckeActionOperad

variable {X : HeckeActionOperad.{w}}

/-- A position of an object: a colour of the factorisation part, a scalar colour or the module. -/
inductive Slot (X : HeckeActionOperad.{w}) : Type
  /-- A colour of the factorisation part. -/
  | colour (a : Fin X.points.index.card)
  /-- A scalar colour. -/
  | scalar (i : Fin X.scalars.card)
  /-- The module. -/
  | module

/-- The kind of a position. -/
def slot (X : HeckeActionOperad.{w}) (p : Fin X.positions) : Slot X :=
  Fin.addCases Slot.colour (Fin.lastCases Slot.module Slot.scalar) p

lemma slot_natAdd (i : Fin (X.scalars.card + 1)) :
    X.slot (Fin.natAdd X.points.index.card i) = Fin.lastCases Slot.module Slot.scalar i :=
  Fin.addCases_right _

lemma slot_castAdd (a : Fin X.points.index.card) :
    X.slot (Fin.castAdd (X.scalars.card + 1) a) = .colour a :=
  Fin.addCases_left _

end LanglandsStatement.HeckeActionOperad
