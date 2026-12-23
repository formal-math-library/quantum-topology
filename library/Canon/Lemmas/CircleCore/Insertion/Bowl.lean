/-
A bowl with a disc beside it that joins it.
-/
import Canon.Lemmas.CircleCore.Insertion.Cells

/-!
# A bowl and a disc

A bowl has a falling and a rising side, and the falling side passes a disc. So, if something is put
into this disc, it comes into the falling side, and then into the bowl. The bowl is cut along four
lines, between the second and the third of which there are only its two sides, and at several
levels. There are two orders in which the bowl and the disc can begin: with the bowl first, or with
a smaller disc, the core, first. The cells of this structure are these bordisms and their parts, or
their values under a field theory.

## Main definitions

* `AdditionalLemmas.CircleCore.BowlCells`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- **A bowl and a disc.** -/
structure BowlCells where
  /-- The falling side, the rising side and the surface beside them, which bounds the disc. -/
  pieces : Cell A 3 1 1
  /-- The falling side, which passes the disc, and the rising side. -/
  sides : Cell A 2 1 2
  /-- The bowl and the surface beside it. -/
  bowl : Cell A 2 3 1
  /-- The bowl, which passes the disc. -/
  whole : Cell A 1 3 2
  /-- The bowl between the outer lines, from a lower level on. -/
  outer : Cell A 1 1 3
  /-- The bowl and the surface beside it, with the bowl first. -/
  birth : Cell A 2 1 2
  /-- The bowl and the surface beside it, with the core first. -/
  deep : Cell A 2 1 2
  /-- The bowl with the core first, up to the highest level. -/
  top : Cell A 1 1 4
  sides_eq : sides.face (gridFace 2 ![1, 2] ![0, 1] ![0, 1]) =
    pieces.face (gridFace 2 ![1, 2, 1] ![0, 1] ![0, 1])
  bowl_eq : bowl.face (gridFace 2 ![1, 2] ![1, 2] ![0, 1]) =
    pieces.face (gridFace 2 ![1, 1, 2] ![0, 1] ![0, 1])
  /-- The surface beside the bowl lies between the inner lines. -/
  bowl_disc : bowl.face (gridFace 1 ![0, 1] ![0, 1, 2, 3] ![0, 1]) =
    pieces.face (gridFace 1 ![0, 0, 1] ![0, 0, 1, 1] ![0, 1])
  whole_sides : whole.face (gridFace 1 ![1] ![1, 2] ![0, 1, 2]) =
    sides.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])
  whole_bowl : whole.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 1]) =
    bowl.face (gridFace 1 ![1, 1] ![0, 1, 2, 3] ![0, 1])
  outer_whole : outer.face (gridFace 1 ![1] ![0, 1] ![1, 2, 3]) =
    whole.face (gridFace 1 ![1] ![0, 3] ![0, 1, 2])
  outer_birth : outer.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2]) =
    birth.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])
  birth_bowl : birth.face (gridFace 2 ![1, 2] ![0, 1] ![1, 2]) =
    bowl.face (gridFace 2 ![1, 2] ![0, 3] ![0, 1])
  /-- If the bowl is first, the surface beside it begins at the next level. -/
  birth_disc : AgreeOff (0, 0, 1) (birth.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2]))
    (pieces.face (gridFace 1 ![0, 0, 1] ![0, 1] ![0, 0, 1]))
  deep_birth : AgreeOff (1, 0, 0) (deep.face (gridFace 2 ![1, 2] ![0, 1] ![0, 2]))
    (birth.face (gridFace 2 ![1, 2] ![0, 1] ![0, 2]))
  /-- If the core is first, there is only the core up to the next level. -/
  deep_core : deep.face (gridFace 2 ![1, 2] ![0, 1] ![0, 1]) =
    deep.face (gridFace 2 ![0, 2] ![0, 1] ![0, 1])
  top_deep : top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2]) =
    deep.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])
  top_outer : AgreeOff (0, 0, 0) (top.face (gridFace 1 ![1] ![0, 1] ![0, 2, 3]))
    (outer.face (gridFace 1 ![1] ![0, 1] ![0, 2, 3]))

end AdditionalLemmas.CircleCore

end
