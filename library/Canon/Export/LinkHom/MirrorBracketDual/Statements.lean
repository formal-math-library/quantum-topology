import Canon.Khovanov.Homology
import Mathlib.Order.Monotone.Defs

/-!
# The Khovanov bracket of a mirror diagram

The bracket of the mirror image of a link diagram is the dual of the bracket of the diagram, with
the bigrading reversed.
-/

namespace Export

/-- **The bracket of the mirror diagram is the dual complex.**  Let `e` be a strictly increasing
correspondence between the crossings of the planar diagrams `D` and `D'` which, with a rotation
`r` of the darts at each crossing, identifies the mirror image of `D` with `D'`: it carries arcs
to arcs, and the over strands of the mirror image to those of `D'`, so that the two smoothings
are interchanged at every crossing.  With `n` the number of crossings, there is a linear
isomorphism `U` from the chains of `D` to those of `D'` which carries, for all `i` and `j`, the
part of height `i` and degree `j` onto the part of height `n - i` and degree `n - j`, and which
takes the transpose of the differential of `D`, in the basis of enhanced states, to the
differential of `D'`.

Catalogue: qt-thm-w-export-exists-transpose
Convention: the correspondence of crossings is part of an identification of the mirror image with the second diagram, which also rotates the numbering of the darts at the crossings and matches the numbers of components without crossings. -/
theorem exists_transpose_mirror (R : Type*) [CommRing R] (D D' : Diagram.PD)
    (e : Fin D.mirror.numCrossings ≃ Fin D'.numCrossings) (he : StrictMono e)
    (r : Fin D.mirror.numCrossings → ZMod 4) (hloops : D.mirror.loops = D'.loops)
    (hedge : ∀ c i, D'.edge (e c, i + r c) =
      (e (D.mirror.edge (c, i)).1, (D.mirror.edge (c, i)).2 + r (D.mirror.edge (c, i)).1))
    (hover : ∀ c i, D'.isOver (e c, i + r c) = D.mirror.isOver (c, i)) :
    ∃ U : (KhovanovB.EnhancedState D → R) ≃ₗ[R] (KhovanovB.EnhancedState D' → R),
      (∀ i j : ℤ, (KhovanovB.bracketPiece R D i j).map U.toLinearMap =
        KhovanovB.bracketPiece R D' ((D.numCrossings : ℤ) - i) ((D.numCrossings : ℤ) - j)) ∧
      ∀ v, U (Matrix.toLin' (LinearMap.toMatrix' (KhovanovB.differential R D)).transpose v) =
        KhovanovB.differential R D' (U v) :=
  sorry

end Export
