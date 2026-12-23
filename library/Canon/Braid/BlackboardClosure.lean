import Canon.Braid.Closure
import Canon.Knot.Framed

/-!
# The closure of a braid as a framed link

The closed braid of a word winds around the vertical axis of `ℝ³`, so the diagram of the braid
closed up in the plane is its projection along the axis. The constant vertical field is
perpendicular to the plane of this diagram: it is the blackboard framing of the closed braid. The
framed closure of a braid is the framed oriented link type of the closed braids of its words with
this framing.

## Main definitions

* `Braid.IsBlackboardClosure β L`: the framed oriented link `L` is a closure of the braid `β`,
  with the blackboard framing.

Tests are in `Canon.Braid.BlackboardClosure.Sanity`, lemmas in
`Canon.Lemmas.Braid.BlackboardClosure`.
-/

open scoped Manifold

namespace Braid

variable {n : ℕ}

/-- `IsBlackboardClosure β L` says that the framed oriented link `L` in `ℝ³` is a closure of the
braid `β` on `n` strands, with the blackboard framing: some word that represents `β` has a closed
braid which, framed by the constant vertical field, is isotopic to `L` as a framed link. The
closed braid winds around the vertical axis (`IsClosedBraid`), so the diagram of the braid closed
up in the plane is its projection along the axis, and the vertical field, perpendicular to the
plane of the diagram, is its blackboard framing. The closed braid may be taken with any numbering
of its components, so the relation does not depend on the numbering of the components of `L`.

See more: le-murakami-universal-vk p.23
Convention: the closure carries the blackboard framing of the diagram of the closed braid and is oriented along the strands, which all run the same way around the axis; framed links are taken in ℝ³ up to framed isotopy; a generator of the braid group closes to a positive crossing, as in IsClosedBraid. -/
def IsBlackboardClosure (β : BraidGroup n) {m : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ (w : List (Fin (n - 1) × Bool)) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
    BraidGroup.mk n (FreeGroup.mk w) = β ∧ IsClosedBraid w K.toLink ∧
      K.IsBlackboard ∧ K.IsotopicB L

end Braid
