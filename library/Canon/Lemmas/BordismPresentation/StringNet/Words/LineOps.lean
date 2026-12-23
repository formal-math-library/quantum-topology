import Canon.BordismPresentation.StringNet.Lines
import Canon.Lemmas.BordismPresentation.StringNet.Calculus

/-!
# The operations on values with legs in a pivotal category

The values with the legs `L` are the morphisms from the unit to the product of the line `L`.
Rotation is the rotation of one leg repeated, composition is the composition along the legs of a
cut, and parallel strands are nested coevaluations.

## Main definitions

* `BordismPresentation.StringNets.rotateBy`: rotation by several legs.
* `BordismPresentation.StringNets.nestedTurnOn`: parallel strands.
* `BordismPresentation.StringNets.lineOps`: the operations.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory
open _root_.BordismPresentation.StringNet
    (lineObj opposite oppositeLine castLine turnOn insertLine rotateLine glueLines)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The legs `U` of a value carried round to the end, one after the other. -/
def rotateBy : ∀ U V : List (C × Bool),
    (𝟙_ C ⟶ lineObj (U ++ V)) → (𝟙_ C ⟶ lineObj (V ++ U))
  | [], V, f => f ≫ castLine (List.append_nil V).symm
  | a :: U, V, f =>
    rotateBy U (V ++ [a]) (rotateLine a (U ++ V) f ≫ castLine (List.append_assoc U V [a])) ≫
      castLine (List.append_assoc V [a] U)

/-- Parallel strands: nested coevaluations, the last letter innermost. -/
def nestedTurnOn : ∀ X : List (C × Bool), 𝟙_ C ⟶ lineObj (revFlip opposite X ++ X)
  | [] => 𝟙 _
  | l :: X =>
    nestedTurnOn X ≫ insertLine (revFlip opposite X) X
        (turnOn (opposite l) ≫
          castLine (show [opposite l, opposite (opposite l)] = [opposite l, l] by
            simp [opposite])) ≫
      castLine (show revFlip opposite X ++ ([opposite l, l] ++ X) =
        revFlip opposite (l :: X) ++ (l :: X) by simp [revFlip])

/-- The operations on values with legs: the rotation, the composition along legs and parallel
strands. -/
def lineOps : GlueOps.{u, v} (C × Bool) where
  flip := opposite
  Val L := 𝟙_ C ⟶ lineObj L
  rot := rotateBy
  glue := glueLines
  idv := nestedTurnOn

end BordismPresentation.StringNets
