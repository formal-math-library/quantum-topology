import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram
import Canon.Tangle.FramedIsotopy

/-!
# q-tangle diagrams of framed tangles

A q-tangle diagram presents a framed tangle in a box when a tangle with blackboard framing that
has the diagram as its picture is isotopic to it, component by component.

## Main definitions

* `FiniteTypeFoundations.levelSlab`: the picture of a level.
* `FiniteTypeFoundations.QTangleDecomposition.Draws`: a tangle has a diagram as its picture.
* `FiniteTypeFoundations.QTangleDecomposition.Presents`: a diagram presents a framed tangle.
-/

open Set
open Autonomous.WordCat (Slab)

namespace FiniteTypeFoundations

/-- The picture of a level in the signs of tangle diagrams, where `true` stands for a strand
directed downwards: a crossing, a maximum or a minimum between vertical strands, and nothing for
a move of brackets. -/
def levelSlab (l : Kontsevich.Level) : Option (Slab TangleB.RibbonCat.sig) :=
  let above := (Kontsevich.Level.signList l.top).map not
  let below := (Kontsevich.Level.signList l.bottom).map not
  match l.shape with
  | .crossing pos _ i =>
    some ⟨above.take i, .box (pos, below.getD i true, below.getD (i + 1) true),
      above.drop (i + 2)⟩
  | .cap _ i => some ⟨above.take i, .cap (!below.getD i true), above.drop i⟩
  | .cup _ i => some ⟨below.take i, .cup (above.getD i true), below.drop i⟩
  | .move .. => none

namespace QTangleDecomposition

variable {X : Type} {a c : ℕ} (D : QTangleDecomposition X)

/-- The picture of `D` is the projection of the tangle `T` to the plane `y = 0`, seen from
negative `y`, the component `x` of `D` being the component `e x` of `T`, with the same direction:
levels `z 0 > z 1 > ⋯ > z n` inside the box are regular and carry the points of the cuts of `D`
with their directions; above `z 0` and below `z n` there is no crossing, maximum or minimum; the
window between two of them reads as the level of `D` between them; the point number `i` from the
left at the height `z j` is on the component `e x` when `x` runs through the point `i` of the cut
`j`; circles correspond to closed curves and arcs to arcs. -/
def Draws (e : X ≃ Fin a ⊕ Fin c) (T : TangleB a c) : Prop :=
  (∀ x, D.closed x = (e x).isRight) ∧
  ∃ z : ℕ → ℝ,
    (∀ j ∈ Set.Iio D.levels.length, z (j + 1) < z j) ∧
    0 < z D.levels.length ∧ z 0 < T.height ∧
    T.IsWordIn 0 T.width (z 0) T.height [] [] ∧
    T.IsWordIn 0 T.width 0 (z D.levels.length) [] [] ∧
    (∀ j : Fin D.levels.length,
      T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (levelSlab D.levels[j]).toList) ∧
    ∀ j : Fin (D.levels.length + 1),
      T.IsLevelWord 0 T.width (z j)
        (((QTangle.dirs D.top D.levels).getD j []).map not) ∧
      ∀ x i, ((j : ℕ), i) ∈ D.walk x →
        ∃ t ∈ TangleB.familyDomain (e x), (T.comp (e x) t).2.2 = z j ∧
          {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < (T.comp (e x) t).1}.ncard = i

end QTangleDecomposition

/-- The framed tangle `T'` is `T` with every component reparametrised in its direction, the
components keeping their numbers. -/
def IsNumberedReparam {a c : ℕ} (T T' : FramedTangleB a c) : Prop :=
  ∃ (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    T.toTangleB.IsReparamVia T'.toTangleB 1 1 φ ψ ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame i t = T.arcFrame i (φ i t)) ∧
    ∀ j t, T'.circleFrame j t = T.circleFrame j (ψ j t)

namespace QTangleDecomposition

variable {X : Type} {a c : ℕ}

/-- The q-tangle diagram `D` **presents** the framed oriented tangle `L`, its component `x` being
the component `e x` of `L`: there is a tangle with blackboard framing whose picture is `D`, and,
after a rescaling of its box, a smooth family of framed tangles carries it to `L`, every
component to the component of the same number, with the same direction.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.5
Convention: the cube is a box `[0,w] × [-1,1] × [0,h]`, `z` upwards, seen from negative `y`; the ends may slide along their lines without passing each other, as the source fixes only their order; components keep their names, where an isotopy of the library may renumber them. -/
def Presents (D : QTangleDecomposition X) (e : X ≃ Fin a ⊕ Fin c) (L : FramedTangleB a c) : Prop :=
  ∃ T T₁ : FramedTangleB a c, T.IsBlackboard ∧ D.Draws e T.toTangleB ∧ T.IsRescaling T₁ ∧
    ∃ F : ℝ → FramedTangleB a c, FramedTangleB.IsSmoothFamily F ∧
      IsNumberedReparam T₁ (F 0) ∧ IsNumberedReparam (F 1) L

end QTangleDecomposition

end FiniteTypeFoundations
