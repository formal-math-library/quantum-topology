/-
The braiding, the duals and the twist of the category of coloured ribbon diagrams over the square,
after Cooke, Excision of skein categories and factorisation homology, Remark 1.7.
-/
import Canon.FurtherNotions.RibbonSquare.Monoidal
import Canon.Lemmas.RibbonGraph.RigidStructure

/-!
# The ribbon structure of coloured ribbon diagrams over the square

The `C`-coloured ribbon diagrams over the square `[0, 1]²` are the morphisms of the linear category
`RibbonGraphB.RibbonCat k C`, whose tensor product `FurtherNotions.RibbonSquare.monoidalCategory` is
juxtaposition. This file equips it with the braiding of crossing ribbons, the duals of reversed
directions and the twist of twisted ribbons.

Write `x` and `y` for the coordinates of the square and `t` for the height in the cube. Diagrams are
seen from large `x`, so `y` runs from left to right and `t` runs upwards.

## Main definitions

* `FurtherNotions.RibbonSquare.braidedCategory`: the braiding.
* `FurtherNotions.RibbonSquare.rightRigidCategory`: the duals.
* `FurtherNotions.RibbonSquare.twist`: the twist.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonSquare

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The paths of blocks of a crossing: the first goes from the half `y < 1 / 2` of the square to the
half `y > 1 / 2` through the half `x > 1 / 2`, and the second goes back through `x < 1 / 2`. -/
def crossing (j : Fin 2) (t : ℝ) : Block :=
  ![Block.cross Block.front Block.lHalf Block.rHalf t,
    Block.cross Block.back Block.rHalf Block.lHalf t] j

/-- The braiding of the category of coloured ribbon diagrams over the square: crossing ribbons. The
tensor product, the braiding, the duals and the twist are the only ones that are drawn by
juxtaposition, crossings with the first factor in front, arcs and full turns
(`FurtherNotions.RibbonSquare.isCrossingTwist_iff`).

The braiding `A ⊗ B ⟶ B ⊗ A` is the class of the diagrams in which the vertical ribbons over `A`
and over `B` exchange the halves `y < 1 / 2` and `y > 1 / 2`: the ribbons over `A` pass through the
half `x > 1 / 2` of the square, in front of the ribbons over `B`, which pass through the half
`x < 1 / 2`.

See more: cooke-excision-skein-categories p.6
Convention: the ribbons over the first factor pass in front of those over the second, seen from large first coordinate. -/
instance braidedCategory : BraidedCategory (RibbonCat k C) where
  braiding A B :=
    ⟨tubeHom k ![A, B] crossing (exists_diagram_tubeFigure ![A, B] Block.isPath_cross _ _
        (RibbonCat.pts_cross_zero A B) (RibbonCat.pts_cross_one A B)),
      tubeHom k ![A, B] (fun j t => crossing j (1 - t)) (exists_diagram_tubeFigure ![A, B]
        Block.isPath_cross.rev _ _ (by rw [Block.rev_zero]; exact RibbonCat.pts_cross_one A B)
        (by rw [Block.rev_one]; exact RibbonCat.pts_cross_zero A B)),
      RibbonCat.stackHom_braidHom_braidInvHom k A B, RibbonCat.stackHom_braidInvHom_braidHom k A B⟩
  braiding_naturality_right := (RibbonCat.braidedCategory k C).braiding_naturality_right
  braiding_naturality_left := (RibbonCat.braidedCategory k C).braiding_naturality_left
  hexagon_forward := (RibbonCat.braidedCategory k C).hexagon_forward
  hexagon_reverse := (RibbonCat.braidedCategory k C).hexagon_reverse

/-- The duals of the category of coloured ribbon diagrams over the square: reversed directions, with
caps and cups. The tensor product, the braiding, the duals and the twist are the only ones that are
drawn by juxtaposition, crossings with the first factor in front, arcs and full turns
(`FurtherNotions.RibbonSquare.isCrossingTwist_iff`).

The dual of an object has the same points with the same framings and colours and with the opposite
directions. The unit of the duality is the cap, the class of the diagrams of arcs with both ends on
the top face of the cube that join each point of the object to the same point of its dual, and the
counit is the cup, made of arcs with both ends on the bottom face.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.6
Convention: where two arcs of a cap or a cup cross, seen from large first coordinate, the arc of the later point is in front, points being ordered by their first and then by their second coordinates; the framing of an arc turns to the first coordinate direction or its opposite, whichever is on its side. -/
instance rightRigidCategory : RightRigidCategory (RibbonCat k C) where
  rightDual P :=
    { rightDual := Boundary.dual P
      exact :=
        { coevaluation' := RibbonCat.capHom k P
          evaluation' := RibbonCat.cupHom k P
          coevaluation_evaluation' := RibbonCat.stackHom_capHom_cupHom' k P
          evaluation_coevaluation' := RibbonCat.stackHom_capHom_cupHom k P } }

variable (k C) in
/-- The twist of the category of coloured ribbon diagrams over the square: twisted ribbons.

The component `A ⟶ A` at an object is the class of the diagrams in which the vertical ribbons over
`A` make one full turn together about the vertical axis through the centre of the square, from the
first coordinate direction towards the second. It is the only twist that is drawn by diagrams with
this full turn: see `FurtherNotions.RibbonSquare.isCrossingTwist_iff`.

See more: cooke-excision-skein-categories p.6
Convention: of the two senses of the turn this is the one that is compatible with the braiding in which the first factor passes in front. -/
def twist : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C) :=
  NatIso.ofComponents
    (fun A => ⟨tubeHom k (fun _ : Fin 1 => A) (fun _ => Block.fullTurn)
        (exists_diagram_tubeFigure (fun _ => A) Block.isPath_fullTurn _ _
          (RibbonCat.pts_fullTurn_zero A) (RibbonCat.pts_fullTurn_one A)),
      tubeHom k (fun _ : Fin 1 => A) (fun _ t => Block.fullTurn (1 - t))
        (exists_diagram_tubeFigure (fun _ => A) Block.isPath_fullTurn.rev _ _
          (by rw [Block.rev_zero]; exact RibbonCat.pts_fullTurn_one A)
          (by rw [Block.rev_one]; exact RibbonCat.pts_fullTurn_zero A)),
      RibbonCat.stackHom_twistHom_twistInvHom k A, RibbonCat.stackHom_twistInvHom_twistHom k A⟩)
    (fun f => RibbonCat.stackHom_twistHom k f)

end FurtherNotions.RibbonSquare

end
