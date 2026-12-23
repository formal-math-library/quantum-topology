/-
The tensor product of the category of coloured ribbon diagrams over the square, after Cooke,
Excision of skein categories and factorisation homology, Remark 1.7.
-/
import Canon.Lemmas.RibbonGraph.MonoidalStructure

/-!
# The tensor product of coloured ribbon diagrams over the square

The `C`-coloured ribbon diagrams over the square `[0, 1]²` are the morphisms of the linear category
`RibbonGraphB.RibbonCat k C`. This file equips it with the tensor product of juxtaposition.

Write `x` and `y` for the coordinates of the square and `t` for the height in the cube. Diagrams are
seen from large `x`, so `y` runs from left to right and `t` runs upwards.

## Main definitions

* `FurtherNotions.RibbonSquare.monoidalCategory`: the tensor product.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonSquare

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

variable (k) in
/-- The morphism of the vertical ribbons over a family of objects that are carried along paths of
blocks: the class of the diagrams whose figure is swept out by the objects `A j`, each moved at the
height `t` by the block `P j t`. -/
def tubeHom {κ : Type} (A : κ → Boundary C) (P : κ → ℝ → Block) {X Y : Boundary C}
    (h : ∃ E : Diagram X Y, E.figure = ⨆ j, (A j).tubeFigure (P j)) : RibbonCat.Hom k X Y :=
  (Classical.choose h).toHom k

variable (k) in
/-- The isomorphism of the vertical ribbons over a family of objects that slide straight from the
strips `c j` of the square to the strips `c' j`. Its inverse slides them back. -/
def slideIso {n : ℕ} (A : Fin n → Boundary C) (c c' : Fin n → Block) {X Y : RibbonCat k C}
    (hc : Block.IsStrip c) (hc' : Block.IsStrip c')
    (hX : Boundary.pts X = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Boundary.pts Y = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) : X ≅ Y where
  hom := tubeHom k A (fun j => Block.slide (c j) (c' j))
    (RibbonCat.exists_diagram_slide hc hc' hX hY)
  inv := tubeHom k A (fun j => Block.slide (c' j) (c j))
    (RibbonCat.exists_diagram_slide hc' hc hY hX)
  hom_inv_id := (RibbonCat.stackHom_slideHom k hc hc' hc hX hY hX).trans
    (RibbonCat.slideHom_self k hc hX)
  inv_hom_id := (RibbonCat.stackHom_slideHom k hc' hc hc' hY hX hY).trans
    (RibbonCat.slideHom_self k hc' hY)

/-- The tensor product of the category of coloured ribbon diagrams over the square: juxtaposition.

The tensor product `A ⊗ B` of two objects consists of the points of `A`, moved into the half
`y < 1 / 2` of the square by `(x, y) ↦ (x, y / 2)`, and of the points of `B`, moved into the half
`y > 1 / 2` by `(x, y) ↦ (x, (1 + y) / 2)`. The unit object is the empty set of points. The tensor
product of morphisms is bilinear, and the tensor product of two diagrams is the class of the
diagrams in which the first stands in the half `y < 1 / 2` of the cube and the second in the half
`y > 1 / 2`, moved there in the same way. The associator and the unitors are the classes of the
diagrams of vertical ribbons in which every tensor factor slides along a straight path from its
place in the source to its place in the target. No other monoidal structure is juxtaposition over
the square (`FurtherNotions.RibbonSquare.isJuxtaposition_iff`), and a tensor product of juxtaposition
over the cylinder over the open unit interval, as in the source, takes two diagrams to the same
diagram (`FurtherNotions.RibbonSquare.exists_diagram_of_isCylinderJuxtaposition`).

See more: cooke-excision-skein-categories p.5
Convention: the surface is the square, the product of the unit interval of the first coordinate with the unit interval of the second; the associator and the unitors, which the source leaves implicit, slide each factor straight to its place. -/
instance monoidalCategory : MonoidalCategory (RibbonCat k C) where
  tensorObj A B := Boundary.tensor A B
  tensorUnit := Boundary.empty
  tensorHom f g := RibbonCat.tensorHom k f g
  whiskerLeft A _ _ f := RibbonCat.tensorHom k (RibbonCat.idHom k A) f
  whiskerRight f B := RibbonCat.tensorHom k f (RibbonCat.idHom k B)
  associator A B D := slideIso k ![A, B, D]
    ![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf]
    ![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf]
    Block.isStrip_assoc_source Block.isStrip_assoc_target (Boundary.tensor_tensor_pts A B D)
    (Boundary.tensor_tensor_pts' A B D)
  leftUnitor A := slideIso k (fun _ : Fin 1 => A) (fun _ => Block.rHalf) (fun _ => Block.one)
    (Block.isStrip_single Block.isRect_rHalf) (Block.isStrip_single Block.isRect_one)
    (Boundary.empty_tensor_pts A) (Boundary.pts_eq_iUnion_one A)
  rightUnitor A := slideIso k (fun _ : Fin 1 => A) (fun _ => Block.lHalf) (fun _ => Block.one)
    (Block.isStrip_single Block.isRect_lHalf) (Block.isStrip_single Block.isRect_one)
    (Boundary.tensor_empty_pts A) (Boundary.pts_eq_iUnion_one A)
  tensorHom_def f g := (congrArg₂ (fun f g => RibbonCat.tensorHom k f g)
    (Category.comp_id f).symm (Category.id_comp g).symm).trans
      (RibbonCat.stackHom_tensorHom k f (RibbonCat.idHom k _) (RibbonCat.idHom k _) g).symm
  id_tensorHom_id := RibbonCat.tensorHom_idHom k
  tensorHom_comp_tensorHom := RibbonCat.stackHom_tensorHom k
  whiskerLeft_id := RibbonCat.tensorHom_idHom k
  id_whiskerRight := RibbonCat.tensorHom_idHom k
  associator_naturality := RibbonCat.stackHom_tensorHom_assocHom k
  leftUnitor_naturality := RibbonCat.stackHom_tensorHom_leftUnitorHom k
  rightUnitor_naturality := RibbonCat.stackHom_tensorHom_rightUnitorHom k
  pentagon := RibbonCat.pentagon k
  triangle := RibbonCat.triangle k

end FurtherNotions.RibbonSquare

end
