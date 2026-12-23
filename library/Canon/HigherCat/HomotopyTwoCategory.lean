import Canon.Lemmas.HigherCat.SegalTwoCoherence
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The homotopy 2-category of an n-fold Segal space, `n ≥ 2`

For an (n+2)-fold Segal space `X` the homotopy 2-category has the objects of `X`, the objects
of the spaces of arrows as 1-morphisms and path components of their spaces of 1-morphisms
(homotopy fibres over two given points) as 2-morphisms. A composite is the long edge of a
triangle on the two arrows, the triangles being unique up to a unique isomorphism by the Segal
condition.

## Main definitions

* `HigherCat.homotopyTwoCategory X hX`: the homotopy 2-category, a Mathlib `Bicategory` on
  the objects of `X`.
-/

universe u

open CategoryTheory

namespace HigherCat

open NUpleSimplicialSpace

/-- The homotopy 2-category `h₂ X` of an (n+2)-fold Segal space `X`, a bicategory on the objects
of `X`. The category of 1-morphisms from `x` to `y` has the objects of the space of arrows from
`x` to `y`, formed as a homotopy fibre over `(x, y)`, and as morphisms from `f` to `g` the path
components of the homotopy fibre over `(f, g)` of the space of 1-morphisms of that space of
arrows. A composite is the long edge of a triangle on the two arrows, chosen by an inverse of
the Segal equivalence; the associator comes from the tetrahedra, the identity is the degenerate
edge and the unitors come from the degenerate triangles.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: for every n-fold Segal space with `n + 2` directions, complete or not, the source's (∞,n)-categories being the complete ones; a 2-morphism is a path component, which stands for the source's isomorphism class; composites are chosen, other choices giving isomorphic ones. -/
@[instance_reducible]
noncomputable def homotopyTwoCategory {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))
    (hX : IsNFoldSegal X) : Bicategory.{u, u} X.Obj where
  Hom x y := ArrowCat X x y
  id x := unitArrow X x
  comp {x y z} f g := (horizontalComp hX x y z).obj (f, g)
  homCategory x y := inferInstanceAs (Category (ArrowCat X x y))
  whiskerLeft f _ _ η := whiskerL hX f η
  whiskerRight η g := whiskerR hX η g
  associator f g h := assocApp hX f g h
  leftUnitor {x y} f := (leftUnitorNatIso hX x y).app f
  rightUnitor {x y} f := (rightUnitorNatIso hX x y).app f
  whiskerLeft_id f g := whiskerL_id hX f g
  whiskerLeft_comp f _ _ _ η θ := whiskerL_comp hX f η θ
  id_whiskerLeft {x y _ g} η :=
    ((Iso.eq_comp_inv ((leftUnitorNatIso hX x y).app g)).2
      ((leftUnitorNatIso hX x y).hom.naturality η)).trans (Category.assoc _ _ _)
  comp_whiskerLeft f g _ _ η :=
    (Iso.eq_comp_inv _).2 (assocApp_naturality₃ hX f g η) |>.trans (Category.assoc _ _ _)
  id_whiskerRight f g := whiskerR_id hX f g
  comp_whiskerRight η θ g := whiskerR_comp hX η θ g
  whiskerRight_id {x y _ g} η :=
    ((Iso.eq_comp_inv ((rightUnitorNatIso hX x y).app g)).2
      ((rightUnitorNatIso hX x y).hom.naturality η)).trans (Category.assoc _ _ _)
  whiskerRight_comp η g h :=
    (Iso.eq_inv_comp _).2 (assocApp_naturality₁ hX η g h).symm
  whisker_assoc f _ _ η h :=
    (Iso.eq_comp_inv _).2 (assocApp_naturality₂ hX f η h) |>.trans (Category.assoc _ _ _)
  whisker_exchange η θ := whiskerL_whiskerR hX η θ
  pentagon f g h i := horizontal_pentagon hX f g h i
  triangle f g := horizontal_triangle hX f g

end HigherCat
