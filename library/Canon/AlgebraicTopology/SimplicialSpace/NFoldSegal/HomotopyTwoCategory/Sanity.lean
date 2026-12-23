import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.HomotopyTwoCategory
import Canon.Models.IndiscreteNFoldSpace

namespace HomotopyTwoCellSanity

open CategoryTheory Opposite Simplicial
open CategoryTheory.NFoldSimplicialObject IndiscreteNFoldSpace

/-- Value (the point): in `h₂` of the terminal (∞,2)-category `ptN 2` every 2-morphism `f ⇒ f`
is the identity, so there is exactly one.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
theorem homotopyTwoCell_ptN_eq_id (x y : (ptN 2).obj fun _ => op ⦋0⦌)
    (f : (homObject (ptN 2) x y).obj fun _ => op ⦋0⦌) (c : HomotopyTwoCell (ptN 2) f f) :
    c = HomotopyTwoCell.id (ptN 2) f := by
  have := subsingleton_twoMorphisms_ptN x y f f
  induction c using ZerothHomotopy.rec with | mk a => ?_
  exact congrArg ZerothHomotopy.mk (Subsingleton.elim _ _)

/-- Classes, not points: `indN 2` has two distinct 2-morphisms `idT ⇒ idT` (`twoPt` and the
identity), and they are the same 2-morphism of `h₂`, the identity.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
theorem twoPt_ne_and_class_eq_id :
    twoPt ≠ idLoop homT idT ∧
      (ZerothHomotopy.mk twoPt : HomotopyTwoCell (indN 2) idT idT) =
        HomotopyTwoCell.id (indN 2) idT := by
  refine ⟨twoPt_ne, ?_⟩
  have : IndiscreteTopology ((homObject homT idT idT).obj fun _ => op ⦋0⦌) :=
    indiscrete_homObject _ indiscrete_homT idT idT _
  have := subsingleton_zerothHomotopy ((homObject homT idT idT).obj fun _ => op ⦋0⦌)
  exact Subsingleton.elim _ _

/-- Value (the indiscrete model): `h₂(indN 2)` has at most one 2-morphism between any two
parallel 1-morphisms; the space `idT ⇒ idT` has two distinct points.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
theorem subsingleton_homotopyTwoCell_indN (x y : (indN 2).obj fun _ => op ⦋0⦌)
    (f g : (homObject (indN 2) x y).obj fun _ => op ⦋0⦌) :
    Subsingleton (HomotopyTwoCell (indN 2) f g) := by
  have : IndiscreteTopology ((homObject (homObject (indN 2) x y) f g).obj fun _ => op ⦋0⦌) :=
    indiscrete_homObject _ (indiscrete_homObject _ (fun _ => indiscrete_ind) x y) f g _
  exact subsingleton_zerothHomotopy _

/-- One direction: two 2-morphisms from `f` to `g` joined by a path are the same 2-morphism of
`h₂X` (isomorphism classes, read as path components).
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
theorem homotopyTwoCell_mk_eq_of_joined {m : ℕ}
    (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}) {x y : X.obj fun _ => op ⦋0⦌}
    {f g : (homObject X x y).obj fun _ => op ⦋0⦌}
    {a b : (homObject (homObject X x y) f g).obj fun _ => op ⦋0⦌} (h : Joined a b) :
    (ZerothHomotopy.mk a : HomotopyTwoCell X f g) = ZerothHomotopy.mk b :=
  ZerothHomotopy.sound h.somePath

/-- Characterisation: every 1-morphism `f` has a 2-morphism `f ⇒ f` in `h₂X`, its identity.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
theorem nonempty_homotopyTwoCell_self {m : ℕ}
    (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0}) {x y : X.obj fun _ => op ⦋0⦌}
    (f : (homObject X x y).obj fun _ => op ⦋0⦌) : Nonempty (HomotopyTwoCell X f f) :=
  ⟨HomotopyTwoCell.id X f⟩

end HomotopyTwoCellSanity
