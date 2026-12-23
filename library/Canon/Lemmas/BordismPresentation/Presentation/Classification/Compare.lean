/-
Squares between the cells of two balanced pseudomonoids along a 1-morphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.OmegaStarNaturality

/-!
# Comparison of the cells of two balanced pseudomonoids

For a 1-morphism `g : A ⟶ A'`, invertible squares `sm`, `se` of `g` at two multiplications and at
two units compare the associators, the unitors, the braidings and the twists when the squares
commute with them.

* `Classification.CellsCompare`: this relation.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation.Classification

variable (N : SymMonBicat.{w, v, u}) {A A' : N.carrier}
  {m : N.monoidal.tensorObj A A ⟶ A} {e : N.monoidal.tensorUnit.unit ⟶ A}
  {m' : N.monoidal.tensorObj A' A' ⟶ A'} {e' : N.monoidal.tensorUnit.unit ⟶ A'}
  (g : A ⟶ A') (sm : N.monoidal.tensorHom g g ≫ m' ≅ m ≫ g)
  (se : 𝟙 N.monoidal.tensorUnit.unit ≫ e' ≅ e ≫ g)
  (α : N.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m ≫ m)
  (l : N.monoidal.tensorHom e (𝟙 A) ≫ m ≅ N.monoidal.tensorUnit.lApp A)
  (r : N.monoidal.tensorHom (𝟙 A) e ≫ m ≅ N.monoidal.tensorUnit.rApp A)
  (c : m ≅ N.symmetric.braiding.bApp A A ≫ m) (t : 𝟙 A ≅ 𝟙 A)
  (α' : N.monoidal.tensorHom m' (𝟙 A') ≫ m' ≅
    N.monoidal.assocApp A' A' A' ≫ N.monoidal.tensorHom (𝟙 A') m' ≫ m')
  (l' : N.monoidal.tensorHom e' (𝟙 A') ≫ m' ≅ N.monoidal.tensorUnit.lApp A')
  (r' : N.monoidal.tensorHom (𝟙 A') e' ≫ m' ≅ N.monoidal.tensorUnit.rApp A')
  (c' : m' ≅ N.symmetric.braiding.bApp A' A' ≫ m') (t' : 𝟙 A' ≅ 𝟙 A')

/-- The squares `sm`, `se` of `g` commute with the associators, the unitors, the braidings and
the twists of the two balanced pseudomonoids. -/
structure CellsCompare : Prop where
  /-- The squares commute with the associators. -/
  assoc : SquareComm (pasteNat (N.monoidal.tensorNat sm (idNat g)) sm)
    (pasteNat (N.monoidal.assocNat g g g)
      (pasteNat (N.monoidal.tensorNat (idNat g) sm) sm)) α.hom α'.hom
  /-- The squares commute with the left unitors. -/
  leftUnit : SquareComm (pasteNat (N.monoidal.tensorNat se (idNat g)) sm)
    (N.monoidal.tensorUnit.lNat g) l.hom l'.hom
  /-- The squares commute with the right unitors. -/
  rightUnit : SquareComm (pasteNat (N.monoidal.tensorNat (idNat g) se) sm)
    (N.monoidal.tensorUnit.rNat g) r.hom r'.hom
  /-- The squares commute with the braidings. -/
  braid : SquareComm sm (pasteNat (N.symmetric.braiding.bNat g g) sm) c.hom c'.hom
  /-- The squares commute with the twists. -/
  twist : SquareComm (idNat g) (idNat g) t.hom t'.hom

end BordismPresentation.Classification
