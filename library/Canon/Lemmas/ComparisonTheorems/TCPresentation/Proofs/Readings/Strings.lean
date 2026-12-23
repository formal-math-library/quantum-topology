/-
The algebra of strings of a bicategory is written by a collage that is equivalent to it.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.PointStrings
import Canon.TensorCat.TC.Presentation.TensorAlgebra

/-!
# The algebra of strings is written by a collage

Let `F` be a pseudofunctor from a collage `B` on `[N]` to a bicategory with linear categories of
1-cells that is an equivalence from the cells over two indices to the 1-cells between their images.
Then the algebra of strings of 1-cells along the images of the indices is written by `B`.

* `ComparisonTheorems.TCPresentation.stringsReading`.
-/

universe w u

open CategoryTheory Bicategory Canon Simplicial SSet

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Published3.Links.CollagePoint (ofCell)

variable {k : Type w} [Field k] {N : ℕ} {B : Collage k (Fin (N + 1))} {E : Type u}
  [Bicategory.{w, w + 1} E] [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)]
  (F : Published3.Links.CollagePoint B ⥤ᵖ E)

/-- The functor from the cells over two indices to the 1-cells between their images. -/
abbrev nodeFunctor {i j : Fin (N + 1)} (h : i ≤ j) :
    B.Cell i j h ⥤ (F.obj (node B i) ⟶ F.obj (node B j)) :=
  ofCell (node B i) (node B j) h ⋙ F.mapFunctor _ _

/-- The algebra of strings along the images of the indices of a collage under a pseudofunctor that
is an equivalence on the cells is written by the collage. -/
def stringsReading (hx : HasRightExactComposition k fun i : Fin (N + 1) => F.obj (node B i))
    (hF : ∀ {i j : Fin (N + 1)} (h : i ≤ j), IsRightExactLinear k (nodeFunctor F h))
    (hF' : ∀ {i j : Fin (N + 1)} (h : i ≤ j), (nodeFunctor F h).IsEquivalence) :
    PointReading B (hx.strings (I := fun _ => ⦋N⦌)) where
  size_eq _ := rfl
  cell s _ := nodeFunctor F ((chain s).monotone Fin.castSucc_lt_succ.le)
  isRightExactLinear_cell _ _ := hF _
  isEquivalence_cell _ _ := hF' _
  restrictIso e := restrictStringsTo F (chain_comp e) _
  restrictIso_comp _ p := restrictStringsTo_comp F _ _ _ _ _ _ _ p

end ComparisonTheorems.TCPresentation
