import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.Lemmas.CobordismLow.DimensionTwo.LocalSection

/-!
# Tensoring with an object

The homotopy bicategories of the values of a symmetric monoidal complete 2-fold Segal space, with
the pseudofunctors of the maps of labels.  At an object over two labels, a pair of objects, the
two projections are together an equivalence on endomorphisms, and their section followed by the
fold tensors the endomorphisms of the first object with the second.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.LabelBicat`, `labelMap`: the bicategories and pseudofunctors.
* `CobordismLow.DimensionTwo.DualPart.isEquivalence_mapFunctor_pairing`
* `CobordismLow.DimensionTwo.DualPart.tensorWith`: tensoring with the second object of a pair.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- The cells of the value over a finite pointed set are marked. -/
theorem isMarked_label (m : SegalGamma) : IsMarked (pinnedMark ((C.obj m).cells 1)) :=
  isMarked_pinned (isSegalSpace_cells_row hC m) (isSegalSpace_cells_column hC m)

/-- The homotopy bicategory of the value over a finite pointed set. -/
abbrev LabelBicat (m : SegalGamma) : Type u :=
  MarkedBicat (isMarked_label hC m)

/-- The map of marked spaces of a map of labels. -/
def labelMarkMap {m m' : SegalGamma} (g : m ⟶ m') :
    MarkMap (isMarked_label hC m) (isMarked_label hC m') :=
  pinnedMarkMap (cellsMap 1 (C.map g)) (isSegalSpace_cells_row hC m)
      (isSegalSpace_cells_column hC m)
    (isSegalSpace_cells_row hC m') (isSegalSpace_cells_column hC m')

/-- The pseudofunctor of a map of labels. -/
def labelMap {m m' : SegalGamma} (g : m ⟶ m') :
    Pseudofunctor (LabelBicat hC m) (LabelBicat hC m') :=
  (labelMarkMap hC g).pseudofunctor

variable {k k₁ k₂ : SegalGamma} (g₁ : k ⟶ k₁) (g₂ : k ⟶ k₂)

/-- If two maps of labels exhibit the cells as levelwise pairs, they are together an equivalence
on the 1-morphisms between two objects. -/
theorem isEquivalence_mapFunctor_pairing
    (hg : ∀ a b, IsWeakEquivalence (lift (((cellsMap 1 (C.map g₁)).app a).app b)
      (((cellsMap 1 (C.map g₂)).app a).app b))) (x y : LabelBicat hC k) :
    (((labelMap hC g₁).pairing (labelMap hC g₂)).mapFunctor x y).IsEquivalence :=
  isEquivalence_pairFunctor (cellsMap 1 (C.map g₁)) (cellsMap 1 (C.map g₂))
    (isSegalSpace_cells_row hC k) (isSegalSpace_cells_column hC k)
    (isSegalSpace_cells_row hC k₁) (isSegalSpace_cells_column hC k₁)
    (isSegalSpace_cells_row hC k₂) (isSegalSpace_cells_column hC k₂) hg x y

instance (w : LabelBicat hC ((2 : ℕ) : SegalGamma)) :
    (((labelMap hC (SegalGamma.segalMorphism 2 0)).pairing
      (labelMap hC (SegalGamma.segalMorphism 2 1))).mapFunctor w w).IsEquivalence :=
  isEquivalence_mapFunctor_pairing hC _ _ (isWeakEquivalence_lift_segalMorphism hC) w w

/-- Tensoring the endomorphisms of the first object of a pair with the second: the endomorphism of
the pair with the given component and the identity, folded. -/
def tensorWith (w : LabelBicat hC ((2 : ℕ) : SegalGamma)) :
    Pseudofunctor
      (Pseudofunctor.EndBicat ((labelMap hC (SegalGamma.segalMorphism 2 0)).obj w))
      (LabelBicat hC ((1 : ℕ) : SegalGamma)) :=
  ((labelMap hC (SegalGamma.segalMorphism 2 0)).sectionAt
    (labelMap hC (SegalGamma.segalMorphism 2 1)) w).comp (labelMap hC gammaFold)

end CobordismLow.DimensionTwo.DualPart
