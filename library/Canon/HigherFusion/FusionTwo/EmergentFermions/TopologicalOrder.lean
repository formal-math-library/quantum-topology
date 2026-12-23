import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Mathlib.Analysis.Complex.Basic

/-!
# Topological orders in three space dimensions

A (3+1)-dimensional topological order with nondegenerate local ground state is given by the
braided monoidal 2-category of its surface, line and point operators.  This is a fusion 2-category
with trivial centre.  The operators on a gapped boundary form a fusion 2-category, and the order is
its Drinfeld centre.

## Main definitions

* `HigherFusion.BraidedFusionTwoCategory`: bundled braided fusion 2-categories over `ℂ`.
* `HigherFusion.TopologicalOrder`: those with trivial centre.
* `HigherFusion.HasGappedBoundary`: being the Drinfeld centre of a fusion 2-category.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

/-- A **braided fusion 2-category** over `ℂ`: a braided monoidal 2-category whose underlying
monoidal 2-category is a fusion 2-category.

See more: johnson-freyd-classification-topological-orders p.17
Convention: p.17 with `n = 3`, for a simple unit; objects and 1-morphisms in `Type 1`, 2-morphisms in `Type`. -/
structure BraidedFusionTwoCategory where
  /-- The objects. -/
  carrier : Type 1
  /-- The 2-category. -/
  [bicategory : Bicategory.{0, 1} carrier]
  /-- The 2-morphisms add up. -/
  [preadditive : ∀ a b : carrier, Preadditive (a ⟶ b)]
  /-- The 2-morphisms form complex vector spaces. -/
  [linear : ∀ a b : carrier, Linear ℂ (a ⟶ b)]
  /-- The tensor product. -/
  monoidal : MonoidalBicategory carrier
  /-- The braiding. -/
  braiding : BraidedMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors
  /-- The monoidal 2-category is fusion. -/
  isFusionTwoCategory : IsFusionTwoCategory ℂ monoidal

namespace BraidedFusionTwoCategory

instance (A : BraidedFusionTwoCategory) : Bicategory.{0, 1} A.carrier := A.bicategory

instance (A : BraidedFusionTwoCategory) (a b : A.carrier) : Preadditive (a ⟶ b) :=
  A.preadditive a b

instance (A : BraidedFusionTwoCategory) (a b : A.carrier) : Linear ℂ (a ⟶ b) := A.linear a b

end BraidedFusionTwoCategory

/-- A **(3+1)-dimensional topological order with nondegenerate local ground state**, given by its
surface, line and point operators: a braided fusion 2-category over `ℂ` with trivial centre.

Johnson-Freyd defines a (3+1)-dimensional topological order as a multifusion 3-category with trivial
centre, p. 1.  Its local ground state is nondegenerate exactly when the 3-category is fusion, and
then every operator is built by condensation from those of codimension two or more, p. 16.  So these
determine the order, and they form a braided fusion 2-category with trivial centre.  The operators
at a point are the scalars (`HigherFusion.TopologicalOrderSanity.finrank_hom_unit`), and every
fusion 2-category is the boundary of such an order, its centre
(`FurtherProofs.EmergentFermions.exists_topologicalOrder`).

See more: johnson-freyd-classification-topological-orders p.16
See more: johnson-freyd-classification-topological-orders p.1
See more: johnson-freyd-classification-topological-orders p.29
Convention: p.1's orders (`n = 3`) with nondegenerate ground state, as braided fusion 2-categories (Corollary IV.3), given as on p.16 by the operators of codimension two or more; objects, 1-morphisms in `Type 1`, 2-morphisms in `Type`. -/
structure TopologicalOrder extends BraidedFusionTwoCategory where
  /-- The centre is trivial. -/
  isNondegenerate : IsNondegenerate ℂ braiding

/-- A braided monoidal 2-category over `ℂ` **has a gapped boundary** if it is the Drinfeld centre of
a fusion 2-category, as a linear braided monoidal 2-category.  The operators on the boundary of a
topological order form the fusion 2-category, and the operators in the bulk are its centre.
Conversely every such centre is a topological order:
`HigherFusion.hasGappedBoundary_iff_exists_topologicalOrder`.

Johnson-Freyd calls an order with this property exact, and one without it anomalous, p. 1.  For Lan,
Kong and Wen every (3+1)-dimensional order has a gapped boundary.  In the sense of Johnson-Freyd
this holds when all point particles are bosons
(`HigherFusion.hasGappedBoundary_of_hasTannakianPointParticles`), but not in general: the order `𝒯`
of Johnson-Freyd and Reutter, p. 77, has none.

See more: lkw-classification-3-1d p.4
See more: johnson-freyd-classification-topological-orders p.1
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.13
Convention: the boundary is any fusion 2-category over `ℂ`; that of p.4 is moreover unitary and pointed. Its objects and 1-morphisms are in `Type 1`, its 2-morphisms in `Type`. -/
def HasGappedBoundary {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear ℂ (a ⟶ b)] {MB : MonoidalBicategory B}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) : Prop :=
  ∃ (C : Type 1) (_ : Bicategory.{0, 1} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
    (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
    IsFusionTwoCategory ℂ MC ∧ IsLinearDrinfeldCentre Br ℂ MC

end HigherFusion
