import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalentDiagrams
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory

/-!
# The category of rigid braided monoidal (∞,1)-categories and equivalences

The nerve of this category is the ∞-groupoid of rigid braided monoidal (∞,1)-categories.  It is
compared with `Brd` through the values of the categories on cells and the families of calculi.

## Main definitions

* `Supplements.RigidBraided`: rigid braided monoidal (∞,1)-categories and their equivalences.
* `Supplements.CellValues`: the diagrams on cells equivalent to the values of such a category.
* `Supplements.CalculusFamilies p`: the families of graphical calculi over a simplex.
* `Supplements.calculusNerves`: the bisimplicial set of their strings of equivalences.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The category of rigid braided monoidal (∞,1)-categories, given by their double deloopings, and
their equivalences. -/
abbrev RigidBraided : Type 1 :=
  EquivalenceCategory fun Y : NUpleSimplicialSpace.{0} 3 => IsKMonoidal 2 0 Y ∧ HasAdjoints Y

/-- The category of the diagrams of Kan complexes on cells that are equivalent to the values of a
rigid braided monoidal (∞,1)-category. -/
abbrev CellValues : Type 1 :=
  EquivalenceCategory fun M : BoxCellᵒᵖ ⥤ SSet.{0} => (∀ J, SSet.KanComplex (M.obj J)) ∧
    ∃ C : RigidBraided, AreEquivalent M (BoxCell.toIndex.op ⋙ C.diagram)

/-- The category of the families of graphical calculi over a simplex. -/
abbrev CalculusFamilies (p : SimplexCategory) : Type 1 :=
  EquivalenceCategory (IsCalculusFamily (p := p))

/-- Families of calculi restrict along operators of simplices. -/
def CalculusFamilies.restrict {p q : SimplexCategory} (θ : p ⟶ q) :
    CalculusFamilies q ⥤ CalculusFamilies p where
  obj F := ⟨CategoryOfElements.map (solidFramings.map θ) ⋙ F.diagram,
    F.property.restrict _ fun i g => ⟨θ.toOrderHom i, g, fun _ => rfl⟩⟩
  map f := ⟨Functor.whiskerLeft _ f.1, fun _ => f.2 _⟩

/-- The strings of equivalences of families of calculi, a bisimplicial set. -/
def calculusNerves : SimplexCategoryᵒᵖ ⥤ SSet.{1} where
  obj p := nerve (CalculusFamilies p.unop)
  map θ := nerveMap (CalculusFamilies.restrict θ.unop)

end Supplements
