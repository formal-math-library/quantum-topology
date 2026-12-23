import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsSection

/-!
# An iterated algebra read through grids

An algebra over little discs which restricts to an iterated algebra is equivalent to it along
every lift to configurations which are grids, of the multi-simplices or of any map into them.

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_of_restrictsTo`
* `Canon.DiscAlgebra.isEquivalentTo_of_restrictsTo_grid`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.DiscAlgebra

open LittleDiscs

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  {A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}

/-- An algebra over little discs pulled back along a lift of the multi-simplices by grids is
equivalent to every iterated algebra to which it restricts. -/
theorem isEquivalentTo_of_restrictsTo
    (s : CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ⟶ (gridPart n : SSet.{0}))
    (hs : s ≫ gridPartBase n = 𝟙 _)
    (a : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).obj m),
      a.app x ≍ D.toSection.app ((s ≫ gridPartDiscs n).app m x))
    (hA : D.RestrictsTo A) :
    a.IsEquivalentTo fun {m} x ↦
      (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) x) := by
  obtain ⟨a', ha', -, h⟩ := exists_pullback_restrictsTo_iff s hs D
  obtain rfl : a = a' := NerveSection.ext (funext fun m ↦ funext fun x ↦
    eq_of_heq ((ha x).trans (ha' x).symm))
  exact (h A).1 hA

/-- An algebra over little discs pulled back along any lift to grids of a map into multi-simplices
is equivalent to the iterated algebra to which it restricts, pulled back along that map. -/
theorem isEquivalentTo_of_restrictsTo_grid {K : SSet.{0}}
    {b : K ⟶ CategoryTheory.nerve (MultiSimplex n)ᵒᵖ}
    (s : K ⟶ ((DiscRule.grid n).part : SSet.{0})) (hs : s ≫ (DiscRule.grid n).partBase = b)
    (a : NerveSection (b ≫ nerveMap (SegalGamma.ofSimplices n)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : K.obj m),
      a.app x ≍ D.toSection.app ((s ≫ (DiscRule.grid n).partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    a.IsEquivalentTo fun {m} x ↦
      (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) (b.app m x)) := by
  obtain ⟨s₀, hs₀⟩ := SSet.exists_hom_of_rlp (rlp_gridPartBase (n := n)) (𝟙 _)
  have hσ : (s₀ ≫ gridPartDiscs n) ≫ toGamma n = nerveMap (SegalGamma.ofSimplices n) :=
    (comp_gridPart_toGamma s₀ hs₀).trans (Category.id_comp _)
  obtain ⟨a₀, ha₀⟩ :=
    NerveSection.exists_section_of_eq hσ (D.toSection.pullback (s₀ ≫ gridPartDiscs n))
  refine NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := a₀.pullback b) ?_
    ((D.isEquivalentTo_of_restrictsTo s₀ hs₀ a₀ ha₀ hA).pullback b)
  exact D.isEquivalentTo_of_lifts s (b ≫ s₀ ≫ DiscRule.ofGridPart n) hs
    (by rw [Category.assoc, Category.assoc, DiscRule.ofGridPart_base, hs₀, Category.comp_id])
    a _ ha fun x ↦ ha₀ (b.app _ x)

end Canon.DiscAlgebra
