import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CellsFunctor
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Tensor
import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.MonoidalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalSpaces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.FamilyStable

/-!
# The cells of the Morita category of a good symmetric monoidal quasicategory

For a symmetric monoidal quasicategory with good relative tensor products of algebras with
`n ≥ 1` multiplications, the bisimplicial spaces of `j`- and `(j + 1)`-cells of its `Γ`-diagram
of composite algebras have Segal rows and satisfy the Segal condition at every
`⟨k⟩`.  So their homotopy categories paste and carry the tensor product.

## Main definitions and results

* `HigherCat.Bridge.moritaCells`: the `Γ`-diagram of these bisimplicial spaces.
* `HigherCat.Bridge.isSegalSpace_moritaCells`,
  `HigherCat.Bridge.isWeakEquivalence_segal_moritaCells`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))

/-- The `Γ`-diagram of the bisimplicial spaces of `j`- and `(j + 1)`-cells of composite
algebras. -/
noncomputable def moritaCells (n j : ℕ) :
    SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  ofGammaSpace (S.moritaGamma n) ⋙ cellsFunctor j (n + 1)

include hn hgood

/-- The values of the `Γ`-diagram of composite algebras are n-uple Segal spaces. -/
theorem isNUpleSegal_moritaGamma (m : SegalGamma) :
    IsNUpleSegal ((ofGammaSpace (S.moritaGamma n)).obj m) :=
  isNUpleSegal_of_canon ((S.segalSpace_moritaGamma
    (S.hasStableFamilies_gridDiagram_of_good hn hgood)
    ((S.underlyingEn n).isNUpleSegalSpace_moritaUple hgood)).1 m)

variable {j : ℕ}

/-- The rows of the cells are Segal spaces. -/
theorem isSegalSpace_moritaCells (hj : j < n + 1) (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((moritaCells S n j).obj m).obj a) :=
  (isNUpleSegal_moritaGamma S hn hgood m).isSegalSpace_cells_row hj a

/-- The cells at `⟨k⟩` are, level by level, the `k`-fold products of the cells at `⟨1⟩`. -/
theorem isWeakEquivalence_segal_moritaCells (j k : ℕ) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin k =>
      (((moritaCells S n j).map (SegalGamma.segalMorphism k β)).app a).app b) := by
  let A := S.moritaGamma n
  let c := op ((cellIndexFunctor j (n + 1)).obj (a.unop, b.unop))
  have hs := (isWeakEquivalence_iff _).1 ((S.segalSpace_moritaGamma
    (S.hasStableFamilies_gridDiagram_of_good hn hgood)
    ((S.underlyingEn n).isNUpleSegalSpace_moritaUple hgood)).2 k c)
  have e : (fun β : Fin k => ((ofGammaSpace A).map (SegalGamma.segalMorphism k β)).app c) =
      fun β : Fin k => (A.levelMap (Canon.SegalGamma.proj k β)).app c :=
    funext fun β => congrArg (fun t => (A.levels.map t).app c)
      (toCanonGamma_map_segalMorphism k β)
  change IsWeakEquivalence (Pi.lift fun β : Fin k =>
    ((ofGammaSpace A).map (SegalGamma.segalMorphism k β)).app c)
  rw [e]
  exact hs

end HigherCat.Bridge
