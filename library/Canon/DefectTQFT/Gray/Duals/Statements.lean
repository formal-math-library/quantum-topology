/-
Defect theories of dimension three give linear Gray categories with duals.
-/
import Canon.DefectTQFT.Gray.DualCategory

/-!
# Statement: Gray categories with duals from defect theories

The statement that the structure `T_Z` of a defect theory `Z` of dimension three is a linear Gray
category with duals.
-/

open CategoryTheory

namespace DefectTQFT

universe v u

/-- For every field `k`, all defect data `D` of dimension three and every symmetric monoidal functor
`Z` from the bordisms decorated by `D` to vector spaces over `k`, the structure `T_Z` is a
`k`-linear Gray category with duals.

Catalogue: qt-thm-w-the-gray-category-of-a-3-dimensional-defect-tqft
Convention: strata are piecewise linear; the tip of a fold is a step of the diagram and folds do not cancel; point labels play no part, so `D` may be enlarged by the vectors.
First proved or stated (we believe): Carqueville, Meusburger, Schaumann (2016), 3-dimensional defect TQFTs and their tricategories. -/
theorem tZ_isLinearGrayCategoryWithDuals {k : Type v} [Field k] {D : DefectData.{u} 3}
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (tZ Z).IsLinearGrayCategoryWithDuals := sorry

end DefectTQFT
