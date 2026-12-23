/-
Defect theories of dimension three give linear Gray categories.
-/
import Canon.DefectTQFT.Gray.Category

/-!
# Statement: Gray categories from defect theories

The statement that the structure `T'_Z` of a defect theory `Z` of dimension three is a linear
Gray category.
-/

open CategoryTheory

namespace DefectTQFT

universe v u

/-- For every field `k`, all defect data `D` of dimension three and every symmetric monoidal functor
`Z` from the bordisms decorated by `D` to vector spaces over `k`, the structure `T'_Z` is a
`k`-linear Gray category, whichever orientations `O` its lines may have.

Catalogue: qt-thm-w-defect-tqfts-in-dimension-three-yield-k-linear-g
Convention: strata are piecewise linear.
First proved or stated (we believe): Carqueville, Meusburger, Schaumann (2016), 3-dimensional defect TQFTs and their tricategories. -/
theorem tPrime_isLinearGrayCategory {k : Type v} [Field k] {D : DefectData.{u} 3}
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] (O : Set ℤˣ) :
    (tPrime O Z).IsLinearGrayCategory := sorry

end DefectTQFT
