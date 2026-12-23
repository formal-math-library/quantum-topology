import Canon.CategoryTheory.Bicategory.Linear.TwoVect

universe w v u

namespace CategoryTheory

namespace FinSemisimpleLinCat

variable {k : Type w} [Field k]

/-- A finite semisimple `k`-linear category is Cauchy complete: a semisimple category has finite
biproducts and split idempotents.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§1.1, unnumbered.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
instance isCauchyComplete (C : FinSemisimpleLinCat.{w, v, u} k) : IsCauchyComplete C.carrier :=
  {}

/-- A finite semisimple `k`-linear category as an object of BDSV's `2Vect_k`, the Cauchy-complete
`k`-linear categories: the same category.
See more: BDSV, Modular categories as representations of the 3-dimensional bordism 2-category,
§1.1, unnumbered.
Catalogue: qt-def-2vect-2-category-of-2-vector-spaces. -/
def toCauchyComplete (C : FinSemisimpleLinCat.{w, v, u} k) : CauchyCompleteLinCat.{w, v, u} k :=
  ⟨C.carrier⟩

end FinSemisimpleLinCat

end CategoryTheory
