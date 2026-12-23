import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.LinearAlgebra.Quotient.Defs

universe w v u

namespace CategoryTheory.ChainDGCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- Two closed maps `f g : X ⟶ Y` are related by `boundaryRel` exactly when `f - g` lies in the
range of the differential `d : (X ⟶ Y) → (X ⟶ Y)`: the definition read through
`LinearMap.mem_range`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.1, unnumbered.
-/
theorem boundaryRel_iff_mem_range {X Y : WideSubcategory (closed C)} (f g : X ⟶ Y) :
    boundaryRel C f g ↔ f.hom - g.hom ∈ LinearMap.range (d X.obj Y.obj) :=
  LinearMap.mem_range.symm

end CategoryTheory.ChainDGCategory
