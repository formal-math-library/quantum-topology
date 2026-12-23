import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

namespace RepresentationRegimeExample

open CategoryTheory Bicategory

/-- At the printed case (quasi-categories): every 1-cell over `X` from `p : E → X` to `id_X` is
`toBase`, the unique functor from `p` to `id_X` over `X`. -/
theorem qcat_eq_toBase (X : SSet.QCat) (x : StrictSlice X) (f : x ⟶ StrictSlice.base X) :
    f = x.toBase :=
  StrictSlice.Hom.ext ((Strict.comp_id f.map).symm.trans f.w)

/-- At the printed case (quasi-categories): toward `id_X` being 2-terminal in the strict slice:
between two
1-cells into `StrictSlice.base X` there is at most one 2-cell over `X`. -/
theorem qcat_hom₂_base_eq (X : SSet.QCat) (x : StrictSlice X) (f g : x ⟶ StrictSlice.base X)
    (η θ : f ⟶ g) : η = θ :=
  StrictSlice.Hom₂.ext ((Bicategory.whiskerRight_iff (StrictSlice.Hom₂.cell η)
    (StrictSlice.Hom₂.cell θ)).1 ((StrictSlice.Hom₂.w η).trans (StrictSlice.Hom₂.w θ).symm))

end RepresentationRegimeExample
