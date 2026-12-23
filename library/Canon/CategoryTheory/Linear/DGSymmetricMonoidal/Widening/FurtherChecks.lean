import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.LinearAlgebra.Quotient.Basic

universe w v u

namespace CategoryTheory.DGSMFurtherChecks

open ChainDGCategory

variable {R : Type w} [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- In `H₀ A` two maps `f g : X ⟶ Y` of `Z₀ A` become equal exactly when they differ by a
boundary, `f - g = d h` with `h` of degree `1` (Mathlib's `Quotient.functor_map_eq_iff`, as
`zeroBoundaryRel` is a congruence). Module: `Canon.CategoryTheory.Linear.DGSymmetricMonoidal`.
Catalogue: qt-def-h0-of-a-dgsm-category. -/
theorem zeroHomology_functor_map_eq_iff {X Y : ZeroCycleCategory C} (f g : X ⟶ Y) :
    (Quotient.functor (zeroBoundaryRel C)).map f = (Quotient.functor (zeroBoundaryRel C)).map g ↔
      zeroBoundaryRel C f g :=
  Quotient.functor_map_eq_iff _ f g

/-- The boundaries of degree-`1` maps lie in `homDeg 0 ⊓ ker d`, so `d (homDeg 1)`, pulled back to
`homDeg 0 ⊓ ker d`, loses nothing. Module: `Canon.CategoryTheory.Linear.DGSymmetricMonoidal`.
Catalogue: qt-def-h0-of-a-dgsm-category. -/
theorem map_d_homDeg_one_le (X Y : C) :
    (homDeg X Y 1).map (d X Y) ≤ homDeg X Y 0 ⊓ LinearMap.ker (d X Y) := by
  rintro _ ⟨h, hh, rfl⟩
  exact Submodule.mem_inf.2 ⟨by simpa using d_mem hh, d_d h⟩

end CategoryTheory.DGSMFurtherChecks
