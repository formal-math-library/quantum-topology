import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.AlgebraObjects

/-!
# Integral kernels

For maps `f : X ⟶ Y` and `g : X' ⟶ Y` of prestacks the quasi-coherent sheaves on the derived fibre
product of `X` and `X'` over `Y` are the integral kernels of functors from sheaves on `X` to sheaves
on `X'`.

## Main definitions

* `FurtherTheorems.PerfectStacks.integralKernels f g`: the infinity-category of integral kernels.
-/

universe u

open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y : Prestack k}

/-- The infinity-category `QC(X ×_Y X')` of *integral kernels* for maps `f : X ⟶ Y` and
`g : X' ⟶ Y` of prestacks: the quasi-coherent sheaves on the derived fibre product.

See more: ben-zvi-francis-nadler-integral-transforms p.33 ; ben-zvi-francis-nadler-integral-transforms p.17
Convention: sheaves are taken as the infinity-category underlying the monoidal one over `N(Δᵒᵖ)`, its fibre over `[1]`; X, X' and Y may be any prestacks. -/
noncomputable abbrev integralKernels (f : X ⟶ Y) (g : X' ⟶ Y) : SSet.{u + 1} :=
  deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g)))

end FurtherTheorems.PerfectStacks
