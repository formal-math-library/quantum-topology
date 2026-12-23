/-
The genus of the field of meromorphic functions on a compact Riemann surface.
-/
import Canon.Lemmas.Checks.AlgebraicCurves.Places
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# The genus of the field of functions

The genus of a function field of one variable over the complex numbers, which is the dimension of a
cohomology group, is the genus of its Riemann surface.

## Main results

* `Checks.AlgebraicCurves.genus_surface`: the surface of the places of a function field.
* `Checks.AlgebraicCurves.genus_eq_surfaceGenus`: a compact Riemann surface and its functions.
-/

open CurveField CurveField.Complex
open scoped Manifold

namespace Checks.AlgebraicCurves

/-- The surface of the places of a function field has the genus of the field. -/
theorem genus_surface (K : Type*) [Field K] [Algebra ℂ K] [IsCurveField ℂ K] :
    Surface.genus (Surface K) = CurveField.genus ℂ K :=
  (StableMappingClass.Moduli.finrank_holomorphicOneForms (Surface K)).symm.trans
    finrank_holomorphicOneForms_surface

/-- **The genus of the field of meromorphic functions** on a compact connected Riemann surface is
the genus of the surface. -/
theorem genus_eq_surfaceGenus {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {K : Type*} [Field K] [Algebra ℂ K]
    [IsCurveField ℂ K] (e : K ≃ₐ[ℂ] FunctionField S) : CurveField.genus ℂ K = Surface.genus S :=
  (genus_surface K).symm.trans (StableMappingClass.Moduli.genus_eq_of_homeomorph
    ((continuous_toSurface e).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨toSurface_injective e, toSurface_surjective e⟩)).symm)

end Checks.AlgebraicCurves
