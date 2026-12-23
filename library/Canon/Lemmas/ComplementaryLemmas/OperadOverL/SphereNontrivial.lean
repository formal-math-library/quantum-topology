import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereModule
import Canon.Lemmas.FoundationalLemmas.SAlgebra.SpherePoints

/-!
# The sphere spectrum is not trivial

Distinct vectors of a level give distinct points of the sphere spectrum, none of them the base
point.
-/

universe u

open CoordinateFree
open FoundationalLemmas.SphereLSpectrum (allLevels)

namespace ComplementaryLemmas.Sphere

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (V : allLevels U)

theorem point_injective : Function.Injective (point V) :=
  FoundationalLemmas.SAlgebra.unit_injective
    (FoundationalLemmas.SphereLSpectrum.suspensionSphereZero (allLevels U)) V

theorem point_ne_base (v : V.1) : point V v ≠ (sphere U).obj.base V :=
  FoundationalLemmas.SAlgebra.unit_ne_base
    (FoundationalLemmas.SphereLSpectrum.suspensionSphereZero (allLevels U)) V v

end ComplementaryLemmas.Sphere
