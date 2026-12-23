import Canon.DerivedGeometry.AnimatedModule

/-!
# The algebra of a pair on indices

Forgetting the module retracts the functor that adjoins the zero module, so restriction of
functors on pairs to polynomial algebras is restriction along a monomorphism.

## Main definitions and results

* `DerivedGeometry.Cotangent.algebraPart`, with `DerivedGeometry.Cotangent.zeroModule_comp_algebraPart`.
* `DerivedGeometry.Cotangent.mono_opIndexMap_zeroModule`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Cotangent

variable (k : Type u) [CommRing k]

/-- The functor that forgets the module of a pair. -/
def algebraPart : PolynomialModuleCat k ⥤ PolynomialAlgebraCat k where
  obj P := P.algebra
  map f := f.algebraMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the module undoes adjoining the zero module. -/
theorem zeroModule_comp_algebraPart :
    opIndexMap (PolynomialModuleCat.zeroModule k) ≫ opIndexMap (algebraPart k) =
      𝟙 (opIndex (PolynomialAlgebraCat k)) :=
  rfl

/-- Adjoining the zero module is a monomorphism of indices. -/
theorem mono_opIndexMap_zeroModule : Mono (opIndexMap (PolynomialModuleCat.zeroModule k)) :=
  SplitMono.mono ⟨opIndexMap (algebraPart k), zeroModule_comp_algebraPart k⟩

end DerivedGeometry.Cotangent
