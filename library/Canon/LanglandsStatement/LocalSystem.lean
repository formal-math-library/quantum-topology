import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.SchemePoints
import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft

/-!
# The prestack of local systems

For a scheme `X` over `k` the de Rham prestack `X_dR` has as points over an animated algebra `A`
the points of `X` over `(π₀ A)_red`.  For a prestack `Z`, such as the classifying stack `pt/G` of
an algebraic group, the prestack of maps from `X_dR` to `Z` is the prestack of local systems on
`X`; its points over `A` are the maps `X_dR × Spec A ⟶ Z`.

## Main definitions

* `LanglandsStatement.schemeDeRham X`: the de Rham prestack of a scheme;
* `LanglandsStatement.localSystems X Z`: the prestack `Maps(X_dR, Z)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The de Rham prestack `X_dR` of a scheme `X` over `k`: its points over an animated algebra `A`
are the points of `X` over `(π₀ A)_red`.

See more: gaitsgory-outline-gl2 p.28
Convention: the scheme enters by its functor of points on ordinary algebras, a prestack in sets. -/
def schemeDeRham : Prestack k :=
  (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).deRham

/-- The prestack `Maps(X_dR, Z)`. For `Z = pt/G` it is the stack `LocSys_G(X)` of de Rham local
systems of `G` on `X`.

See more: arinkin-gaitsgory-singular-support p.92
Convention: Z is any prestack, the classifying stack pt/G in the case of the source; maps of prestacks form the mapping object of left fibrations over animated algebras. -/
def localSystems (Z : Prestack k) : Prestack k :=
  ⟨InfinityCat.mappingFibration (schemeDeRham X).obj Z.obj,
    have := animatedAlgebras.quasicategory k
    InfinityCat.mappingFibration.leftFibrations_hom Z.property⟩

/-- Evaluation `X_dR × LS ⟶ Z`, the universal local system.

See more: arinkin-gaitsgory-singular-support p.92
Convention: the product of prestacks is the strict fibre product over animated algebras, with the factor `LS` first. -/
def universalLocalSystem (Z : Prestack k) :
    Over.mk (Limits.pullback.snd (localSystems X Z).obj.hom (schemeDeRham X).obj.hom ≫
      (schemeDeRham X).obj.hom) ⟶ Z.obj :=
  InfinityCat.mappingFibration.eval (schemeDeRham X).obj Z.obj

end LanglandsStatement

end
