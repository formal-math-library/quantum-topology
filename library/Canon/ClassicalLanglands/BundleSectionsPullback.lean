import Canon.ClassicalLanglands.AssociatedDeRham

/-!
# Inverse images of sections of associated bundles

A morphism of local systems is a cartesian map of torsors over the map of their base rings, so a
section of the bundle associated with the first and a representation has an inverse image among
those of the second.

## Main definitions

* `ClassicalLanglands.LocalSystemPoint.pullbackSection m V`: the inverse image of sections along
  a morphism of local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace AlgebraicGeometry.Scheme.Modules

variable {R R' : CommRingCat.{u}} {Y Y' : Scheme.{u}} {f : Y' ⟶ Y} {F : Y.Modules} {F' : Y'.Modules}

/-- The map on global sections of a morphism from a sheaf of modules to a direct image. -/
def mapGlobalSections (s : Y ⟶ Spec R) (s' : Y' ⟶ Spec R') (φ : F ⟶ (pushforward f).obj F') :
    (globalSections R Y.toTopCat).obj ((toConstantScalars s).obj F) →+
      (globalSections R' Y'.toTopCat).obj ((toConstantScalars s').obj F') :=
  (Hom.app φ ⊤).hom

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A C : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The *inverse image* of a global section of an associated bundle along a morphism `m : A ⟶ C`
of local systems: a section over the base of `A`, composed with the map of torsors of `m`.

See more: standard textbooks -/
def pullbackSection (m : A ⟶ C) (V : FDComod.{u, u} k H) :
    A.bundleSections V →+ C.bundleSections V :=
  Scheme.Modules.mapGlobalSections (R := CommRingCat.of A.toBunPoint.algebra)
    (R' := CommRingCat.of C.toBunPoint.algebra) _ _
    (SchemeTorsor.bundleComparison m.toBunHom.torsor V)

end ClassicalLanglands.LocalSystemPoint

end
