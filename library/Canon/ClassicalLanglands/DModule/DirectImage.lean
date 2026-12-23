import Canon.ClassicalLanglands.DModule.Constants
import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Direct image of D-modules

For a map `f : X ⟶ Y` of smooth schemes over a field of characteristic zero, the direct image of a
complex of left `D_X`-modules is `Rf_*(D_{Y←X} ⊗^L_{D_X} M)`. The derived tensor product is taken
with functorial flat resolutions and the derived pushforward with K-injective resolutions of
complexes of `f⁻¹D_Y`-modules.

## Main definitions

* `ClassicalLanglands.directImage`: the functor `f_*` of derived categories.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The map `D_Y → f_* f⁻¹D_Y`. -/
def operatorsToPushforward : differentialOperatorSheaf Y ⟶
    ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology X.left)).obj
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) :=
  ⟨inverseImageRingUnit f.left.base (differentialOperatorSheaf Y).obj⟩

/-- The pushforward of `f⁻¹D_Y`-modules to `D_Y`-modules. -/
def pushforwardModules :
    SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  SheafOfModules.pushforward.{u} (operatorsToPushforward f)

instance : (pushforwardModules f).Additive where
  map_add := rfl

/-- The complexes of modules over a sheaf of rings have K-injective resolutions, so the
localisation functor from their homotopy category has a right adjoint. -/
theorem isLeftAdjoint_Qh_sheafOfModules {T : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] :
    (DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint := by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨I, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
  exact DerivedCategory.isLeftAdjoint_Qh fun K => ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

/-- The right derived functor of the pushforward of `f⁻¹D_Y`-modules: the pushforward of a
K-injective resolution. -/
def derivedPushforwardModules
    [HasDerivedCategory.{w} (SheafOfModules.{u}
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    DerivedCategory (SheafOfModules.{u}
        (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  DerivedCategory.Qh.rightAdjoint ⋙
    (pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

end ClassicalLanglands

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image `f_* M = Rf_*(D_{Y←X} ⊗^L_{D_X} M)` of complexes of left D-modules along a
map `f : X ⟶ Y` of smooth schemes: the derived tensor product with the transfer bimodule gives a
complex of `f⁻¹D_Y`-modules, and this is pushed forward after a K-injective resolution.  The schemes
are smooth over any field of characteristic zero and the complexes unbounded; a standard treatment has smooth
quasi-projective varieties over the complex numbers and bounded complexes.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules, Definition 2.2.4; Mustaţă, D-modules and
singularities, Section 6.1 (definition of f_+, before Proposition 6.12) -/
def directImage (f : X ⟶ Y) :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f) ⋙
    derivedPushforwardModules f

end ClassicalLanglands
