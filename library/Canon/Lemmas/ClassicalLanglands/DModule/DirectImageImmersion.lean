import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineImmersionImage

/-!
# Direct image of a D-module along an affine immersion

Let `j : Z ⟶ Y` be an affine immersion of smooth schemes over a field of characteristic zero and
suppose that `D_{Y←Z}` is, over the preimages of affine opens of `Y` in which `j` is closed, free
from the right and localizing for the left action of functions. Then for a quasi-coherent left
`D_Z`-module `L` the direct image of `L` is the quasi-coherent module `j_* (D_{Y←Z} ⊗ L)` in
degree zero.

## Main definitions

* `ClassicalLanglands.immersionScalars`: functions on `Y` in the pushforward of `j⁻¹D_Y`.

## Main results

* `ClassicalLanglands.HasTransferCharts`: the hypothesis on `D_{Y←Z}`.
* `ClassicalLanglands.nonempty_iso_directImage_singleFunctor`
* `ClassicalLanglands.isZero_homology_directImage_of_ne_zero`
* `ClassicalLanglands.nonempty_iso_homology_directImage_zero`
* `ClassicalLanglands.isQuasicoherentDModule_homology_directImage`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {Z Y : Over (Spec (CommRingCat.of k))}

/-- Functions on `Y` as scalars in the pushforward of `j⁻¹D_Y`. -/
abbrev immersionScalars (j : Z ⟶ Y) : Y.left.ringCatSheaf ⟶
    ((Opens.map j.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology Z.left)).obj
      (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj) :=
  structureToDifferentialOperatorSheaf Y ≫ operatorsToPushforward j

variable [Smooth Z.hom] [Smooth Y.hom] (j : Z ⟶ Y) [IsImmersion j.left]

/-- Over the preimages of affine opens in which `j` is closed, `D_{Y←Z}` is free from the right
and localizing for the left action of functions. -/
def HasTransferCharts : Prop :=
  ∀ z : Z.left, ∃ O : Y.left.Opens, IsAffineOpen O ∧ O ≤ j.left.coborderRange ∧ j.left z ∈ O ∧
    ∃ (ι : Type u) (e : ι → (transferBimoduleLeft j).carrier.obj (op (j.left ⁻¹ᵁ O))),
      (transferBimoduleLeft j).IsFreeBelow e ∧
        (transferBimoduleLeft j).IsLeftLocalizingOn j.left (immersionScalars j) O

variable {j} (h : HasTransferCharts j) {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (hL : isQuasicoherentDModule Z L)

include h hL

/-- `j_* (D_{Y←Z} ⊗ L)` is a quasi-coherent D-module. -/
theorem isQuasicoherentDModule_pushforwardModules :
    isQuasicoherentDModule Y
      ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)) :=
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : ((toModules (structureToDifferentialOperatorSheaf Z)).obj L).IsQuasicoherent := hL
  (transferBimoduleLeft j).isQuasicoherent_pushforward_sheafTensor j.left (immersionScalars j)
    (structureToDifferentialOperatorSheaf Z) h L

variable [IsAffineHom j.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **The direct image along an affine immersion is a module in degree zero.** -/
theorem nonempty_iso_directImage_singleFunctor :
    Nonempty ((directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing j.left.base (differentialOperatorSheaf Y).obj)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : ((toModules (structureToDifferentialOperatorSheaf Z)).obj L).IsQuasicoherent := hL
  obtain ⟨a⟩ := (transferBimoduleLeft j).nonempty_iso_rightAdjointComp_pushforward j.left
    (immersionScalars j) (structureToDifferentialOperatorSheaf Z) h L (constantsHom Z)
    (operatorsToPushforward j)
    ((RelativeBimodule.derivedTensor (constantsHom Z) (transferBimoduleLeft j)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app L) ≪≫
      (RelativeBimodule.derivedTensorFactors (constantsHom Z) (transferBimoduleLeft j)).app _ ≪≫
        eqToIso ((Functor.comp_obj _ _ _).trans (congr rfl (congr rfl rfl))))
  exact ⟨a ≪≫ ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩

/-- The direct image along an affine immersion has no cohomology outside degree zero. -/
theorem isZero_homology_directImage_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L))) := by
  obtain ⟨a⟩ := nonempty_iso_directImage_singleFunctor h hL
  exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      (a ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app _)

/-- The cohomology in degree zero of the direct image along an affine immersion is
`j_* (D_{Y←Z} ⊗ L)`. -/
theorem nonempty_iso_homology_directImage_zero :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj
        ((directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L)) ≅
      (pushforwardModules j).obj ((transferBimoduleLeft j).sheafTensorOnSheaves.obj L)) := by
  obtain ⟨a⟩ := nonempty_iso_directImage_singleFunctor h hL
  exact ⟨(DerivedCategory.homologyFunctor _ 0).mapIso a ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _⟩

/-- The cohomology in degree zero of the direct image along an affine immersion is
quasi-coherent. -/
theorem isQuasicoherentDModule_homology_directImage :
    isQuasicoherentDModule Y ((DerivedCategory.homologyFunctor _ 0).obj
      ((directImage j).obj ((DerivedCategory.singleFunctor _ 0).obj L))) := by
  obtain ⟨a⟩ := nonempty_iso_homology_directImage_zero h hL
  exact (SheafOfModules.isQuasicoherent Y.left.ringCatSheaf).prop_of_iso
    ((forgetAction Y).mapIso a.symm) (isQuasicoherentDModule_pushforwardModules h hL)

end ClassicalLanglands
