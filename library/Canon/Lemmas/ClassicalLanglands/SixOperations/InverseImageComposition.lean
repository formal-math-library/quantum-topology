import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAssociator
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompositionStalk

/-!
# Derived inverse images compose

For maps `f : X ⟶ Y` and `g : Y ⟶ Z` with `Y` and `Z` smooth over a field of characteristic zero,
`Lf^* Lg^*` is `L(g f)^*` on bounded complexes of D-modules, naturally.  The associativity map of
derived tensor products is invertible because the transfer bimodules have no higher Tor, and the
composite bimodule is `D_{X→Z}` by composition of differential operators.

## Main results

* `ClassicalLanglands.derivedInverseImageCompIso`: `Lf^* Lg^* ≅ L(g f)^*` on bounded objects.
-/

noncomputable section

universe w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The bimodule of the composite computes the inverse image along the composite. -/
def derivedTensorTransferCompIso :
    RelativeBimodule.derivedTensor (constantsHom Z)
        ((transferBimodule f).comp (transferBimodule g)) ≅
      derivedInverseImage (f ≫ g) :=
  RelativeBimodule.derivedTensorIsoOfStalk (T' := transferBimoduleComp f g)
    (transferComposition f g) (isBimoduleMap_transferComposition f g)
    (bijective_rightStalkMap_transferComposition f g) (constantsHom Z)

/-- The comparison `Lf^* Lg^* ⟶ L(g f)^*`. -/
def derivedInverseImageCompHom :
    derivedInverseImage g ⋙ derivedInverseImage f ⟶ derivedInverseImage (f ≫ g) :=
  RelativeBimodule.derivedAssociator (constantsHom Y) (constantsHom Z) (transferBimodule f)
      (transferBimodule g) ≫ (derivedTensorTransferCompIso f g).hom

/-- The comparison is invertible on bounded objects. -/
theorem isIso_derivedInverseImageCompHom_app
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)))
    (hK : DerivedCategory.TStructure.t.bounded K) :
    IsIso ((derivedInverseImageCompHom f g).app K) := by
  have := RelativeBimodule.isIso_derivedAssociator_app_of_isTorAcyclicAt (constantsHom Y)
    (constantsHom Z) (transferBimodule f) (transferBimodule g)
    (isTorAcyclicAt_transferBimodule f g) ⊤ K ⟨hK, fun _ => trivial⟩
  exact @IsIso.comp_isIso _ _ _ _ _ ((RelativeBimodule.derivedAssociator (constantsHom Y)
    (constantsHom Z) (transferBimodule f) (transferBimodule g)).app K)
    ((derivedTensorTransferCompIso f g).hom.app K) this inferInstance

/-- **`Lf^* Lg^* ≅ L(g f)^*` on bounded objects.** -/
def derivedInverseImageCompIso :
    DerivedCategory.TStructure.t.bounded.ι ⋙ derivedInverseImage g ⋙ derivedInverseImage f ≅
      DerivedCategory.TStructure.t.bounded.ι ⋙ derivedInverseImage (f ≫ g) :=
  @asIso _ _ _ _ (Functor.whiskerLeft _ (derivedInverseImageCompHom f g))
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
      fun K => isIso_derivedInverseImageCompHom_app f g K.obj K.property)

end ClassicalLanglands
