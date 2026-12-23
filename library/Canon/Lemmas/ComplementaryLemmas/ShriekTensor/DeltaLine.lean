import Canon.Lemmas.ComplementaryLemmas.ShriekTensor.ExternalSingle
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.LanglandsSatake.Fibre.StructureModuleDual
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.FurtherNotions.DModuleExamples.DeltaTensor
import Canon.Lemmas.FurtherNotions.DModuleExamples.DiagonalTensor

/-!
# The delta module of the line

The delta module `δ` at the origin of the affine line is not zero, is holonomic and is its own dual.
Along the diagonal the derived inverse image of `δ ⊠ δ` is `δ` in degree `-1`.

## Main results

* `ComplementaryLemmas.not_isZero_deltaLine`, `ComplementaryLemmas.isHolonomic_and_duality_deltaLine`
* `ComplementaryLemmas.nonempty_derivedInverseImage_diag_deltaLine_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  SatakeTheory.DModuleFunctors

namespace ComplementaryLemmas

variable (k : Type u) [Field k] [CharZero k]

instance : Nonempty (affineLineOver k).left := ⟨(lineOrigin k).left (⊥ : PrimeSpectrum k)⟩

instance : QuasiCompact (affineLineOver k).hom := inferInstanceAs (QuasiCompact (Spec.map _))

instance : IsSeparated (affineLineOver k).hom := inferInstanceAs (IsSeparated (Spec.map _))

/-- The delta module is not zero. -/
theorem not_isZero_deltaLine : ¬ IsZero (deltaLine k) := by
  obtain ⟨e⟩ := nonempty_deltaLine_iso k
  exact fun h => not_isZero_principalParts_line k (h.of_iso e.symm)

section Shift

variable
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)))]

/-- It is not isomorphic to its shifts. -/
theorem isEmpty_deltaLine_shift_iso {n : ℤ} (hn : n ≠ 0) :
    IsEmpty (((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))⟦n⟧ ≅
      (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) :=
  ⟨fun e => not_isZero_deltaLine k
    ((isZero_homology_single_shift (deltaLine k) n 0 (by omega)).of_iso
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ 0).mapIso e.symm))⟩

/-- Along the diagonal the derived inverse image of `δ ⊠ δ` is `δ` in degree `-1`. -/
theorem nonempty_derivedInverseImage_diag_deltaLine_iso [HasDerivedCategory.{w'}
      (SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k ⨯ affineLineOver k)))] :
    Nonempty ((derivedInverseImage (diag (affineLineOver k))).obj
        (((SatakeTheory.derivedExternalProduct (affineLineOver k) (affineLineOver k)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))).obj
            ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (deltaLine k))⟦(1 : ℤ)⟧) := by
  let a := ShriekTensor.derivedExternalProductSingle (affineLineOver k) (affineLineOver k)
    (add_zero (0 : ℤ)) (deltaLine k) (deltaLine k)
  obtain ⟨b⟩ := InverseImageTensor.nonempty_derivedTensorProduct_iso_diag (affineLineOver k)
    (deltaLine k) (deltaLine k)
  obtain ⟨c⟩ := nonempty_derivedTensorProduct_deltaLine_iso k
  exact ⟨(derivedInverseImage _).mapIso a ≪≫ b.symm ≪≫ c⟩

end Shift

variable [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

open LanglandsSatake ProperComparison in
variable {k} in
/-- The direct image of the functions along a closed immersion is holonomic and its own dual. -/
theorem isHolonomic_and_duality_pushforward {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
    (i : X ⟶ Y) [IsClosedImmersion i.left]
    (h : Nonempty ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj
      (structureModule X))) ≅ (DerivedCategory.singleFunctor _ 0).obj (structureModule X))) :
    IsHolonomicDModule ((pushforwardDModule i).obj (structureModule X)) ∧
      Nonempty ((duality Y).obj (op ((DerivedCategory.singleFunctor _ 0).obj
          ((pushforwardDModule i).obj (structureModule X)))) ≅
        (DerivedCategory.singleFunctor _ 0).obj
          ((pushforwardDModule i).obj (structureModule X))) := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : SmoothVariety k, Y'.obj = Y := ⟨⟨Y, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  let f : X ⟶ Y := ObjectProperty.homMk i
  have : IsClosedImmersion (toSchemeHom f) := ‹IsClosedImmersion i.left›
  have hO := isHolonomicDModule_structureModule (X := X.obj)
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso i (structureModule X.obj)
  obtain ⟨d⟩ := h
  obtain ⟨c⟩ := nonempty_duality_directImage_iso f _ (holonomicComplexes_single _ hO)
  exact ⟨isHolonomicDModule_pushforward f hO,
    ⟨(duality Y.obj).mapIso s.op ≪≫ c.symm ≪≫ (directImage i).mapIso d ≪≫ s⟩⟩

/-- The delta module is holonomic and its own dual. -/
theorem isHolonomic_and_duality_deltaLine : IsHolonomicDModule (deltaLine k) ∧
    Nonempty ((duality (affineLineOver k)).obj (op ((DerivedCategory.singleFunctor _ 0).obj
      (deltaLine k))) ≅ (DerivedCategory.singleFunctor _ 0).obj (deltaLine k)) :=
  have : IsSeparated (Point.point k).hom := inferInstanceAs (IsSeparated (𝟙 _))
  have : QuasiCompact (Point.point k).hom := inferInstanceAs (QuasiCompact (𝟙 _))
  isHolonomic_and_duality_pushforward (lineOrigin k)
    LanglandsSatake.nonempty_duality_structureModule_point

end ComplementaryLemmas

end
