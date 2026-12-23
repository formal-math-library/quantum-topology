import Canon.Lemmas.Algebra.Homology.ConcentratedDerived
import Canon.Lemmas.Algebra.Homology.TotalisationShift
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafResolution

/-!
# Composites of derived tensor products concentrated in one degree

If the composite of two derived tensor products sends every term of the induced resolution of a
complex to a complex with cohomology in degree `c` only, then on that complex it is the
termwise functor `H^c` of that composite applied to the resolution, shifted. This is used when
`T ⊗^L T'` is one bimodule placed in degree `c`, as for the transfer bimodules of a closed
immersion.

## Main results

* `ClassicalLanglands.RelativeBimodule.concentratedCompositeIso`, natural in the complex by
  `ClassicalLanglands.RelativeBimodule.concentratedCompositeIso_naturality`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y Z : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (α : constRing Y k ⟶ R.obj) (β : constRing Z k ⟶ Q.obj)
  (T : RelativeBimodule f S.obj R.obj) (T' : RelativeBimodule g R.obj Q.obj) (c : ℤ)

/-- `M ↦ T ⊗^L (T' ⊗ M)`, shifted by `c`. -/
abbrev compositeValues :
    SheafOfModules.{u} Q ⥤ CochainComplex (SheafOfModules.{u} S) ℤ :=
  (T'.sheafTensorOnSheaves ⋙ tensorResolution α T) ⋙
    shiftFunctor (CochainComplex (SheafOfModules.{u} S) ℤ) c

/-- `H^c` of `M ↦ T ⊗^L (T' ⊗ M)`. -/
abbrev compositeTop : SheafOfModules.{u} Q ⥤ SheafOfModules.{u} S :=
  compositeValues α T T' c ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0

/-- The totalised values on the resolution are the composite of the two derived products. -/
def totalisationCompositeIso :
    sheafResolution β ⋙ totalisation (compositeValues α T T' c) ≅
      (tensorComplex β T' ⋙ tensorComplex α T) ⋙
        shiftFunctor (CochainComplex (SheafOfModules.{u} S) ℤ) c :=
  Functor.isoWhiskerLeft (sheafResolution β)
      (totalisationShiftIso (T'.sheafTensorOnSheaves ⋙ tensorResolution α T) c) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (sheafResolutionTensorIso β T')
        (tensorComplex α T)) _

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S)]
  [EnoughInjectives (SheafOfModules.{u} S)] {K L : CochainComplex (SheafOfModules.{u} Q) ℤ}

/-- Where the values at the terms of the resolution have cohomology in degree `0` only, the
composite is `H^c` applied to the resolution, shifted. -/
def concentratedCompositeIso
    (h : IsConcentratedOn (A := SheafOfModules.{u} Q) (B := SheafOfModules.{u} S)
      (compositeValues α T T' c) ((sheafResolution β).obj K)) :
    DerivedCategory.Q.obj (((tensorComplex α T).obj ((tensorComplex β T').obj K))⟦c⟧) ≅
      DerivedCategory.Q.obj (((compositeTop α T T' c).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((sheafResolution β).obj K)) :=
  concentratedIsoOf (A := SheafOfModules.{u} Q) (B := SheafOfModules.{u} S)
    (compositeValues α T T' c) (totalisationCompositeIso α β T T' c) h

/-- The comparison is natural. -/
theorem concentratedCompositeIso_naturality
    (hK : IsConcentratedOn (A := SheafOfModules.{u} Q) (B := SheafOfModules.{u} S)
      (compositeValues α T T' c) ((sheafResolution β).obj K))
    (hL : IsConcentratedOn (A := SheafOfModules.{u} Q) (B := SheafOfModules.{u} S)
      (compositeValues α T T' c) ((sheafResolution β).obj L)) (φ : K ⟶ L) :
    DerivedCategory.Q.map (((tensorComplex β T' ⋙ tensorComplex α T) ⋙
          shiftFunctor (CochainComplex (SheafOfModules.{u} S) ℤ) c).map φ) ≫
        (concentratedCompositeIso α β T T' c hL).hom =
      (concentratedCompositeIso α β T T' c hK).hom ≫ DerivedCategory.Q.map
        (((compositeTop α T T' c).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((sheafResolution β).map φ)) :=
  concentratedIsoOf_naturality (A := SheafOfModules.{u} Q) (B := SheafOfModules.{u} S)
    (compositeValues α T T' c) (totalisationCompositeIso α β T T' c) hK hL φ

end ClassicalLanglands.RelativeBimodule
