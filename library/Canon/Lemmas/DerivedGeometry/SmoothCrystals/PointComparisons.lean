import Canon.DerivedGeometry.CrystalComparison

/-!
# Comparisons of complexes with sheaves on prestacks by families at dg points

The functors from complexes on schemes to quasi-coherent sheaves on prestacks are built from
families of modules at the dg points of the prestacks.

## Main definitions

* `DerivedGeometry.IsQCohPointComparison`, `DerivedGeometry.IsCrystalPointComparison`: families
  whose functors are localisations.
* `DerivedGeometry.IsForgetfulSquare`: pullback forgets the action of differential operators.
* `DerivedGeometry.IsCompatibleLocalization`: a localisation of all complexes of D-modules that
  belongs to a functor on tuples.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [Algebra ℚ k] (F : P.FullSubcategory ⥤ Prestack k)

/-- A family `Φ` with functors `Λ` compares K-flat complexes of quasi-coherent sheaves on the
schemes with the property `P` with `QCoh` of the prestacks `F X`. -/
abbrev IsQCohPointComparison (Φ : qcohPairs F ⟶ moduleFamily k)
    (Λ : ∀ X : P.FullSubcategory, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)) : Prop :=
  IsFamilyComparison Scheme.KFlatTuple.proj F (Scheme.KFlatTuple.quasiIso P) Φ Λ

/-- A family `Φ` with functors `Λ` compares complexes of left D-modules on the schemes with the
property `P` with D-modules on the prestacks `F X`. -/
abbrev IsCrystalPointComparison (Φ : crystalPairs F ⟶ moduleFamily k)
    (Λ : ∀ X : P.FullSubcategory,
      (dModuleOver X : SSet.{u + 1}) ⟶ Prestack.DModTensor (F.obj X)) : Prop :=
  IsFamilyComparison DModuleTuple.proj (F ⋙ Prestack.deRhamFunctor k) (DModuleTuple.quasiIso P) Φ Λ

variable {F} {X : P.FullSubcategory} {Y : Prestack k}

/-- After the functor `Λ` on tuples of complexes of D-modules on `X`, pullback along `q` is the
functor `Λ₀` on the underlying tuples. -/
def IsForgetfulSquare (q : Y ⟶ Prestack.deRham Y)
    (Λ : (dModuleOver X : SSet.{u + 1}) ⟶ Prestack.DModTensor Y)
    (Λ₀ : kFlatFibre X ⟶ Prestack.QCohTensor Y) : Prop :=
  ∃ v : (dModuleOver X : SSet.{u + 1}) ⟶ kFlatFibre X,
    v ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      (operatorFibre (DModuleTuple.proj (P := P)) X).ι ≫ nerveMap DModuleTuple.forget ∧
    AreNaturallyEquivalentOver (Prestack.qcohProj Y) (Λ ≫ Prestack.pullback q) (v ≫ Λ₀)

/-- A functor `L` is a localisation of the complexes of quasi-coherent left D-modules on `X` at the
quasi-isomorphisms, and it belongs to the functor `Λ` on tuples. -/
def IsCompatibleLocalization (Λ : (dModuleOver X : SSet.{u + 1}) ⟶ Prestack.DModTensor Y)
    (L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ Prestack.DMod Y) : Prop :=
  InfinityCat.IsLocalization L
      {f | QuasiIso (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (show ComposableArrows (CochainComplex (DModule X.obj) ℤ) 1 from f).hom)} ∧
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X : SSet.{u + 1}))
      (i : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ CochainComplex (DModule X.obj) ℤ),
      Nonempty (i ⋙ (isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
        (isKFlatDModuleComplex X.obj).ι) ∧
      s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι = nerveMap (DModuleTuple.single X) ∧
      AreNaturallyEquivalentOver (Prestack.qcohProj (Prestack.deRham Y))
        (nerveMap i ≫ L ≫ (Prestack.DMod Y).ι) (s ≫ Λ)

end DerivedGeometry

end
