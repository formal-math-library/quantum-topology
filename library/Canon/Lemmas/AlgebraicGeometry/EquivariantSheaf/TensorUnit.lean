/-
The structure sheaf is a unit of the derived tensor product.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationPrecomp
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSingle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitPairing

/-!
# The structure sheaf is a unit of the derived tensor product

The external product with the structure sheaf, followed by the bar complex along the diagonal,
resolves the identity functor.  So tensoring with the structure sheaf is the identity of the
derived category, for unbounded complexes as well.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.derivedTensorUnitIso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule Limits ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The bar complexes along the diagonal of `O ⊠ M` to `M` in degree zero. -/
def unitBarToId :
    unitExternal X ⋙ bar (Map.diagonal X).bimodule ⟶
      𝟭 X.Modules ⋙ HomologicalComplex.single X.Modules (up ℤ) 0 :=
  Functor.whiskerLeft (unitExternal X) (barToTensor (Map.diagonal X).bimodule) ≫
    Functor.whiskerRight (unitExternalTensorIso X).hom
      (HomologicalComplex.single X.Modules (up ℤ) 0)

theorem quasiIso_unitBarToId (M : X.Modules) : QuasiIso ((unitBarToId X).app M) := by
  have := quasiIso_barToTensor_of_exactAt (Map.diagonal X).bimodule
    (M := (unitExternal X).obj M) fun i hi => exactAt_bar_unitExternal M hi
  exact inferInstanceAs (QuasiIso
    ((barToTensor (Map.diagonal X).bimodule).app ((unitExternal X).obj M) ≫
      (HomologicalComplex.single X.Modules (up ℤ) 0).map ((unitExternalTensorIso X).app M).hom))

instance :
    (𝟭 X.Modules ⋙ HomologicalComplex.single X.Modules (up ℤ) 0).PreservesMonomorphisms :=
  ⟨fun f _ => inferInstanceAs (Mono ((HomologicalComplex.single X.Modules (up ℤ) 0).map f))⟩

instance : (unitExternal X ⋙ bar (Map.diagonal X).bimodule).PreservesMonomorphisms :=
  ⟨fun f _ => inferInstanceAs
    (Mono ((bar (Map.diagonal X).bimodule).map ((unitExternal X).map f)))⟩

/-- The derived pullback along the diagonal of `O ⊠ L` is `L`. -/
def derivedPullbackUnitExternalIso :
    (unitExternal X).mapDerivedCategory ⋙ derivedPullback (Map.diagonal X) ≅
      𝟭 (DerivedCategory X.Modules) :=
  HomologicalComplex₂.mapDerivedCategoryCompDerivedTotalisationIso _ (unitBarToId X)
    fun L => HomologicalComplex₂.quasiIso_totalisationMap_app_of_jointlyReflect
      (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := X.Site)) (unitBarToId X)
      (quasiIso_unitBarToId X) L

/-- **The structure sheaf is a unit of the derived tensor product.** -/
def derivedTensorUnitIso :
    (derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)) ≅
      𝟭 (DerivedCategory X.Modules) :=
  (derivedTensor X).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app (unitSheaf X)) ≪≫
    Functor.isoWhiskerRight (derivedExternalProductObjSingleIso (unitSheaf X))
      (derivedPullback (Map.diagonal X)) ≪≫
    derivedPullbackUnitExternalIso X

end AlgebraicGeometry.GradedRingDiagram

end
