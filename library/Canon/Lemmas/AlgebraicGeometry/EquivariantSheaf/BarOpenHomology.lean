/-
Derived pullbacks of modules, open by open.
-/
import Canon.Lemmas.Algebra.Homology.ColumnBicomplex
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen

/-!
# Derived pullbacks of modules, open by open

For an equivariant morphism `φ`, an open `U` of the source and a flat resolution `F` of the
sections of a module on `φ.base U`, the cohomology on `U` of the derived pullback of the module is
that of the extension of scalars of `F`: the derived extension of scalars on sections.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.BarOpen.nonempty_homology_bar_iso`
* `AlgebraicGeometry.GradedRingDiagram.BarOpen.nonempty_derivedPullback_single_iso`
-/

open CategoryTheory CategoryTheory.Linear Limits ComplexShape HomologicalComplex

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace BarOpen

open CategoryTheory.Linear.RightModule

variable (φ : Map X Y) (U : P) (M : Y.Modules)

/-- **The bar complex at an open computes the derived extension of scalars.** -/
theorem nonempty_homology_bar_iso {F : CochainComplex (ModuleCat.{0} (Y.ring (φ.base U))) ℤ}
    [F.IsStrictlyLE 0] (hF : ∀ p, Module.Flat (Y.ring (φ.base U)) (F.X p))
    (π : F ⟶ (single _ (up ℤ) 0).obj ((totFunctor (φ.base U)).obj M)) [QuasiIso π] (n : ℤ) :
    Nonempty ((((totFunctor U).mapHomologicalComplex (up ℤ)).obj
        ((bar φ.bimodule).obj M)).homology n ≅
      (((ModuleCat.extendScalars (φ.app U).toRingHom).mapHomologicalComplex (up ℤ)).obj
        F).homology n) := by
  let E := ModuleCat.extendScalars.{0, 0, 0} (φ.app U).toRingHom
  let C := totResolution M (φ.base U)
  let ρ := totResolutionAug M (φ.base U)
  have hC : ∀ p, Module.Flat (Y.ring (φ.base U)) (C.X p) := fun p => inferInstance
  let R := projectiveResolution ((totFunctor (φ.base U)).obj M)
  have hR := CochainComplex.flat_cochainComplex R
  obtain ⟨g, hg, -⟩ := CochainComplex.exists_quasiIso_of_resolution π R
  obtain ⟨g', hg', -⟩ := CochainComplex.exists_quasiIso_of_resolution ρ R
  have := (CochainComplex.quasiIso_map_extendScalars (φ.app U).toRingHom g 0 hR hF).quasiIsoAt n
  have := (CochainComplex.quasiIso_map_extendScalars (φ.app U).toRingHom g' 0 hR hC).quasiIsoAt n
  exact ⟨(homologyFunctor _ _ n).mapIso (barIso φ U M).symm ≪≫
    (isoOfQuasiIsoAt ((E.mapHomologicalComplex (up ℤ)).map g') n).symm ≪≫
    isoOfQuasiIsoAt ((E.mapHomologicalComplex (up ℤ)).map g) n⟩

/-- The derived pullback of a module in degree zero is its bar complex. -/
theorem nonempty_derivedPullback_single_iso :
    Nonempty ((derivedPullback φ).obj (DerivedCategory.Q.obj ((single _ (up ℤ) 0).obj M)) ≅
      DerivedCategory.Q.obj ((bar φ.bimodule).obj M)) :=
  ⟨(HomologicalComplex₂.derivedTotalisationFactors (bar φ.bimodule)
      (RightModule.isInvertedBy_totalisation_bar φ.bimodule)).app _ ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex₂.totalisationObjSingleIso (bar φ.bimodule) M)⟩

end BarOpen

end AlgebraicGeometry.GradedRingDiagram
