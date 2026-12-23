/-
The bar complex of the diagonal on external products with a resolution.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.CoverSplit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExcessTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.OpenwiseTensorSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternalResolution

/-!
# The bar complex of the diagonal on external products with a resolution

Tensoring with a module that is flat on every open keeps monomorphisms.  So on the external product
of the resolution by free modules of one complex with any complex, both bounded or not, the
totalised bar complex of the diagonal maps quasi-isomorphically to the termwise restriction to the
diagonal.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.preservesMonomorphisms_openwiseTensor`
* `AlgebraicGeometry.GradedRingDiagram.totalisesToQuasiIso_diagonal`
-/

open CategoryTheory CategoryTheory.Linear.RightModule Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace HomologicalComplex₂

universe v u v' u'

variable {A A₂ : Type*} [Category* A] [Abelian A] [Category* A₂] [Abelian A₂] {B : Type u'}
  [Category.{v'} B] [Abelian B] [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
  {Φ Φ' : A₂ ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive]

/-- At the image of a complex under a functor it is enough to look at the images of the terms, if
the composites keep monomorphisms. -/
theorem totalisesToQuasiIso_map (hG : JointlyReflectIsomorphisms G) (τ : Φ ⟶ Φ') (H : A ⥤ A₂)
    [H.Additive] [(H ⋙ Φ).PreservesMonomorphisms] [(H ⋙ Φ').PreservesMonomorphisms]
    (h : ∀ M, QuasiIso (τ.app (H.obj M))) (L : CochainComplex A ℤ) :
    TotalisesToQuasiIso τ ((H.mapHomologicalComplex (up ℤ)).obj L) :=
  quasiIso_totalisationMap_app_of_jointlyReflect hG (Functor.whiskerLeft H τ) h L

end HomologicalComplex₂

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Tensoring with a module that is flat on every open keeps monomorphisms. -/
theorem preservesMonomorphisms_openwiseTensor {F : X.Modules} (hF : IsOpenwiseFlat F) :
    ((openwiseTensor X).obj F).PreservesMonomorphisms where
  preserves {M N} f _ := Map.mono_of_totFunctor _ fun U => by
    have : Module.Flat (X.ring U) ((totFunctor U).obj F) := hF U
    have hf : Mono ((totFunctor U).map f) := inferInstance
    have h : Mono (((MonoidalCategory.curriedTensor (ModuleCat.{0} (X.ring U))).obj
        ((totFunctor U).obj F)).map ((totFunctor U).map f)) :=
      (ModuleCat.mono_iff_injective _).2 (Module.Flat.lTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hf))
    let e := (openwiseSectionsIso X U).app F
    exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk (e.app M) (e.app N) (e.hom.naturality f).symm)).1 h

variable (X) in
/-- The augmentation of the bar complex of the diagonal. -/
@[reducible] def diagonalAug : bar (Map.diagonal X).bimodule ⟶
    tensorWith (Map.diagonal X).bimodule ⋙ HomologicalComplex.single _ (up ℤ) 0 :=
  barToTensor _

/-- At the external product of a module flat on every open with a complex. -/
theorem totalisesToQuasiIso_diagonal_of_flat {F : X.Modules} (hF : IsOpenwiseFlat F)
    (L : CochainComplex X.Modules ℤ) :
    TotalisesToQuasiIso (diagonalAug X)
      ((((externalProduct X X).obj F).mapHomologicalComplex (up ℤ)).obj L) := by
  have := preservesMonomorphisms_openwiseTensor hF
  have : ((externalProduct X X).obj F ⋙
      tensorWith (Map.diagonal X).bimodule).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso ((externalDiagonalIso X).app F).symm
  have : ((externalProduct X X).obj F ⋙ tensorWith (Map.diagonal X).bimodule ⋙
      HomologicalComplex.single _ (up ℤ) 0).PreservesMonomorphisms :=
    inferInstanceAs (((externalProduct X X).obj F ⋙ tensorWith (Map.diagonal X).bimodule) ⋙
      HomologicalComplex.single _ (up ℤ) 0).PreservesMonomorphisms
  exact totalisesToQuasiIso_map jointlyReflect_valueAt (diagonalAug X) _
    (fun N => quasiIso_barToTensor_of_exactAt (Map.diagonal X).bimodule fun i hi =>
      DerivedTensorOpen.exactAt_bar_diagonal_of_flat F N hF hi) L

/-- **On the external product of the resolution of a complex with a complex the totalised bar
complex of the diagonal maps quasi-isomorphically to the termwise restriction to the diagonal.** -/
theorem totalisesToQuasiIso_diagonal (K L : CochainComplex X.Modules ℤ) :
    TotalisesToQuasiIso (diagonalAug X)
      (((externalTotal X X).obj ((totalisation (coverComplex ℂ X.Site)).obj K)).obj L) := by
  have := preservesMonomorphisms_totalisation_of_jointlyReflect
    (jointlyReflect_valueAt (X := X.prod X)) ((externalProduct X X).bifunctorRows L)
  have := preservesMonomorphisms_coverComplex_totalisation
    ((externalProduct X X).bifunctorRows L) (tensorWith (Map.diagonal X).bimodule)
  exact totalisesToQuasiIso_mapBifunctor_of_le jointlyReflect_valueAt (diagonalAug X)
    (coverComplex ℂ X.Site) K (externalProduct X X) L 0 isZero_coverComplex_X
    fun M p hp => totalisesToQuasiIso_diagonal_of_flat (fun U =>
      have := free_tot_coverComplex M p hp U
      Module.Flat.of_free) L

end AlgebraicGeometry.GradedRingDiagram

end
