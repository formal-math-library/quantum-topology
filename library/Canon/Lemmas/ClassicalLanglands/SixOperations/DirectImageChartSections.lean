/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.ChartResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageChartHolonomic

/-!
# The sections of a direct image from a chart

Let `f : X ⟶ Y`, let `V` be a chart of `Y` and `A` a chart of `X` inside its preimage. The tensor
product of the sections of `D_{Y←X}` and of a module `N` over `A` maps to the sections over `V` of
the direct image of `D_{Y←X} ⊗ N` from `A`, invertibly on summands of sums of the free module on
`A`. So on a complex of such summands the cohomology of the sections is that of the algebraic
tensor product.

## Main definitions

* `ClassicalLanglands.chartComparison`: the natural map of sections.

## Main results

* `ClassicalLanglands.isIso_chartComparison_app`
* `ClassicalLanglands.nonempty_homology_chartImage_sections_iso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace Opposite
  SheafOfModules BalancedTensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts
  RelativeBimodule.sectionsRightModule RelativeBimodule.smulCommClass_sectionsRightModule
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {V : Y.left.Opens} {A : X.left.Opens}
  (hAV : A ≤ f.left ⁻¹ᵁ V)

/-- The tensor product with the sections of `D_{Y←X}` over `A` of the sections over `A`. -/
abbrev chartSectionsTensor :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      ModuleCat.{u} (differentialOperatorsOn Y V) :=
  letI := chartLeftModule f hAV
  letI := chartRightModule f (A := A)
  haveI := smulCommClass_chartSections f hAV
  LanglandsStatement.sectionsAt A ⋙
    leftTensor (differentialOperatorsOn Y V) (differentialOperatorsOn X A) (chartSections f A)

/-- The tensor of two sections over `A`, among the sections over `V` of the direct image. -/
def chartTmul (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    chartSections f A →+ dSections N A →+ ((chartImage f A).obj N).val.obj (op V) :=
  let res : ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N).val.obj (op A) →+
      ((chartImage f A).obj N).val.obj (op V) :=
    resHom ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N)
      (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)
  (AddMonoidHom.compHom res).comp ((transferBimoduleLeft f).sectionsTmul A N)

/-- An operator of `V` acts on the tensor of two sections through its first factor. -/
theorem smul_chartTmul (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (P : differentialOperatorsOn Y V) (t : chartSections f A) (m : dSections N A) :
    letI := chartLeftModule f hAV
    chartTmul f N (P • t) m = P • chartTmul f (V := V) N t m := by
  let T := transferBimoduleLeft f
  let S := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj
  let s : S.obj.obj (op A) :=
    toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) hAV P
  have h₁ : T.sectionsTmul A N (s • t) m = s • T.sectionsTmul A N t m :=
    (congrArg (T.tensorSection N A) (T.smul_tmul (RelativeBimodule.openNhds A) s t m).symm).trans
      ((T.tensorSection N A).map_smul s _)
  refine (congrArg (resHom (T.sheafTensorOnSheaves.obj N)
    (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)) h₁).trans ?_
  refine (resHom_smul (T.sheafTensorOnSheaves.obj N) _ s _).trans ?_
  refine congrArg (fun r : S.obj.obj (op (A ⊓ f.left ⁻¹ᵁ V)) =>
    r • resHom (T.sheafTensorOnSheaves.obj N) (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)
      (T.sectionsTmul A N t m)) (Subtype.ext (funext fun x => rfl))

/-- The map from the tensor product of sections to the sections of the direct image. -/
def chartComparisonApp (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (chartSectionsTensor f hAV).obj N ⟶
      (chartImage f A ⋙ LanglandsStatement.sectionsAt V).obj N :=
  letI := chartLeftModule f hAV
  letI := chartRightModule f (A := A)
  haveI := smulCommClass_chartSections f hAV
  have hbal : ∀ (t : chartSections f A) (Q : differentialOperatorsOn X A) (m : dSections N A),
      chartTmul f (V := V) N (MulOpposite.op Q • t) m = chartTmul f N t (Q • m) := fun t Q m =>
    congrArg (fun z => resHom ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N)
        (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A) ((transferBimoduleLeft f).tensorSection N A z))
      ((transferBimoduleLeft f).act_tmul (RelativeBimodule.openNhds A) Q t m)
  ModuleCat.ofHom (X := (chartSectionsTensor f hAV).obj N)
    (Y := ((chartImage f A).obj N).val.obj (op V))
    { toFun := BalancedTensorProduct.lift (N := dSections N A) (chartTmul f N) hbal
      map_add' := map_add _
      map_smul' := fun P z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext (N := dSections N A)
        (φ := (BalancedTensorProduct.lift (N := dSections N A) (chartTmul f N) hbal).comp
          (DistribSMul.toAddMonoidHom ((chartSectionsTensor f hAV).obj N) P))
        (ψ := (DistribSMul.toAddMonoidHom (((chartImage f A).obj N).val.obj (op V)) P).comp
          (BalancedTensorProduct.lift (N := dSections N A) (chartTmul f N) hbal))
        fun t m => smul_chartTmul f hAV N P t m) z }

/-- **The comparison of the tensor product of sections with the sections of the direct image from
the chart.** -/
def chartComparison :
    chartSectionsTensor f hAV ⟶ chartImage f A ⋙ LanglandsStatement.sectionsAt V where
  app := chartComparisonApp f hAV
  naturality N N' φ :=
    letI := chartLeftModule f hAV
    letI := chartRightModule f (A := A)
    haveI := smulCommClass_chartSections f hAV
    leftTensor_hom_ext fun t m => by
      change chartTmul f (V := V) N' t (φ.val.app (op A) m) =
        ((chartImage f A).map φ).val.app (op V) (chartTmul f N t m)
      refine (congrArg (resHom ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N')
        (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A))
          (congr(($(((transferBimoduleLeft f).sectionsTensorHom A).naturality φ)).hom
            (leftTmul t m)))).trans ?_
      exact (PresheafOfModules.naturality_apply
        ((transferBimoduleLeft f).sheafTensorOnSheaves.map φ).val
          (homOfLE (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)).op _).symm

instance : (chartSectionsTensor f hAV).Additive := by
  let := chartLeftModule f hAV
  let := chartRightModule f (A := A)
  have := smulCommClass_chartSections f hAV
  show (LanglandsStatement.sectionsAt A ⋙ leftTensor (differentialOperatorsOn Y V)
    (differentialOperatorsOn X A) (chartSections f A)).Additive
  have : (leftTensor (differentialOperatorsOn Y V) (differentialOperatorsOn X A)
      (chartSections f A)).Additive := inferInstance
  refine ⟨fun {M N g g'} => ?_⟩
  exact (congrArg (leftTensor (differentialOperatorsOn Y V) (differentialOperatorsOn X A)
    (chartSections f A)).map (LanglandsStatement.sectionsAt A).map_add).trans (Functor.map_add _)

/-- **On summands of finite sums of the free module on `A` the comparison is invertible.** -/
theorem isIso_chartComparison_app {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : IsChartSummand A N) : IsIso ((chartComparison f hAV).app N) := by
  obtain ⟨m, ⟨r⟩⟩ := hN
  rw [ConcreteCategory.isIso_iff_bijective]
  let := chartLeftModule f hAV
  let := chartRightModule f (A := A)
  have := smulCommClass_chartSections f hAV
  let T := transferBimoduleLeft f
  have := T.isIso_sectionsTensorHom_app A (isSheaf_transferBimoduleLeft f) r
  have h₁ : Function.Bijective ((T.sectionsTensorHom A).app N) :=
    ConcreteCategory.bijective_of_isIso ((T.sectionsTensorHom A).app N)
  have e : A ⊓ f.left ⁻¹ᵁ V = A := le_antisymm inf_le_left (le_inf le_rfl hAV)
  have h₂ : Function.Bijective (resHom (T.sheafTensorOnSheaves.obj N)
      (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)) :=
    ConcreteCategory.bijective_of_isIso
      ((T.sheafTensorOnSheaves.obj N).val.presheaf.map (eqToHom e).op)
  have h : ∀ z, (chartComparisonApp f hAV N).hom z =
      resHom (T.sheafTensorOnSheaves.obj N) (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)
        ((T.sectionsTensorHom A).app N z) := fun z =>
    DFunLike.congr_fun (BalancedTensorProduct.addHom_ext (N := dSections N A)
      (φ := (chartComparisonApp f hAV N).hom.toAddMonoidHom)
      (ψ := (resHom (T.sheafTensorOnSheaves.obj N) (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)).comp
        ((T.sectionsTensorHom A).app N).hom.toAddMonoidHom) fun t m => rfl) z
  have h₃ : ((chartComparisonApp f hAV N).hom : _ → _) = fun z => resHom
      (T.sheafTensorOnSheaves.obj N) (inf_le_left : A ⊓ f.left ⁻¹ᵁ V ≤ A)
        ((T.sectionsTensorHom A).app N z) := funext h
  show Function.Bijective (chartComparisonApp f hAV N).hom
  rw [h₃]
  exact h₂.comp h₁

/-- **On a complex of summands the cohomology of the sections over `V` is that of the algebraic
tensor product.** -/
theorem nonempty_homology_chartImage_sections_iso
    (F : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
    (hF : ∀ p, IsChartSummand A (F.X p)) (p : ℤ) :
    Nonempty ((((chartSectionsTensor f hAV).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        F).homology p ≅
      (((chartImage f A ⋙ LanglandsStatement.sectionsAt V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj F).homology p) := by
  have : ∀ q, IsIso ((chartComparison f hAV).app (F.X q)) := fun q =>
    isIso_chartComparison_app f hAV (hF q)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ p).mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun q => @asIso _ _ _ _ ((chartComparison f hAV).app (F.X q)) (this q))
      fun i j _ => ((chartComparison f hAV).naturality (F.d i j)).symm)⟩

end ClassicalLanglands
